;;; lgtm.el --- Review changesets with Ediff -*- lexical-binding: t; -*-

;; Copyright (C) 2022-2023 Niklas Eklund
;; Copyright (C) 2026 Tristan Ravitch

;; Author: Tristan Ravitch <tristan@ravit.ch>, Niklas Eklund <niklas.eklund@posteo.net>
;; Maintainer: Tristan Ravitch <tristan@ravit.ch>
;; URL: https://github.com/travitch/lgtm.el
;; Version: 0.1.0
;; Package-Requires: ((emacs "29.1") (magit-section "4.3.5") (ghub "5.0.0") (posframe "1.5"))
;; Keywords: convenience tools, code review, git

;; This file is not part of GNU Emacs.

;; This program is free software; you can redistribute it and/or modify
;; it under the terms of the GNU General Public License as published by
;; the Free Software Foundation, either version 3 of the License, or
;; (at your option) any later version.

;; This program is distributed in the hope that it will be useful,
;; but WITHOUT ANY WARRANTY; without even the implied warranty of
;; MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
;; GNU General Public License for more details.

;; You should have received a copy of the GNU General Public License
;; along with this program.  If not, see <http://www.gnu.org/licenses/>.

;;; Commentary:

;; This package provides a magit-like `ediff' derived interface for reviewing changesets.

;;; Code:

;;;; Requirements

(require 'cl-lib)
(require 'ediff)
(require 'files)
(require 'magit-section)
(require 'posframe)
(require 'seq)
(require 'subr-x)

(require 'lgtm-core)

(defun lgtm--make-new-comment (config parent &optional location)
  "Create a new, empty, unregistered comment.
PARENT is the `lgtm-server-id' of the comment replied to, or nil.
LOCATION is a comment location; nil means top-level.  Takes the
username from the CONFIG."
  (let ((now (time-convert (current-time) 'integer)))
    (make-lgtm-comment :ref (make-lgtm-comment-ref :id (symbol-name (gensym "LGTM-COMMENT-")))
                       :backend-id nil
                       :location (or location 'lgtm-comment-location-top-level)
                       :author (lgtm-configuration-user config)
                       :created-timestamp now
                       :updated-timestamp now
                       :parent parent
                       :reply-to-id nil
                       :content ""
                       :is-published nil)))

;;;; Private

(defconst lgtm--comment-editor-buffer-name "*lgtm-comment*" "The name of the buffer that is used for editing comments.")
(defconst lgtm--overview-buffer-name "*lgtm*" "The name of the buffer that the overview UI is rendered in.")
(defvar lgtm--current-state nil
  "The model `lgtm--state' of the current review.
Only replaced, never mutated; see the rule in `lgtm-core'.")
(defvar lgtm--posframe-comment-buffer " *lgtm-posframe-comment-buffer"
  "The frame used to render the content for comment popups.")

;; UI-only state, kept out of the model.
(cl-defstruct lgtm--ui-state
  (base-revision-buffer nil :documentation "The buffer containing the base revision contents of the
file currently being reviewed.")
  (current-revision-buffer nil :documentation "The buffer containing the current revision contents of the
file currently being reviewed.")
  (review-file-buffers '() :documentation "The buffers created to review individual files in the changeset.

We track these buffers so that we can clean them up when shutting down lgtm to
avoid endlessly accumulating review buffers.  Note that we try to clean up
buffers incrementally when ediff views are closed, but we also do a pass at
the end in case any buffers are missed.

[tag:buffer-cleanup]")
  (draft-review-id nil :documentation "This is an opaque identifier for the review.

This is used as a handle to the state for the current review state on the
server. This field is lazily populated when the first operation that
requires it is executed.")
  (file-locations (make-hash-table :test 'equal) :documentation "Saved cursor positions per file.
Maps a `lgtm--modified-file-ref' to (BASE-LOCATION . CURRENT-LOCATION)."))

(defvar lgtm--ui-state nil "The mutable UI state of the current review.")

(defun lgtm--get-selected-buffer-tag ()
  "Get the file version of the active buffer.

This returns the version corresponding to the buffer the point is
currently in: `lgtm-file-version-base' or `lgtm-file-version-current'.

This returns nil if no file is actively being reviewed."
  (if (lgtm--state-active-reviewed-file lgtm--current-state)
      (if (eq (current-buffer) (lgtm--ui-state-base-revision-buffer lgtm--ui-state))
          'lgtm-file-version-base
        'lgtm-file-version-current)
    nil))

;;;; Functions

(defun lgtm-complete-comment ()
  "Complete the review comment.

Sends the comment with the buffer contents to the server, adds it to the
review state and then updates the UI."
  (interactive)
  (unless (lgtm-configuration-create-review-comment-function (lgtm--state-configuration lgtm--current-state))
    (user-error "No create comment function defined, cannot send comment to server"))
  (let* ((new-content (buffer-substring-no-properties (point-min) (point-max)))
         (result (lgtm--except-value (lgtm-complete-comment-with-content lgtm--current-state new-content)))
         (current-comment (aref result 1)))
    (setq lgtm--current-state (aref result 0))

    ;; Note: we only update overlays *if* this is a comment attached to a file. If this is a
    ;; top-level comment, there are no overlays to update.
    (let ((modified-file (lgtm--state-active-reviewed-file lgtm--current-state)))
      (when (and (lgtm--comment-file-location current-comment) modified-file)
        (lgtm--init-comment-overlays lgtm--current-state modified-file))))

  (quit-restore-window (get-buffer-window lgtm--comment-editor-buffer-name) 'kill)
  (when (get-buffer-window lgtm--overview-buffer-name)
    (lgtm-redraw)))

(defun lgtm-quit-comment ()
  "Quit review comment.

The comment being edited is discarded."
  (interactive)
  (setq lgtm--current-state (lgtm--except-value (lgtm-cancel-comment-creation lgtm--current-state)))
  (quit-restore-window (get-buffer-window lgtm--comment-editor-buffer-name) 'kill))

(defun lgtm--insert-top-level-comment-summary (comment)
  "Insert a string summary of the COMMENT."
  (insert "Comment by " )
  (insert (propertize (lgtm-comment-author comment) 'font-lock-face 'bold))
  (insert " at " (lgtm--format-timestamp (lgtm-comment-created-timestamp comment)))
  (unless (equal (lgtm-comment-created-timestamp comment) (lgtm-comment-updated-timestamp comment))
    (insert " and updated at " (lgtm--format-timestamp (lgtm-comment-updated-timestamp comment)))))

(defun lgtm--insert-top-level-comment-body (comment)
  "Create a string representation of COMMENT."
  (lgtm--render-string-with-comment-mode (lgtm-comment-content comment) 0))

(defun lgtm--render-top-level-thread (comment-manager thread)
  "Render the contents of a top-level THREAD from COMMENT-MANAGER.

Each thread is rendered as a tree of Magit sections."
  (let ((linear-comments (lgtm-comment-thread-linearize-with-depth
                          (lgtm--comment-manager-top-level-threads comment-manager)
                          comment-manager 0 thread)))
    (magit-insert-section (list-section)
      (seq-doseq (positioned-comment linear-comments)
        (lgtm--render-positioned-comment nil positioned-comment)))))

(defun lgtm--repository-of-modified-file (modified-file)
  "Return the repository name of the MODIFIED-FILE."
  (lgtm--repository-ref-name (lgtm--modified-file-ref-repository-ref modified-file)))

(defun lgtm--render-string-with-comment-mode (str indent &optional face-property)
  "Render the STR into the current buffer.

This handles highlighting the text before inserting it and filling the
text to a reasonable width.  The text is indented by INDENT spaces.

If provided, FACE-PROPERTY is attached to the face property of the text."
  (let* ((temp-buffer (generate-new-buffer "**lgtm-render-scratch**")))
    (with-current-buffer temp-buffer
      (when lgtm-comment-major-mode
        (funcall lgtm-comment-major-mode))

      (insert str)
      ;; Attempt to clean up any Windows line endings to avoid rendering them as ^M in the buffer.
      ;; This should be fine because emacs can render either and this output isn't saved
      ;; persistently.  It is only used to render visually.
      (recode-region (point-min) (point-max) 'utf-8-dos 'utf-8-unix)
      (fill-region (point-min) (point-max))

      ;; Since this buffer is not shown anywhere, we have to call this function to force font
      ;; locking to pick up any syntax highlighting from the comment mode.
      (font-lock-ensure)
      (when indent
        (let ((indentation (string-pad "" indent (string-to-char " "))))
          (string-insert-rectangle (point-min) (point-max) indentation)))
      (when face-property
        (add-text-properties (point-min) (point-max) `(face ,face-property))))
    (insert-buffer-substring temp-buffer)
    (kill-buffer temp-buffer)))

(defun lgtm--render-highlighted-diff (str)
  "Render STR as a highlighted diff."
  (let* ((temp-buffer (generate-new-buffer "**lgtm-render-scratch**")))
    (with-current-buffer temp-buffer
      (diff-mode)
      (insert str)

      ;; Since this buffer is not shown anywhere, we have to call this function to force font
      ;; locking to pick up any syntax highlighting from the diff mode.
      (font-lock-ensure))
    (insert-buffer-substring temp-buffer)
    (kill-buffer temp-buffer)))

(defun lgtm--render-review-overview-ui ()
  "The internal function to draw the main UI.

This function attempts to preserve the location of the point in cases
where the entire buffer is being redrawn."
  (with-current-buffer (get-buffer-create lgtm--overview-buffer-name)
    (lgtm-mode)
    (let ((inhibit-read-only t)
          (saved-point (point))
          (config (lgtm--state-configuration lgtm--current-state))
          (file-manager (lgtm--state-file-manager lgtm--current-state)))
      (erase-buffer)

      (magit-insert-section (magit-section "Overview")
        (magit-insert-heading (insert (propertize "Overview" 'font-lock-face '(:background "light gray")))
          (insert "\n")
          (insert "  " (propertize "Summary: " 'font-lock-face 'bold) (lgtm-configuration-changeset-title config) "\n")
          (insert "  " (propertize "State: " 'font-lock-face 'bold) (lgtm-changeset-status-status (lgtm-configuration-state config)) "\n")
          (insert "  " (propertize "Author: " 'font-lock-face 'bold) (lgtm-configuration-author config) "\n")
          (insert "  " (propertize "Created at " 'font-lock-face 'bold) (lgtm--format-timestamp (lgtm-configuration-created-at config)) "\n")
          (insert "  " (propertize "URL: " 'font-lock-face 'bold) (lgtm-configuration-changeset-url config))
          (insert "\n\n"))


        (magit-insert-section (list-section)
          (magit-insert-heading (insert (propertize "Description" 'font-lock-face '(:background "light gray"))))
          (let ((changeset-description (lgtm-configuration-changeset-description config)))
            (magit-insert-section-body
              (insert "\n")
              (lgtm--render-string-with-comment-mode changeset-description 0)
              (insert "\n\n")))))

      (magit-insert-section (list-section)
        (magit-insert-heading (insert (propertize "Modified Files" 'font-lock-face '(:background "light gray"))))

        (let ((grouped-files (seq-group-by #'lgtm--repository-of-modified-file (lgtm--modified-file-manager-modified-files file-manager))))
          (seq-doseq (group grouped-files)
            (let ((repo-name (car group))
                  (modified-files (cdr group)))

              (magit-insert-section (list-section)
                (magit-insert-heading (insert "  " (propertize repo-name 'font-lock-face 'bold)))

                (seq-doseq (modified-file modified-files)

                  (magit-insert-section (item modified-file t)
                    (magit-insert-heading (insert (lgtm--format-modified-file lgtm--current-state modified-file)))
                    (magit-insert-section-body
                      (lgtm--render-highlighted-diff (lgtm--format-modified-file-diff modified-file))
                      (insert "\n\n"))))))))

        (magit-insert-section-body (insert "\n\n")))

      (let* ((comment-manager (lgtm--state-comment-manager lgtm--current-state))
             (unpublished-comments (lgtm--top-level-unpublished-comments comment-manager))
             (unpublished-comment-count (length unpublished-comments)))

        (magit-insert-section (list-section)
          (if (= 0 unpublished-comment-count)
              (magit-insert-heading (insert "Top-level Comments"))
            (magit-insert-heading (insert (format "Top-level Comments (%d unpublished)" unpublished-comment-count))))

          (seq-doseq (top-level-thread (lgtm--top-level-threads comment-manager))
            (lgtm--render-top-level-thread comment-manager top-level-thread))))

      (magit-insert-section (list-section)
        (magit-insert-heading (insert (propertize "Commits" 'font-lock-face '(:background "light gray"))))

        (let ((grouped-files (seq-group-by #'lgtm--modified-file-ref-repository-ref (lgtm--modified-file-manager-modified-files file-manager))))
          (seq-doseq (group grouped-files)
            (let* ((repo-ref (car group))
                   (repo (seq-find (lambda (r) (lgtm--repository-ref-matches r repo-ref)) (lgtm-configuration-repositories config))))
              (cl-assert repo t "Invariant: repository references must refer to a repository in the configuration")
              (magit-insert-section (list-section)
                (magit-insert-heading (insert "  " (propertize (lgtm-repository-name repo) 'font-lock-face 'bold)))
                (seq-doseq (commit (lgtm-repository-commits repo))
                  (magit-insert-section (item commit t)
                    (magit-insert-heading (insert (format "    %s   %s" (lgtm--git-revision-hash (aref commit 0)) (aref commit 1)))))))))))

      (goto-char saved-point))

    (pop-to-buffer (current-buffer))))

(defun lgtm-redraw ()
  "Re-render the top-level UI."
  (interactive)
  (lgtm--render-review-overview-ui))

(defun lgtm--populate-file-contents-at-revision (repository-ref revision file)
  "Populate the current buffer with file contents from git.

The BUFFER is populated with the contents of the given FILE at the given
REVISION from git REPOSITORY-REF."
  (let* ((default-directory (lgtm--repository-ref-path repository-ref))
         (git-command (format "git show '%s:%s'" revision file)))
      ;; Pipes the output from git into the current buffer
      (call-process-shell-command git-command nil t)))

(defun lgtm--enable-mode (base-buffer current-buffer)
  "Deduce the mode for the BASE-BUFFER based on the CURRENT-BUFFER."
  (with-current-buffer base-buffer
    (when (eq major-mode 'fundamental-mode)
      (funcall
       (with-current-buffer current-buffer major-mode)))))

(defun lgtm--setup-review-buffers (ui-state modified-file)
  "Create the old/new file buffers for MODIFIED-FILE, storing in UI-STATE.

This function requires the current revision to be present on disk.  It
uses the on-disk files to back the buffers for the current revision.  It
creates in-memory buffers for the base revision, which it extracts from
the git history.  By using files on disk for the current revision, it
enables development tools (e.g., LSPs) to be used during reviews."
  (let* ((repository-ref (lgtm--modified-file-ref-repository-ref modified-file))
         (repository-path (lgtm--repository-ref-path repository-ref))
         (current-revision-file-name (lgtm--modified-file-ref-current-file-name modified-file))
         (current-revision-file-path (format "%s/%s" repository-path current-revision-file-name))
         (current-revision-buffer (find-file-noselect current-revision-file-path))
         (base-revision-file-name (lgtm--modified-file-ref-base-file-name modified-file))
         (base-revision-buffer-name (format "<base>%s" (file-name-nondirectory base-revision-file-name)))
         (base-revision-buffer (get-buffer-create base-revision-buffer-name)))

    ;; Save these buffers so that we can clean them up later
    (push base-revision-buffer (lgtm--ui-state-review-file-buffers ui-state))
    (push current-revision-buffer (lgtm--ui-state-review-file-buffers ui-state))

    (with-current-buffer current-revision-buffer
      (read-only-mode)
      (lgtm-minor-mode))

    (with-current-buffer base-revision-buffer
      (let ((inhibit-read-only t))
        (erase-buffer)
        (unless (eq 'lgtm-modification-type-added (lgtm--modified-file-ref-modification-type modified-file))
          (let ((base-revision (lgtm--git-revision-hash (lgtm--repository-ref-base-revision repository-ref))))
            (lgtm--populate-file-contents-at-revision repository-ref base-revision base-revision-file-name))))
      (read-only-mode))

    (setf (lgtm--ui-state-base-revision-buffer ui-state) base-revision-buffer)
    (setf (lgtm--ui-state-current-revision-buffer ui-state) current-revision-buffer)

    (lgtm--enable-mode base-revision-buffer current-revision-buffer)
    (with-current-buffer base-revision-buffer
      (lgtm-minor-mode))))

;; Public

(defun lgtm-close-review-file ()
  "Close down the ediff UI for any active file review.

This jumps to the control pane first, as quitting ediff outside
of the control pane fails."
  (interactive)
  (lgtm-jump-to-ediff-control-pane)
  (cl-letf (((symbol-function #'y-or-n-p) (lambda (&rest _args) t)))
    (call-interactively #'ediff-quit))

  (setq lgtm--current-state
        (lgtm--except-value (lgtm--set-active-reviewed-file lgtm--current-state nil)))
  (posframe-delete-frame lgtm--posframe-comment-buffer)

  ;; Try our best to incrementally clean up buffers
  ;;
  ;; See [ref:buffer-cleanup]
  (kill-buffer (lgtm--ui-state-base-revision-buffer lgtm--ui-state))
  (kill-buffer (lgtm--ui-state-current-revision-buffer lgtm--ui-state))

  ;; Restore the window configuration from before `ediff-buffers' ran.
  ;;
  ;; See [ref:ediff-window-save-register]
  (jump-to-register ?±)

  ;; Return to the top-level UI
  (lgtm--render-review-overview-ui))


(defun lgtm-submit-comments ()
  "Submit local comments to the server.

After local comments are successfully submitted, they are deleted
from the local cache."
  (interactive)
  (let* ((conf (lgtm--state-configuration lgtm--current-state))
         (submit-review-function (lgtm-configuration-submit-review-function conf)))
    (if (and submit-review-function (y-or-n-p "Publish review comments?"))
        (let ((error-result (funcall submit-review-function)))
          (when error-result
            (error "Failed to submit review: `%s'" error-result)))
      (warn "No function is defined to submit the review"))))

(defun lgtm--edit-comment (edit-banner-text comment)
  "Open the comment editor for the new COMMENT.

This updates the state to mark COMMENT as the comment being edited.
Doing so here ensures that no call can forget to update the current comment.

The EDIT-BANNER-TEXT is displayed as an overlay to show the user what editing
context they are in."
  (setq lgtm--current-state
        (lgtm--except-value (lgtm--begin-comment-creation lgtm--current-state comment)))
  (let* ((current-comment comment)
         (buffer (get-buffer-create lgtm--comment-editor-buffer-name)))
    (display-buffer buffer lgtm-comment-buffer-action)
    (with-current-buffer buffer
      (erase-buffer)

      (when (eq 'simple lgtm-comment-editor-banner)
        (let ((ov (make-overlay (point-min) (point-min))))
          (overlay-put ov 'before-string (propertize (format "%s\n" edit-banner-text) 'face 'lgtm-default-comment-face))))

      (insert (lgtm-comment-content current-comment))
      (when lgtm-comment-major-mode
        (funcall lgtm-comment-major-mode))

      (run-mode-hooks 'lgtm-comment-mode-hook)

      (lgtm-comment-mode)
      (select-window (get-buffer-window (current-buffer)))
      (goto-char (point-max)))))

(defun lgtm-add-top-level-comment ()
  "Add a top-level comment to the review.

Top-level comments are associated with the review and not a range of code."
  (interactive)
  ;; Create a comment object with a new unique identifier
  (let* ((config (lgtm--state-configuration lgtm--current-state))
         (comment (lgtm--make-new-comment config nil)))
    (lgtm--edit-comment "Editing a top level comment" comment)))

(defun lgtm-mark-selected-modified-file-reviewed ()
  "Mark the modified file selected in the UI as having been reviewed.

Note that opening a modified file in the review UI does not automatically mark
it as reviewed; explicit marking is required to change the state.  Files do not
need to be explicitly marked as reviewed to submit a review."
  (interactive)
  (let* ((selected-section (magit-section-at))
         (modified-file (magit-section-ident-value selected-section))
         (conf (lgtm--state-configuration lgtm--current-state)))
    (funcall (lgtm--file-review-state-backend-mark-reviewed (lgtm-configuration-review-state-backend conf)) modified-file)
    (let* ((selected-section (magit-section-at))
           (section-start-pos (marker-position (slot-value selected-section 'start))))
      (magit-section-hide selected-section)
      (lgtm--render-review-overview-ui)
      (goto-char section-start-pos))))

(defun lgtm-mark-selected-modified-file-unreviewed ()
  "Mark the modified file selected in the UI as having not been reviewed."
  (interactive)
  (let* ((selected-section (magit-section-at))
         (modified-file (magit-section-ident-value selected-section))
         (conf (lgtm--state-configuration lgtm--current-state)))
    (funcall (lgtm--file-review-state-backend-mark-unreviewed (lgtm-configuration-review-state-backend conf)) modified-file)
    (lgtm--render-review-overview-ui)))

(defun lgtm--ediff-control-window ()
  "Return the window for the ediff control buffer."
  (seq-find (lambda (it)
              (with-selected-window it ediff-control-buffer))
            (window-list)))

(defun lgtm-next-hunk ()
  "Go to the next hunk."
  (interactive)
  (ediff-next-difference))

(defun lgtm-previous-hunk ()
  "Go to the previous hunk."
  (interactive)
  (ediff-previous-difference))

(defun lgtm--restore-saved-buffer-locations (ui-state modified-file)
  "Restore any saved buffer locations in the ediff view.

If the saved locations for the current MODIFIED-FILE from the UI-STATE are
non-nil, set them as the current states."
  (let* ((saved-locations (gethash modified-file (lgtm--ui-state-file-locations ui-state)))
         (base-revision-buffer (lgtm--ui-state-base-revision-buffer ui-state))
         (current-revision-buffer (lgtm--ui-state-current-revision-buffer ui-state))
         (current-file-location (cdr saved-locations))
         (base-file-location (car saved-locations)))
    (if (or current-file-location base-file-location)
        (progn
          (when current-file-location
            (with-selected-window (get-buffer-window current-revision-buffer)
              (goto-char current-file-location)))

          (with-selected-window (lgtm--ediff-control-window)
            (let ((last-command-event ?b))
              (ediff-jump-to-difference-at-point nil)))

          (when current-file-location
            (with-selected-window (get-buffer-window current-revision-buffer)
              (goto-char current-file-location)))

          (when base-file-location
            (with-selected-window (get-buffer-window base-revision-buffer)
              (goto-char base-file-location))))
      (with-selected-window (lgtm--ediff-control-window)
        (lgtm-next-hunk)))))

(defun lgtm--get-comment-overlays (comment)
  "Return all of the overlays associated with COMMENT."
  (let ((comment-id (lgtm-comment-ref comment)))
    (when-let* ((buffer-overlays (overlays-in (point-min) (point-max))))
      (seq-filter (lambda (overlay)
                    (equal (overlay-get overlay 'lgtm-comment-id)
                            comment-id))
                  buffer-overlays))))

(defun lgtm--get-comment-region-overlay (buffer comment)
  "Return the region overlay for COMMENT.

If there is an existing overlay for the comment, return it.  Otherwise
create a new one.  The region is computed with respect to BUFFER."
  (with-current-buffer buffer
    (or (seq-find (lambda (it) (eq 'region (overlay-get it 'lgtm-overlay-type)))
                  (lgtm--get-comment-overlays comment))
        (make-overlay (lgtm--comment-start-point buffer comment)
                      (lgtm--comment-end-point buffer comment)))))

(defun lgtm--get-comment-header-overlay (buffer comment)
  "Return the header overlay for COMMENT.

This returns an existing header overlay or creates a new one if
none exists.  It is computed with respect to BUFFER."
  (with-current-buffer buffer
    (save-excursion
      (goto-char (point-min))
      (let ((loc (lgtm--comment-file-location comment)))
        (forward-line (lgtm-comment-file-location-start-line loc))
        (beginning-of-line)
        (or (seq-find (lambda (it) (eq 'header (overlay-get it 'lgtm-overlay-type)))
                      (lgtm--get-comment-overlays comment))
            (make-overlay (point) (point)))))))

(defun lgtm--format-timestamp (timestamp)
  "Format TIMESTAMP as a string according to the configured format."
  (format-time-string lgtm-timestamp-format timestamp))

(defun lgtm--render-positioned-comment (selected-index positioned-comment)
  "Render POSITIONED-COMMENT, a vector [depth comment], as a Magit section.

This uses the SELECTED-INDEX to determine if the comment should be rendered
with highlighting or not.  Top-level comments do not have a selected index.

Returns the inserted section."
  (let* ((comment (aref positioned-comment 1))
         (is-selected (and selected-index (equal (lgtm-comment-ref comment) (lgtm--selected-comment-comment selected-index)))))
    (magit-insert-section (item comment)
      (let* ((indent (* tab-width (aref positioned-comment 0)))
             (timestamp (lgtm-comment-created-timestamp comment))
             (time-str (if timestamp (lgtm--format-timestamp timestamp) ""))
             (user (lgtm-comment-author comment))
             (is-published (lgtm-comment-is-published comment))
             (header-pad (string-pad "" indent (string-to-char " ")))
             (header-content (concat header-pad (propertize (concat "| " user " at " time-str (if (not is-published) " [DRAFT]") " |") 'face 'underline))))
        (magit-insert-heading (insert header-content))
        (magit-insert-section-body
          (let ((content (lgtm-comment-content comment))
                (comment-face (if is-selected 'lgtm-selected-comment-face nil)))
            (lgtm--render-string-with-comment-mode content indent comment-face))
          (insert "\n\n"))))))

(defun lgtm--render-comment-thread (selected-index threads thread target-buffer)
  "Render THREAD of THREADS into TARGET-BUFFER using magit-sections.

The SELECTED-INDEX is passed in so that the highlighted comment in the
thread (if any) can be rendered distinctively.

Returns the position (as a `marker') of the selected comment in the
thread.  There is an invariant that there is always a selected comment
in each active thread, so this always returns non-nil."
  (let ((linear-comments (lgtm-comment-thread-linearize-with-depth
                          threads (lgtm--state-comment-manager lgtm--current-state) 0 thread))
        (selected-section nil))
    (with-current-buffer target-buffer
      (let ((inhibit-read-only t))
        (erase-buffer)

        (magit-insert-section (list-section)
          (magit-insert-heading (insert (propertize "Thread" 'font-lock-face '(:background "light gray"))))

            (seq-doseq (positioned-comment linear-comments)
              (let* ((comment (aref positioned-comment 1))
                     (is-selected (equal (lgtm-comment-ref comment) (lgtm--selected-comment-comment selected-index)))
                     (inserted-section (lgtm--render-positioned-comment selected-index positioned-comment)))
                (when is-selected
                  (setf selected-section inserted-section)))))))
    (cl-assert selected-section t "Invariant: If a thread is selected, it has a selected (focused) comment in it")
    (oref selected-section start)))

(defun lgtm--add-comment-overlays (buffer selected-index depth threads thread)
  "Add overlays for THREAD of THREADS in the currently-viewed file BUFFER.

The SELECTED-INDEX is the highlighted comment, if any.  Indent the
comment according to DEPTH, which encodes the reply structure.  Also
scroll to the selected comment so that it is visible.

The THREAD rooted at this comment is rendered in a posframe if this
comment is selected."
  (let ((root-comment (lgtm--comment-manager-get (lgtm--state-comment-manager lgtm--current-state)
                                                 (lgtm--comment-thread-value thread))))

    ;; Install the region overlay
    (let* ((ov (lgtm--get-comment-region-overlay buffer root-comment)))
      (overlay-put ov 'lgtm-comment-id (lgtm-comment-ref root-comment))
      (overlay-put ov 'lgtm-overlay-type 'region)
      (overlay-put ov 'face 'ansi-color-fast-blink))

    ;; Install the header overlay
    (let* ((ov (lgtm--get-comment-header-overlay buffer root-comment))
           (timestamp (lgtm-comment-created-timestamp root-comment))
           (time-str (if timestamp (lgtm--format-timestamp timestamp) ""))
           (user (lgtm-comment-author root-comment))
           (is-published (lgtm-comment-is-published root-comment))
           ;; Threads are compared by root ref: every update rebuilds the thread values
           (is-selected (and selected-index
                             (equal (lgtm--comment-thread-value (lgtm--selected-comment-thread selected-index))
                                    (lgtm--comment-thread-value thread))))
           (content (lgtm-comment-content root-comment))
           (header-content (concat "| " user " at " time-str (if (not is-published) " [DRAFT]") " |" "\n\n" content "\n"))
           (comment-face (if is-selected 'lgtm-selected-comment-face 'lgtm-default-comment-face)))
      (overlay-put ov 'lgtm-comment-id (lgtm-comment-ref root-comment))
      (overlay-put ov 'lgtm-overlay-type 'header)
      (when (and is-selected (posframe-workable-p))
        (let ((selected-pos (lgtm--render-comment-thread selected-index threads thread (get-buffer-create lgtm--posframe-comment-buffer))))
          (posframe-show lgtm--posframe-comment-buffer
                         :hidehandler #'posframe-hidehandler-when-buffer-switch
                         :border-width 1
                         :height lgtm-comment-thread-frame-height
                         :border-color "black"
                         :position (point))
          ;; Scroll the contents of the posframe to ensure the active comment is visible.  We have
          ;; to do this after showing it, as showing the frame seems to reset the point.  I.e.,
          ;; setting the point when rendering the contents of the comment buffer seems to have no
          ;; effect.
          (posframe-funcall lgtm--posframe-comment-buffer #'goto-char selected-pos)))
      (with-temp-buffer
        (lgtm--render-string-with-comment-mode header-content (* tab-width depth))
        (insert "\n")
        (overlay-put ov 'before-string (propertize (buffer-substring (point-min) (point-max)) 'face comment-face)))

      ;; Scroll the window to the selected comment so that is visible
      (when is-selected
        (with-current-buffer buffer
          (with-selected-window (get-buffer-window buffer)
            (message "going to line %d" (lgtm-comment-file-location-start-line (lgtm--comment-file-location root-comment)))
            (goto-line (lgtm-comment-file-location-start-line (lgtm--comment-file-location root-comment)))))))))

(defun lgtm--init-comment-overlays (state modified-file)
  "Initialize comment overlays for the given MODIFIED-FILE file.

This reads the comments from STATE and the buffers from `lgtm--ui-state'."
  (let* ((comment-manager (lgtm--state-comment-manager state))
         (modified-file-state (lgtm--file-state state modified-file))
         (selected-comment (lgtm--modified-file-state-selected-comment modified-file-state))
         (base-pool (lgtm--modified-file-state-base-threads modified-file-state))
         (current-pool (lgtm--modified-file-state-current-threads modified-file-state))
         (base-threads (lgtm--comment-threads-as-alist base-pool comment-manager))
         (current-threads (lgtm--comment-threads-as-alist current-pool comment-manager))
         (base-buffer (lgtm--ui-state-base-revision-buffer lgtm--ui-state))
         (current-buffer (lgtm--ui-state-current-revision-buffer lgtm--ui-state)))

    (seq-doseq (threads-at-loc base-threads)
      (let ((threads (aref threads-at-loc 1)))
        (seq-doseq (thread threads)
          (lgtm--add-comment-overlays base-buffer selected-comment 0 base-pool thread))))

    (seq-doseq (threads-at-loc current-threads)
      (let ((threads (aref threads-at-loc 1)))
        (seq-doseq (thread threads)
          (lgtm--add-comment-overlays current-buffer selected-comment 0 current-pool thread))))))

(defun lgtm--initialize-ediff-view (state modified-file)
  "Initialize the ediff view.

This reads the STATE and MODIFIED-FILE to set up ediff windows."
  ;; Save the window configuration into a register so that we can restore it later.
  ;; The register is a difficult to type character so that it is extremely unlikely
  ;; to collide with registers that a user would use themselves.
  ;;
  ;; [tag:ediff-window-save-register]
  (window-configuration-to-register ?±)
  (cl-letf* (((symbol-function #'ediff-set-keys) #'ignore)
             (base-revision-buffer (lgtm--ui-state-base-revision-buffer lgtm--ui-state))
             (current-revision-buffer (lgtm--ui-state-current-revision-buffer lgtm--ui-state)))
    (setq lgtm--current-state
          (lgtm--except-value (lgtm--set-active-reviewed-file state modified-file)))
    (ediff-buffers base-revision-buffer current-revision-buffer)

    ;; Set bindings for the ediff control pane
    (with-selected-window (lgtm--ediff-control-window)
      (lgtm-ediff-mode)
      ;; Ediff rebuilds its window layout in response to many commands (e.g.,
      ;; `ediff-recenter'); re-hide the empty pane whenever that happens.  This
      ;; must be added after `lgtm-ediff-mode', as changing the major mode
      ;; clears buffer-local hooks.
      (add-hook 'ediff-after-setup-windows-hook #'lgtm--hide-empty-ediff-pane nil t))

    (lgtm--init-comment-overlays lgtm--current-state modified-file)
    (lgtm--restore-saved-buffer-locations lgtm--ui-state modified-file)

    (with-selected-window (lgtm--ediff-control-window)
      (lgtm--hide-empty-ediff-pane))))

(defun lgtm--hide-empty-ediff-pane ()
  "Delete the ediff pane for the empty side of an added or deleted file.

These panes don't add any information and just take up screen space.  This
must be called with the ediff control buffer current."
  (when-let* ((modified-file (lgtm--state-active-reviewed-file lgtm--current-state))
              (window (pcase (lgtm--modified-file-ref-modification-type modified-file)
                        ('lgtm-modification-type-added ediff-window-A)
                        ('lgtm-modification-type-deleted ediff-window-B))))
    (when (and (window-live-p window)
               (not (one-window-p t (window-frame window))))
      (delete-window window))))

(defun lgtm--ediff-visible-window ()
  "Return the only live review window if lgtm hid one ediff pane, else nil.

See `lgtm--hide-empty-ediff-pane'."
  (unless (and (window-live-p ediff-window-A) (window-live-p ediff-window-B))
    (seq-find #'window-live-p (list ediff-window-A ediff-window-B))))

(defun lgtm--ediff-scroll-amount (arg default-amount)
  "Compute a scroll amount from prefix ARG the same way ediff does.

An explicit numeric ARG is used as is; otherwise use DEFAULT-AMOUNT, halved
if ARG is `-'."
  (cond ((and arg (not (eq arg '-))) (prefix-numeric-value arg))
        (arg (/ default-amount 2))
        (t default-amount)))

(defun lgtm-ediff-scroll-vertically (&optional arg)
  "Like `ediff-scroll-vertically', but respects panes hidden by lgtm.

The ediff command re-creates hidden windows, so when one pane is hidden this
scrolls the remaining window directly.  ARG is interpreted as in
`ediff-scroll-vertically'."
  (interactive "P")
  (ediff-barf-if-not-control-buffer)
  (if-let* ((window (lgtm--ediff-visible-window)))
      (let ((amount (lgtm--ediff-scroll-amount
                     arg (- (/ (window-height window) 2) 1 next-screen-context-lines))))
        (with-selected-window window
          (ignore-errors
            (funcall (if (memq last-command-event '(?v ?\C-v)) #'scroll-up #'scroll-down)
                     amount))))
    (ediff-scroll-vertically arg)))

(defun lgtm-ediff-scroll-horizontally (&optional arg)
  "Like `ediff-scroll-horizontally', but respects panes hidden by lgtm.

ARG is interpreted as in `ediff-scroll-horizontally'."
  (interactive "P")
  (ediff-barf-if-not-control-buffer)
  (if-let* ((window (lgtm--ediff-visible-window)))
      (let ((amount (lgtm--ediff-scroll-amount arg (- (/ (window-width window) 2) 3))))
        (with-selected-window window
          ;; Call interactively so that the window's min_hscroll is set;
          ;; otherwise automatic hscrolling undoes the scroll.
          (let ((current-prefix-arg amount))
            (call-interactively (if (eq last-command-event ?<) #'scroll-left #'scroll-right)))))
    (ediff-scroll-horizontally arg)))

;; These commands are not named `lgtm-select-*': those are the model operations.

(defun lgtm-next-thread ()
  "Select the next comment in the current file version being reviewed."
  (interactive)
  (let ((active-reviewed-file (lgtm--state-active-reviewed-file lgtm--current-state)))
    (when active-reviewed-file
      (lgtm--update-state lgtm-select-next-thread
                          (or (lgtm--get-selected-buffer-tag)
                              (error "Either the base or current buffer must be selected")))
      (lgtm--init-comment-overlays lgtm--current-state active-reviewed-file))))

(defun lgtm-previous-thread ()
  "Select the previous comment in the current file version being reviewed."
  (interactive)
  (let ((active-reviewed-file (lgtm--state-active-reviewed-file lgtm--current-state)))
    (when active-reviewed-file
      (lgtm--update-state lgtm-select-previous-thread
                          (or (lgtm--get-selected-buffer-tag)
                              (error "Either the base or current buffer must be selected")))
      (lgtm--init-comment-overlays lgtm--current-state active-reviewed-file))))

(defun lgtm-next-comment ()
  "Select the next comment in the current thread."
  (interactive)
  (let ((active-reviewed-file (lgtm--state-active-reviewed-file lgtm--current-state)))
    (when active-reviewed-file
      (lgtm--update-state lgtm-select-next-comment)
      (lgtm--init-comment-overlays lgtm--current-state active-reviewed-file))))

(defun lgtm-previous-comment ()
  "Select the previous comment in the current thread."
  (interactive)
  (let ((active-reviewed-file (lgtm--state-active-reviewed-file lgtm--current-state)))
    (when active-reviewed-file
      (lgtm--update-state lgtm-select-previous-comment)
      (lgtm--init-comment-overlays lgtm--current-state active-reviewed-file))))

(defun lgtm-clear-selected-comment ()
  "Deselect the currently selected comment in the current review buffer."
  (interactive)
  (let ((active-reviewed-file (lgtm--state-active-reviewed-file lgtm--current-state)))
    (when active-reviewed-file
      (lgtm--update-state lgtm--clear-selection)
      (posframe-delete-frame lgtm--posframe-comment-buffer)
      (lgtm--init-comment-overlays lgtm--current-state active-reviewed-file))))

(defun lgtm-review-selected-modified-file ()
  "Show the review UI for the modified file selected in the overview UI."
  (interactive)
  (let* ((selected-section (magit-section-at))
         (modified-file (magit-section-ident-value selected-section)))
    (lgtm--setup-review-buffers lgtm--ui-state modified-file)
    (lgtm--initialize-ediff-view lgtm--current-state modified-file)))

(defun lgtm-reply-to-selected-comment ()
  "Create a reply to the selected comment, if any."
  (interactive)
  (let ((active-reviewed-file (lgtm--state-active-reviewed-file lgtm--current-state)))
    (if active-reviewed-file
        (let* ((active-file-state (lgtm--file-state lgtm--current-state active-reviewed-file))
               (comment-manager (lgtm--state-comment-manager lgtm--current-state))
               (selected-comment (lgtm--modified-file-state-selected-comment active-file-state)))
          (when selected-comment
            (let* ((parent-comment-ref (lgtm--selected-comment-comment selected-comment))
                   (parent-comment (lgtm--comment-manager-get comment-manager parent-comment-ref))
                   (reply-to-id (lgtm-comment-reply-to-id parent-comment))
                   (config (lgtm--state-configuration lgtm--current-state))
                   (loc (lgtm-comment-location parent-comment))
                   (reply-comment (lgtm--make-new-comment config reply-to-id loc)))

              (lgtm--edit-comment "Editing reply comment" reply-comment))))
      ;; This is a top-level comment
      (let* ((current-section (magit-current-section))
             (attached-value (oref current-section value)))
        (if (lgtm-comment-p attached-value)
          (let* ((reply-to-id (lgtm-comment-reply-to-id attached-value))
                 (config (lgtm--state-configuration lgtm--current-state))
                 (reply-comment (lgtm--make-new-comment config reply-to-id)))
            (lgtm--edit-comment "Editing top-level reply comment" reply-comment))
          (warn "Selected section is not a comment that can be replied to"))))))

(defun lgtm--create-comment-at-point (state)
  "Create a new comment at the point based on STATE."
  (let* ((config (lgtm--state-configuration state))
         (active-reviewed-file (lgtm--state-active-reviewed-file state))
         (selected-buffer-tag (lgtm--get-selected-buffer-tag)))
    (cl-assert (not (eq nil selected-buffer-tag)) t "This function must be called in the context of an active review.")
    (let* ((loc (lgtm-comment-location-at-point active-reviewed-file selected-buffer-tag)))
      (lgtm--make-new-comment config nil loc))))

(defun lgtm-conversation-dwim ()
  "Create or edit a comment in the review UI.

If the comment is new/draft, edit it.  Otherwise, create a reply and edit it."
  (interactive)
  (let ((comment (lgtm--create-comment-at-point lgtm--current-state)))
    ;; After we get the location, clear the mark in case the user had highlighted a region to
    ;; comment on
    (deactivate-mark)
    (lgtm--edit-comment "Editing a new file comment" comment)))

(defun lgtm-jump-to-ediff-control-pane ()
  "From the ediff review panes, jump back to the control pane."
  (interactive)
  (select-window (lgtm--ediff-control-window)))

(defun lgtm-approve ()
  "Approve the review.

This uses the approval function from the configuration, if defined,
to submit the approval to the server."
  (interactive)
  (let* ((conf (lgtm--state-configuration lgtm--current-state))
         (approve-function (lgtm-configuration-approve-review-function conf)))
    (message "Approving review")
    (if (and approve-function (y-or-n-p "Approve change?"))
        (funcall approve-function)
      (warn "No review approval function is defined"))))

(defun lgtm-shutdown ()
  "Shut down the LGTM session."
  (interactive)
  (let* ((conf (lgtm--state-configuration lgtm--current-state))
         (shutdown-hook (lgtm-configuration-shutdown-hook conf)))
    (when shutdown-hook
      (funcall shutdown-hook))

    ;; Clean up any file review buffers that were not already killed
    ;;
    ;; See [ref:buffer-cleanup].
    (seq-doseq (buffer (lgtm--ui-state-review-file-buffers lgtm--ui-state))
      (kill-buffer buffer))

    (kill-buffer (get-buffer lgtm--overview-buffer-name))))

(defun lgtm-refresh-remote-conversations ()
  "Re-fetch the remote conversation state.

This function overwrites all of the comment state.  If there are any
unpublished comments, it asks the user to confirm that unpublished
comments will be lost."
  (interactive)
  (let* ((conf (lgtm--state-configuration lgtm--current-state))
         (get-remote-conversations (lgtm-configuration-get-remote-conversations-function conf)))

    (if get-remote-conversations
        (progn
          ;; Replaces all comment state; on failure the state is unchanged
          (setq lgtm--current-state (lgtm--except-value (lgtm-add-remote-comments lgtm--current-state)))
          (message "Fetched %d comments"
                   (hash-table-count (lgtm--comment-manager-comments (lgtm--state-comment-manager lgtm--current-state))))

          ;; Immediately re-render the UI to reflect the change
          ;;
          ;; The only outstanding comment references are in the Magit sections containing comments.
          ;; They will all be cleared by this operation.
          (when (lgtm--state-active-reviewed-file lgtm--current-state)
            (lgtm-close-review-file))
          (lgtm--render-review-overview-ui))
      (warn "No remote conversation fetching function defined"))))

(defun lgtm-start (conf)
  "Review the given changeset.

The backend-specific entrypoint is expected to pass in the necessary CONF."
  (seq-doseq (repository (lgtm-configuration-repositories conf))
    (cl-assert (file-name-absolute-p (lgtm-repository-path repository)) t "All repository paths must be absolute"))

  (when lgtm--current-state
    (message "Cleaning up the previous lgtm session")
    (lgtm-shutdown))

  (message "Start review")

  (let* ((get-remote-conversations (lgtm-configuration-get-remote-conversations-function conf))
         (modified-files (lgtm--compute-modified-files (lgtm-configuration-repositories conf)))
         (state (lgtm--state-initial conf modified-files)))

    (when get-remote-conversations
      (setq state (lgtm--except-value (lgtm-add-remote-comments state))))

    (setq lgtm--current-state state)
    (setq lgtm--ui-state (make-lgtm--ui-state))
    (lgtm--render-review-overview-ui)))

;; Mode definitions

;; This is the keymap for the top-level changeset view
(defvar lgtm-mode-map
  (let ((map (make-sparse-keymap)))

    (set-keymap-parent map magit-section-mode-map)

    (define-key map (kbd "RET") #'lgtm-review-selected-modified-file)
    (define-key map (kbd "M") #'lgtm-mark-selected-modified-file-reviewed)
    (define-key map (kbd "U") #'lgtm-mark-selected-modified-file-unreviewed)
    (define-key map (kbd "A") #'lgtm-approve)
    (define-key map (kbd "C") #'lgtm-add-top-level-comment)
    (define-key map (kbd "R") #'lgtm-reply-to-selected-comment)
    (define-key map (kbd "S") #'lgtm-submit-comments)
    (define-key map (kbd "F") #'lgtm-refresh-remote-conversations)
    (define-key map (kbd "q") #'lgtm-shutdown)

    map))

;; Ideally this would derive from magit-section-mode.  That did not work for lgtm because
;; magit-section-mode installs a filter that removes properties from text inserted into the
;; magit-section buffer.  That breaks some highlighting that lgtm wants to insert.
;;
;; Instead, lgtm-mode extends the magit-section-mode keymap and ports over the setup steps
;; from magit-section-mode that do work for lgtm.
(define-derived-mode lgtm-mode fundamental-mode "LGTM"
  "Major mode for performing code reviews."

  (buffer-disable-undo)
  (setq buffer-read-only t)
  (setq-local line-move-visual t)
  (setq show-trailing-whitespace nil)
  (setq-local symbol-overlay-inhibit-map t)

  (add-hook 'pre-command-hook #'magit-section-pre-command-hook nil t)
  (add-hook 'post-command-hook #'magit-section-post-command-hook t t)
  (add-hook 'deactivate-mark-hook #'magit-section-deactivate-mark t t)

  (setq-local redisplay-highlight-region-function
              #'magit-section--highlight-region)
  (setq-local redisplay-unhighlight-region-function
              #'magit-section--unhighlight-region)

  (when (fboundp 'magit-section-context-menu)
    (add-hook 'context-menu-functions #'magit-section-context-menu 10 t))
  (when magit-section-disable-line-numbers
    (when (and (fboundp 'linum-mode)
               (bound-and-true-p global-linum-mode))
      (linum-mode -1))
    (when (and (fboundp 'nlinum-mode)
               (bound-and-true-p global-nlinum-mode))
      (nlinum-mode -1))
    (when (and (fboundp 'display-line-numbers-mode)
               (bound-and-true-p global-display-line-numbers-mode))
      (display-line-numbers-mode -1)))
  (when (fboundp 'magit-preserve-section-visibility-cache)
    (add-hook 'kill-buffer-hook #'magit-preserve-section-visibility-cache)))

;; This is the keymap used for the ediff control pane.
;;
;; These are useful keybindings in addition to the defaults provided by the ediff control pane.
;; This set of commands has some overlap with the `lgtm-minor-mode' used in the source buffers.
(defvar lgtm-ediff-mode-map
  (let ((map (make-sparse-keymap)))
    (define-key map (kbd "q") #'lgtm-close-review-file)
    (define-key map (kbd "n") #'lgtm-next-hunk)
    (define-key map (kbd "p") #'lgtm-previous-hunk)
    (define-key map (kbd "M-n") #'lgtm-next-thread)
    (define-key map (kbd "M-p") #'lgtm-previous-thread)
    (define-key map (kbd "C-M-n") #'lgtm-next-comment)
    (define-key map (kbd "C-M-p") #'lgtm-previous-comment)
    (define-key map (kbd "R") #'lgtm-reply-to-selected-comment)
    (define-key map (kbd "0") #'lgtm-clear-selected-comment)
    (define-key map (kbd "v") #'lgtm-ediff-scroll-vertically)
    (define-key map (kbd "V") #'lgtm-ediff-scroll-vertically)
    (define-key map (kbd "C-v") #'lgtm-ediff-scroll-vertically)
    (define-key map (kbd "M-v") #'lgtm-ediff-scroll-vertically)
    (define-key map (kbd "^") #'lgtm-ediff-scroll-vertically)
    (define-key map (kbd "<") #'lgtm-ediff-scroll-horizontally)
    (define-key map (kbd ">") #'lgtm-ediff-scroll-horizontally)

    map))

(define-derived-mode lgtm-ediff-mode ediff-mode "LGTM-Ediff"
  "Major mode for the lgtm ediff control pane.")

(define-minor-mode lgtm-comment-mode
  "Mode for editing comments in `lgtm'."
  :global nil
  :lighter " LGTM Comment"
  :keymap (let ((map (make-sparse-keymap)))
            (define-key map (kbd "C-c C-c") #'lgtm-complete-comment)
            (define-key map (kbd "C-c C-k") #'lgtm-quit-comment)
            map))

(define-minor-mode lgtm-minor-mode
  "The minor mode for `lgtm' ediff code buffers.
This is active in the ediff UI to trigger review actions."
  :global nil
  :lighter "LGTM"
  :keymap (let ((map (make-sparse-keymap)))
            (define-key map (kbd "C-c C-c") #'lgtm-jump-to-ediff-control-pane)
            (define-key map (kbd "q") #'lgtm-close-review-file)
            (define-key map (kbd "C") #'lgtm-conversation-dwim)
            (define-key map (kbd "M-n") #'lgtm-next-thread)
            (define-key map (kbd "M-p") #'lgtm-previous-thread)
            (define-key map (kbd "C-M-n") #'lgtm-next-comment)
            (define-key map (kbd "C-M-p") #'lgtm-previous-comment)
            (define-key map (kbd "R") #'lgtm-reply-to-selected-comment)
            (define-key map (kbd "0") #'lgtm-clear-selected-comment)
            (define-key map (kbd "n") #'lgtm-next-hunk)
            (define-key map (kbd "p") #'lgtm-previous-hunk)

            map))

(provide 'lgtm)

;;; lgtm.el ends here
