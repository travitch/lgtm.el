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

;; UI-only state, kept out of the model.
(cl-defstruct lgtm--ui-state
  (base-revision-buffer nil :documentation "The buffer containing the base revision contents of the
file currently being reviewed.")
  (current-revision-buffer nil :documentation "The buffer containing the current revision contents of the
file currently being reviewed.")
  (draft-review-id nil :documentation "This is an opaque identifier for the review.

This is used as a handle to the state for the current review state on the
server. This field is lazily populated when the first operation that
requires it is executed.")
  (file-locations (make-hash-table :test 'equal) :documentation "Saved cursor positions per file.
Maps a `lgtm--modified-file-ref' to (BASE-LOCATION . CURRENT-LOCATION).")
  (control-buffer nil :documentation "The ediff control buffer of the active file review, or nil.
Set by `lgtm--initialize-ediff-view' and cleared when the file review is
closed.  See `lgtm--ediff-control-window'.")
  (comment-buffer nil :documentation "This review's comment editor buffer, or nil.
Created on demand by `lgtm--edit-comment'.")
  (posframe-buffer nil :documentation "The name of the buffer that this review renders comment
thread popups (posframes) into.  Set by `lgtm--make-review-buffer'.
The same buffer is shown in a window when `lgtm-comment-thread-display'
is `side-window'.")
  (covered-window nil :documentation "The ediff pane covered by the comment thread popup, or nil.
The popup hides when this window is selected.  See
`lgtm--thread-frame-placement'.")
  (inline-scroll-anchor nil :documentation "The comment ref that `inline-scroll-offset' was set for.
When the selected comment changes, the offset is reset to show it.")
  (inline-scroll-offset 0 :documentation "The first line of the selected thread shown in its overlay.
Only used when the thread is not shown elsewhere; see
`lgtm--effective-thread-display'."))

;; A review, owned by its top-level (overview) buffer.
(cl-defstruct lgtm--review
  (state nil :documentation "The model `lgtm--state'.  Replaced, never mutated.
See the rule in `lgtm-core'.")
  (ui nil :documentation "The `lgtm--ui-state' of this review.")
  (owned-buffers '() :documentation "Buffers created by this review; killed on cleanup.

We track these buffers so that we can clean them up when shutting down lgtm to
avoid endlessly accumulating review buffers.  Note that we try to clean up
buffers incrementally when ediff views are closed, but we also do a pass at
the end in case any buffers are missed.

[tag:buffer-cleanup]")
  (borrowed-buffers '() :documentation "Buffers that existed before the review adopted them.
They are restored on cleanup instead of killed; see `lgtm--release-buffer'.")
  (window-config nil :documentation "Window configuration saved before entering ediff, or nil.
See [ref:ediff-window-config]."))

(defvar-local lgtm--review nil
  "The `lgtm--review' owned by this top-level review buffer, or nil.")
;; `lgtm--render-review-overview-ui' calls `lgtm-mode' on every redraw, which
;; runs `kill-all-local-variables'.
(put 'lgtm--review 'permanent-local t)

(defvar-local lgtm--review-buffer nil
  "The top-level review buffer that this buffer belongs to.")
;; The major mode of an adopted buffer often changes after it is adopted.
(put 'lgtm--review-buffer 'permanent-local t)

(defvar-local lgtm--saved-read-only nil
  "The value of `buffer-read-only' before an lgtm review borrowed this buffer.

This is set (buffer-locally) when a review first borrows the buffer, and
restored and killed when the last review using it releases it.  Whether
the variable is local tells whether a value has been saved, as nil is a
valid saved value.  See `lgtm--release-buffer'.")
;; The major mode of a file buffer may change while it is borrowed (e.g., on
;; `revert-buffer').
(put 'lgtm--saved-read-only 'permanent-local t)

(defun lgtm--adopt-buffer (review-buffer buffer &optional borrowed)
  "Attach BUFFER to the review owned by REVIEW-BUFFER and return BUFFER.

If BORROWED is non-nil, BUFFER existed before the review (e.g., a file
the user already had open).  Cleanup releases a borrowed buffer instead
of killing it; see `lgtm--release-buffer'.  The state of a borrowed
buffer that lgtm changes is saved here, before lgtm changes it, unless an
earlier borrow already saved it.

If the review already adopted BUFFER, BUFFER keeps its classification
as owned or borrowed, and BORROWED is ignored."
  (let ((review (buffer-local-value 'lgtm--review review-buffer)))
    (with-current-buffer buffer
      (setq lgtm--review-buffer review-buffer))
    (cond
     ((or (memq buffer (lgtm--review-owned-buffers review))
          (memq buffer (lgtm--review-borrowed-buffers review))))
     (borrowed
      (with-current-buffer buffer
        (unless (local-variable-p 'lgtm--saved-read-only)
          (setq lgtm--saved-read-only buffer-read-only)))
      (push buffer (lgtm--review-borrowed-buffers review)))
     (t
      (push buffer (lgtm--review-owned-buffers review))))
    buffer))

(defun lgtm--review-root (&optional buffer)
  "Return the live top-level review buffer for BUFFER (default: current).
Signal a `user-error' if BUFFER is not part of a live review."
  (with-current-buffer (or buffer (current-buffer))
    (let ((root (if lgtm--review (current-buffer) lgtm--review-buffer)))
      (unless (and (buffer-live-p root) (buffer-local-value 'lgtm--review root))
        (user-error "Not in an lgtm review buffer"))
      root)))

(defun lgtm--current-review (&optional buffer)
  "Return the `lgtm--review' that BUFFER (default: current) belongs to."
  (buffer-local-value 'lgtm--review (lgtm--review-root buffer)))

(defun lgtm--review-title (state)
  "Return a short title naming the review of STATE, for buffer names.

This is the changeset title, falling back to the changeset URL and then
to \"review\" if neither is a non-empty string.  STATE may be nil."
  (let ((config (and state (lgtm--state-configuration state))))
    (or (seq-find (lambda (s) (and (stringp s) (not (string-empty-p s))))
                  (and config (list (lgtm-configuration-changeset-title config)
                                    (lgtm-configuration-changeset-url config))))
        "review")))

(defun lgtm--make-review-buffer (state &optional name)
  "Create a top-level review buffer holding a new review of STATE.

The buffer is named NAME, defaulting to a unique name derived from the
title of STATE (see `lgtm--review-title').  A buffer that already has
the name NAME is never reused.  This also creates the review's posframe
buffer and installs the cleanup hook `lgtm--kill-review-buffer'.
Return the buffer."
  (let* ((title (lgtm--review-title state))
         (buffer (generate-new-buffer (or name (format "*lgtm: %s*" title))))
         (posframe-buffer (generate-new-buffer (format " *lgtm-posframe: %s*" title))))
    (with-current-buffer buffer
      (setq lgtm--review
            (make-lgtm--review :state state
                               :ui (make-lgtm--ui-state :posframe-buffer (buffer-name posframe-buffer))))
      (add-hook 'kill-buffer-hook #'lgtm--kill-review-buffer nil t))
    ;; The posframe buffer is rendered by `lgtm--add-comment-overlays'; it is
    ;; created here so that it is cleaned up with the review.
    (lgtm--adopt-buffer buffer posframe-buffer)
    buffer))

(defun lgtm--review-buffers ()
  "Return the live top-level review buffers, most recently used first."
  (seq-filter (lambda (buffer) (buffer-local-value 'lgtm--review buffer))
              (buffer-list)))

(defun lgtm--find-review-buffer (changeset-url)
  "Return the live top-level review buffer reviewing CHANGESET-URL, or nil.

A nil CHANGESET-URL never matches."
  (when changeset-url
    (seq-find (lambda (buffer)
                (when-let* ((state (lgtm--review-state (buffer-local-value 'lgtm--review buffer)))
                            ((lgtm--state-configuration state)))
                  (equal changeset-url
                         (lgtm-configuration-changeset-url (lgtm--state-configuration state)))))
              (lgtm--review-buffers))))

(defun lgtm--other-reviews-using (review buffer)
  "Return the live top-level buffers of reviews other than REVIEW using BUFFER.

A review uses BUFFER if it has adopted it, as owned or borrowed."
  (seq-filter (lambda (root)
                (let ((other (buffer-local-value 'lgtm--review root)))
                  (and (not (eq other review))
                       (or (memq buffer (lgtm--review-owned-buffers other))
                           (memq buffer (lgtm--review-borrowed-buffers other))))))
              (lgtm--review-buffers)))

(defun lgtm--restore-borrowed-buffer (buffer)
  "Undo what lgtm changed in BUFFER, a borrowed buffer no review uses anymore.

This disables `lgtm-minor-mode', deletes the comment overlays, restores
`buffer-read-only' and removes the lgtm buffer-local variables."
  (with-current-buffer buffer
    (lgtm-minor-mode -1)
    ;; The overlays would otherwise outlive the review: they used to go away
    ;; only because the buffer was killed.
    (save-restriction
      (widen)
      (dolist (ov (overlays-in (point-min) (point-max)))
        (when (overlay-get ov 'lgtm-overlay-type)
          (delete-overlay ov))))
    (when (local-variable-p 'lgtm--saved-read-only)
      ;; lgtm made the buffer read-only with `read-only-mode', so undo that
      ;; with `read-only-mode' too.  Unlike setting `buffer-read-only', this
      ;; also leaves `view-mode' (entered when `view-read-only' is set) and
      ;; runs `read-only-mode-hook', as toggling it by hand would.
      (read-only-mode (if lgtm--saved-read-only 1 -1))
      (kill-local-variable 'lgtm--saved-read-only))
    (kill-local-variable 'lgtm--review-buffer)))

(defun lgtm--release-buffer (review buffer)
  "Detach BUFFER from REVIEW.  Kill it if owned, restore it if borrowed.

BUFFER is removed from both buffer lists of REVIEW.  What happens to a
live BUFFER then depends on whether another live review also uses it,
which happens when two reviews of the same checkout open the same file:

- If no other review uses BUFFER, an owned BUFFER is killed (killing a
  modified file buffer asks for confirmation as usual), and a borrowed
  BUFFER is restored with `lgtm--restore-borrowed-buffer'.  It is never
  killed, so unsaved changes in it are kept.
- Otherwise BUFFER is handed over to one of the other reviews and left
  as it is: `lgtm-minor-mode', the comment overlays and the read-only
  state stay, because that review may still be showing BUFFER.  If
  `lgtm--review-buffer' pointed at REVIEW, it is pointed at the other
  review.  If REVIEW owned BUFFER, the other review becomes its owner, so
  that BUFFER is killed when the last review using it releases it.

A BUFFER that REVIEW never adopted is left alone."
  (let ((owned (memq buffer (lgtm--review-owned-buffers review)))
        (borrowed (memq buffer (lgtm--review-borrowed-buffers review))))
    (setf (lgtm--review-owned-buffers review) (delq buffer (lgtm--review-owned-buffers review))
          (lgtm--review-borrowed-buffers review) (delq buffer (lgtm--review-borrowed-buffers review)))
    (when (and (or owned borrowed) (buffer-live-p buffer))
      (if-let* ((others (lgtm--other-reviews-using review buffer)))
          (let* ((pointer (buffer-local-value 'lgtm--review-buffer buffer))
                 (heir (if (memq pointer others) pointer (car others)))
                 (heir-review (buffer-local-value 'lgtm--review heir)))
            (with-current-buffer buffer
              (setq lgtm--review-buffer heir))
            (when owned
              (setf (lgtm--review-borrowed-buffers heir-review)
                    (delq buffer (lgtm--review-borrowed-buffers heir-review)))
              (cl-pushnew buffer (lgtm--review-owned-buffers heir-review))))
        (if owned
            (kill-buffer buffer)
          (lgtm--restore-borrowed-buffer buffer))))))

(defun lgtm--kill-review-buffer ()
  "Clean up the review owned by the current buffer, which is being killed.

This is installed buffer-locally on `kill-buffer-hook' of every top-level
review buffer (see `lgtm--make-review-buffer'), so `lgtm-shutdown' and
killing the buffer directly (e.g., with \\[kill-buffer]) share one path.
It quits ediff if a file review is active, releases every buffer the
review adopted, and finally runs the backend shutdown hook.

Errors are demoted to messages so that a failing step neither prevents
the remaining cleanup nor aborts the `kill-buffer'."
  (when-let* ((review lgtm--review))
    ;; Detach the review first.  This makes the cleanup run at most once, even
    ;; if a step below re-enters this hook, and makes commands invoked from
    ;; child buffers during the cleanup see that the review is gone.
    (setq lgtm--review nil)
    (let* ((ui-state (lgtm--review-ui review))
           (state (lgtm--review-state review))
           (config (and state (lgtm--state-configuration state)))
           (shutdown-hook (and config (lgtm-configuration-shutdown-hook config)))
           (control-buffer (lgtm--ui-state-control-buffer ui-state)))
      (when-let* ((posframe-buffer (lgtm--ui-state-posframe-buffer ui-state)))
        (with-demoted-errors "lgtm: error deleting the comment posframe: %S"
          (posframe-delete-frame posframe-buffer)))
      ;; Let ediff tear down its session state before its buffers go away.
      ;; The saved window configuration is not restored: it shows the review
      ;; buffer that is being killed.
      (when (buffer-live-p control-buffer)
        (with-demoted-errors "lgtm: error quitting ediff: %S"
          (with-current-buffer control-buffer
            (let ((ediff-keep-variants t))
              (ediff-really-quit nil)))))
      (setf (lgtm--ui-state-control-buffer ui-state) nil
            (lgtm--review-window-config review) nil)
      ;; See [ref:buffer-cleanup].  Iterate over a copy: releasing a buffer
      ;; removes it from these lists.
      (dolist (buffer (append (lgtm--review-owned-buffers review)
                              (lgtm--review-borrowed-buffers review)
                              nil))
        (with-demoted-errors "lgtm: error releasing a review buffer: %S"
          (lgtm--release-buffer review buffer)))
      ;; Run the backend hook last; it may delete the files that the released
      ;; buffers were visiting.
      (when shutdown-hook
        (with-demoted-errors "lgtm: error in the backend shutdown hook: %S"
          (funcall shutdown-hook))))))
;; `lgtm--render-review-overview-ui' calls `lgtm-mode' on every redraw, which
;; runs `kill-all-local-variables'.  That keeps a function in the buffer-local
;; value of a hook only if the function has this property.  Marking the
;; function (rather than re-adding the hook after every redraw) keeps the hook
;; installed no matter how the major mode of the top-level buffer is reset.
(put 'lgtm--kill-review-buffer 'permanent-local-hook t)

(defun lgtm--prune-dead-buffers (review)
  "Forget the owned and borrowed buffers of REVIEW that have been killed."
  (setf (lgtm--review-owned-buffers review)
        (seq-filter #'buffer-live-p (lgtm--review-owned-buffers review))
        (lgtm--review-borrowed-buffers review)
        (seq-filter #'buffer-live-p (lgtm--review-borrowed-buffers review))))

(defun lgtm--get-selected-buffer-tag (review)
  "Get the file version of the active buffer in REVIEW.

This returns the version corresponding to the buffer the point is
currently in: `lgtm-file-version-base' or `lgtm-file-version-current'.

This returns nil if no file is actively being reviewed."
  (if (lgtm--state-active-reviewed-file (lgtm--review-state review))
      (if (eq (current-buffer) (lgtm--ui-state-base-revision-buffer (lgtm--review-ui review)))
          'lgtm-file-version-base
        'lgtm-file-version-current)
    nil))

;;;; Functions

(defun lgtm-complete-comment ()
  "Complete the review comment.

Sends the comment with the buffer contents to the server, adds it to the
review state and then updates the UI."
  (interactive)
  ;; Resolve the review before the comment buffer is killed below.
  (let* ((review-buffer (lgtm--review-root))
         (review (buffer-local-value 'lgtm--review review-buffer))
         (comment-buffer (current-buffer)))
    (unless (lgtm-configuration-create-review-comment-function (lgtm--state-configuration (lgtm--review-state review)))
      (user-error "No create comment function defined, cannot send comment to server"))
    (let* ((new-content (buffer-substring-no-properties (point-min) (point-max)))
           (result (lgtm--except-value (lgtm-complete-comment-with-content (lgtm--review-state review) new-content)))
           (current-comment (aref result 1)))
      (setf (lgtm--review-state review) (aref result 0))

      ;; Note: we only update overlays *if* this is a comment attached to a file. If this is a
      ;; top-level comment, there are no overlays to update.
      (let ((modified-file (lgtm--state-active-reviewed-file (lgtm--review-state review))))
        (when (and (lgtm--comment-file-location current-comment) modified-file)
          (lgtm--init-comment-overlays review modified-file))))

    (lgtm--kill-comment-buffer review comment-buffer)
    (when (get-buffer-window review-buffer)
      (lgtm-redraw review-buffer))))

(defun lgtm-quit-comment ()
  "Quit review comment.

The comment being edited is discarded."
  (interactive)
  (let ((review (lgtm--current-review))
        (comment-buffer (current-buffer)))
    (setf (lgtm--review-state review)
          (lgtm--except-value (lgtm-cancel-comment-creation (lgtm--review-state review))))
    (lgtm--kill-comment-buffer review comment-buffer)))

(defun lgtm--kill-comment-buffer (review comment-buffer)
  "Close COMMENT-BUFFER, the comment editor of REVIEW, and kill it.

The window showing COMMENT-BUFFER, if any, is quit as well."
  (when-let* ((window (get-buffer-window comment-buffer)))
    (quit-restore-window window 'kill))
  (when (buffer-live-p comment-buffer)
    (kill-buffer comment-buffer))
  (let ((ui-state (lgtm--review-ui review)))
    (when (eq comment-buffer (lgtm--ui-state-comment-buffer ui-state))
      (setf (lgtm--ui-state-comment-buffer ui-state) nil)))
  (lgtm--prune-dead-buffers review))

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

(defun lgtm--render-review-overview-ui (review-buffer)
  "The internal function to draw the main UI into REVIEW-BUFFER.

The review is read from the `lgtm--review' of REVIEW-BUFFER.  This
function attempts to preserve the location of the point in cases where
the entire buffer is being redrawn."
  (with-current-buffer review-buffer
    ;; `lgtm--review' is permanent-local, so it survives `kill-all-local-variables'.
    (lgtm-mode)
    (let* ((inhibit-read-only t)
           (saved-point (point))
           (state (lgtm--review-state lgtm--review))
           (config (lgtm--state-configuration state))
           (file-manager (lgtm--state-file-manager state)))
      (erase-buffer)

      ;; Magit wants there to be a unique root section.  Without that, the last section inserted
      ;; becomes the root, which can lead to odd behaviors (e.g., the cursor jumping around between
      ;; redraws).
      (magit-insert-section (lgtm-overview)
        (magit-insert-section (magit-section "Overview")
          (magit-insert-heading (insert (propertize "Overview" 'font-lock-face '(:background "light gray")))
            (insert "\n")
            (insert "  " (propertize "Summary: " 'font-lock-face 'bold) (lgtm-configuration-changeset-title config) "\n")
            (insert "  " (propertize "State: " 'font-lock-face 'bold) (lgtm-changeset-status-status (lgtm-configuration-state config)) "\n")
            (insert "  " (propertize "Author: " 'font-lock-face 'bold) (lgtm-configuration-author config) "\n")
            (insert "  " (propertize "Created at " 'font-lock-face 'bold) (lgtm--format-timestamp (lgtm-configuration-created-at config)) "\n")
            (insert "  " (propertize "URL: " 'font-lock-face 'bold) (lgtm-configuration-changeset-url config))
            (insert "\n\n"))


          (magit-insert-section (list-section 'description)
            (magit-insert-heading (insert (propertize "Description" 'font-lock-face '(:background "light gray"))))
            (let ((changeset-description (lgtm-configuration-changeset-description config)))
              (magit-insert-section-body
                (insert "\n")
                (lgtm--render-string-with-comment-mode changeset-description 0)
                (insert "\n\n")))))

        (magit-insert-section (list-section 'modified-files)
          (magit-insert-heading (insert (propertize "Modified Files" 'font-lock-face '(:background "light gray"))))

          (let ((grouped-files (seq-group-by #'lgtm--repository-of-modified-file (lgtm--modified-file-manager-modified-files file-manager))))
            (seq-doseq (group grouped-files)
              (let ((repo-name (car group))
                    (modified-files (cdr group)))

                (magit-insert-section (list-section repo-name)
                  (magit-insert-heading (insert "  " (propertize repo-name 'font-lock-face 'bold)))

                  (seq-doseq (modified-file modified-files)

                    (magit-insert-section (item modified-file t)
                      (magit-insert-heading (insert (lgtm--format-modified-file state modified-file)))
                      (magit-insert-section-body
                        (lgtm--render-highlighted-diff (lgtm--format-modified-file-diff modified-file))
                        (insert "\n\n"))))))))

          (magit-insert-section-body (insert "\n\n")))

        (let* ((comment-manager (lgtm--state-comment-manager state))
               (unpublished-comments (lgtm--top-level-unpublished-comments comment-manager))
               (unpublished-comment-count (length unpublished-comments)))

          (magit-insert-section (list-section 'top-level-comments)
            (if (= 0 unpublished-comment-count)
                (magit-insert-heading (insert "Top-level Comments"))
              (magit-insert-heading (insert (format "Top-level Comments (%d unpublished)" unpublished-comment-count))))

            (seq-doseq (top-level-thread (lgtm--top-level-threads comment-manager))
              (lgtm--render-top-level-thread comment-manager top-level-thread))))

        (magit-insert-section (list-section 'commits)
          (magit-insert-heading (insert (propertize "Commits" 'font-lock-face '(:background "light gray"))))

          (let ((grouped-files (seq-group-by #'lgtm--modified-file-ref-repository-ref (lgtm--modified-file-manager-modified-files file-manager))))
            (seq-doseq (group grouped-files)
              (let* ((repo-ref (car group))
                     (repo (seq-find (lambda (r) (lgtm--repository-ref-matches r repo-ref)) (lgtm-configuration-repositories config))))
                (cl-assert repo t "Invariant: repository references must refer to a repository in the configuration")
                (magit-insert-section (list-section (lgtm-repository-name repo))
                  (magit-insert-heading (insert "  " (propertize (lgtm-repository-name repo) 'font-lock-face 'bold)))
                  (seq-doseq (commit (lgtm-repository-commits repo))
                    (magit-insert-section (item commit t)
                      (magit-insert-heading (insert (format "    %s   %s" (lgtm--git-revision-hash (aref commit 0)) (aref commit 1))))))))))))

      (goto-char saved-point))))

(defun lgtm--display-review-buffer (review-buffer)
  "Display REVIEW-BUFFER according to `lgtm-review-buffer-action'.

Rendering (`lgtm--render-review-overview-ui') never changes the window
layout; only the entry points that mean to show the overview call this."
  (pop-to-buffer review-buffer lgtm-review-buffer-action))

(defun lgtm-redraw (&optional review-buffer)
  "Re-render the top-level UI of REVIEW-BUFFER.

REVIEW-BUFFER defaults to the top-level buffer of the current review."
  (interactive)
  (lgtm--render-review-overview-ui (or review-buffer (lgtm--review-root))))

(defun lgtm--populate-file-contents-at-revision (repository-ref revision file)
  "Populate the current buffer with file contents from git.

The BUFFER is populated with the contents of the given FILE at the given
REVISION from git REPOSITORY-REF."
  (let ((default-directory (lgtm--repository-ref-path repository-ref)))
    (lgtm--process-insert "git" "show" "--end-of-options" (format "%s:%s" revision file))))

(defun lgtm--enable-mode (base-buffer current-buffer)
  "Deduce the mode for the BASE-BUFFER based on the CURRENT-BUFFER."
  (with-current-buffer base-buffer
    (when (eq major-mode 'fundamental-mode)
      (funcall
       (with-current-buffer current-buffer major-mode)))))

(defun lgtm--setup-review-buffers (review-buffer modified-file)
  "Create the old/new file buffers for MODIFIED-FILE in REVIEW-BUFFER's review.

The buffers are adopted by the review owned by REVIEW-BUFFER and stored
in its UI state.

This function requires the current revision to be present on disk.  It
uses the on-disk files to back the buffers for the current revision.  It
creates in-memory buffers for the base revision, which it extracts from
the git history.  By using files on disk for the current revision, it
enables development tools (e.g., LSPs) to be used during reviews."
  (let* ((ui-state (lgtm--review-ui (buffer-local-value 'lgtm--review review-buffer)))
         (repository-ref (lgtm--modified-file-ref-repository-ref modified-file))
         (repository-path (lgtm--repository-ref-path repository-ref))
         (current-revision-file-name (lgtm--modified-file-ref-current-file-name modified-file))
         (current-revision-file-path (format "%s/%s" repository-path current-revision-file-name))
         ;; A buffer that already visits the file was opened by the user or by
         ;; another review, so this review borrows it rather than owning it.
         ;; `find-buffer-visiting' finds it under the same rules as
         ;; `find-file-noselect' (e.g., through a symlink, which
         ;; `get-file-buffer' misses).  A new buffer that `find-file-noselect'
         ;; creates anyway is owned.
         (existing-buffer (find-buffer-visiting current-revision-file-path))
         (visiting-buffer (find-file-noselect current-revision-file-path))
         ;; Adopt these buffers so that we can clean them up later.  A buffer
         ;; that this review already adopted keeps its classification.
         ;;
         ;; See [ref:buffer-cleanup]
         (current-revision-buffer (lgtm--adopt-buffer review-buffer visiting-buffer
                                                      (eq visiting-buffer existing-buffer)))
         (base-revision-file-name (lgtm--modified-file-ref-base-file-name modified-file))
         (base-revision-buffer-name (format "<base>%s" (file-name-nondirectory base-revision-file-name)))
         ;; Always a new buffer: another review may show the same file.
         (base-revision-buffer (lgtm--adopt-buffer review-buffer (generate-new-buffer base-revision-buffer-name))))

    ;; Record the buffers before changing them, so that closing the file
    ;; review releases (and so restores or kills) them even if a step below
    ;; fails.  See `lgtm--open-review-file'.
    (setf (lgtm--ui-state-base-revision-buffer ui-state) base-revision-buffer)
    (setf (lgtm--ui-state-current-revision-buffer ui-state) current-revision-buffer)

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

    (lgtm--enable-mode base-revision-buffer current-revision-buffer)
    (with-current-buffer base-revision-buffer
      (lgtm-minor-mode))))

(defun lgtm--ediff-control-buffers-comparing (buffer)
  "Return the live ediff control buffers whose buffer A is BUFFER."
  (seq-filter (lambda (control)
                (with-current-buffer control
                  (and (derived-mode-p 'ediff-mode)
                       (eq ediff-buffer-A buffer))))
              (buffer-list)))

(defun lgtm--close-review-file (review-buffer &optional redraw)
  "Close down the ediff UI for the active file review of REVIEW-BUFFER.

This always resets the file review, even if ediff is in a bad state:
ediff is quit from inside its control buffer, which need not be shown
in any window, and the reset runs even if quitting ediff fails.  Errors
in the individual cleanup steps are demoted to messages, so that one
failing step does not skip the others.

This is also how a file review that failed to open is rolled back (see
`lgtm--open-review-file'), so it does not assume that every part of the
file review was set up.

REDRAW says whether the overview is redrawn (and shown) at the end:
`redraw' (or nil, the default) redraws it, and `no-redraw' does not.
Callers that redraw the overview themselves, or immediately open another
file review, pass `no-redraw' to avoid a redundant redraw.  Any other
value signals an error, before anything is changed."
  (let* ((redraw-p (cl-ecase redraw
                     ((nil redraw) t)
                     (no-redraw nil)))
         (review (buffer-local-value 'lgtm--review review-buffer))
         (ui-state (lgtm--review-ui review))
         (base-revision-buffer (lgtm--ui-state-base-revision-buffer ui-state))
         (current-revision-buffer (lgtm--ui-state-current-revision-buffer ui-state))
         ;; The base revision buffer is always created for one file review, so
         ;; any ediff session comparing it belongs to this file review.  This
         ;; finds the control buffer of a session whose setup failed before
         ;; `lgtm--initialize-ediff-view' could record it.
         (control-buffers (seq-uniq
                           (seq-filter #'buffer-live-p
                                       (cons (lgtm--ui-state-control-buffer ui-state)
                                             (and (buffer-live-p base-revision-buffer)
                                                  (lgtm--ediff-control-buffers-comparing
                                                   base-revision-buffer)))))))
    (unwind-protect
        (dolist (control-buffer control-buffers)
          (when (buffer-live-p control-buffer)
            (with-demoted-errors "lgtm: error quitting ediff: %S"
              ;; `ediff-buffers' sessions keep their variants, so quitting does
              ;; not kill the revision buffers; `lgtm--release-buffer' decides
              ;; that below.
              (with-current-buffer control-buffer
                (let ((ediff-keep-variants t))
                  (ediff-really-quit nil))))))
      ;; Quitting ediff normally kills the control buffer.  Kill it here if
      ;; quitting failed; the pruning below forgets it.
      (dolist (control-buffer control-buffers)
        (when (buffer-live-p control-buffer)
          (with-demoted-errors "lgtm: error killing the ediff control buffer: %S"
            (kill-buffer control-buffer))))
      (setf (lgtm--ui-state-control-buffer ui-state) nil)

      (with-demoted-errors "lgtm: error clearing the active file: %S"
        (setf (lgtm--review-state review)
              (lgtm--except-value (lgtm--set-active-reviewed-file (lgtm--review-state review) nil))))
      (with-demoted-errors "lgtm: error hiding the comment thread: %S"
        (lgtm--hide-thread-display review))

      ;; Try our best to incrementally clean up buffers.  The current
      ;; revision buffer may be borrowed, in which case releasing it restores
      ;; it instead.
      ;;
      ;; See [ref:buffer-cleanup]
      (with-demoted-errors "lgtm: error releasing the base revision buffer: %S"
        (lgtm--release-buffer review base-revision-buffer))
      (with-demoted-errors "lgtm: error releasing the current revision buffer: %S"
        (lgtm--release-buffer review current-revision-buffer))
      (setf (lgtm--ui-state-base-revision-buffer ui-state) nil
            (lgtm--ui-state-current-revision-buffer ui-state) nil)
      (lgtm--prune-dead-buffers review)

      ;; Restore the window configuration from before `ediff-buffers' ran.
      ;;
      ;; See [ref:ediff-window-config]
      (when-let* ((window-config (lgtm--review-window-config review)))
        (setf (lgtm--review-window-config review) nil)
        (with-demoted-errors "lgtm: error restoring the window configuration: %S"
          (set-window-configuration window-config)))

      ;; Return to the top-level UI
      (when redraw-p
        (with-demoted-errors "lgtm: error redrawing the review: %S"
          (lgtm--render-review-overview-ui review-buffer)
          (lgtm--display-review-buffer review-buffer))))))

(defun lgtm-close-review-file ()
  "Close down the ediff UI for any active file review.

This works from any buffer of the review, whether or not the ediff
control buffer is shown in a window."
  (interactive)
  ;; Resolve the review first: quitting ediff kills the control buffer.
  (lgtm--close-review-file (lgtm--review-root)))


(defun lgtm-submit-comments ()
  "Submit local comments to the server.

After local comments are successfully submitted, they are deleted
from the local cache."
  (interactive)
  (let* ((review (lgtm--current-review))
         (conf (lgtm--state-configuration (lgtm--review-state review)))
         (submit-review-function (lgtm-configuration-submit-review-function conf)))
    (if (and submit-review-function (y-or-n-p "Publish review comments?"))
        (let ((error-result (funcall submit-review-function)))
          (when error-result
            (error "Failed to submit review: `%s'" error-result)))
      (warn "No function is defined to submit the review"))))

(defun lgtm--edit-comment (review-buffer edit-banner-text comment)
  "Open the comment editor for the new COMMENT in REVIEW-BUFFER's review.

This updates the state to mark COMMENT as the comment being edited.
Doing so here ensures that no call can forget to update the current comment.

The EDIT-BANNER-TEXT is displayed as an overlay to show the user what editing
context they are in."
  (let* ((review (buffer-local-value 'lgtm--review review-buffer))
         (ui-state (lgtm--review-ui review))
         (current-comment comment)
         (existing-buffer (lgtm--ui-state-comment-buffer ui-state))
         ;; Each review has its own comment editor, which is reused while it is
         ;; live.  Adopt the buffer before changing its major mode below; the
         ;; back-pointer is permanent-local, so it survives the mode change.
         (buffer (if (buffer-live-p existing-buffer)
                     existing-buffer
                   (lgtm--adopt-buffer
                    review-buffer
                    (generate-new-buffer
                     (format "*lgtm-comment: %s*" (lgtm--review-title (lgtm--review-state review))))))))
    (setf (lgtm--review-state review)
          (lgtm--except-value (lgtm--begin-comment-creation (lgtm--review-state review) comment)))
    (setf (lgtm--ui-state-comment-buffer ui-state) buffer)
    (display-buffer buffer lgtm-comment-buffer-action)
    (with-current-buffer buffer
      (erase-buffer)
      ;; Drop the banner of a previous edit in a reused buffer.
      (delete-all-overlays)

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
  (let* ((review-buffer (lgtm--review-root))
         (review (buffer-local-value 'lgtm--review review-buffer))
         (config (lgtm--state-configuration (lgtm--review-state review)))
         (comment (lgtm--make-new-comment config nil)))
    (lgtm--edit-comment review-buffer "Editing a top level comment" comment)))

(defun lgtm--modified-file-section-at-point ()
  "Return the overview section of the modified file at point.

Its value is the `lgtm--modified-file-ref' of the file.  Signal a
`user-error' if point is not on a modified file section (see
`lgtm--render-review-overview-ui'), including when there is no section
at point."
  (let ((section (magit-section-at)))
    (unless (and section (lgtm--modified-file-ref-p (oref section value)))
      (user-error "Point is not on a modified file"))
    section))

(defun lgtm-mark-selected-modified-file-reviewed ()
  "Mark the modified file selected in the UI as having been reviewed.

Note that opening a modified file in the review UI does not automatically mark
it as reviewed; explicit marking is required to change the state.  Files do not
need to be explicitly marked as reviewed to submit a review."
  (interactive)
  (let* ((review-buffer (lgtm--review-root))
         (review (buffer-local-value 'lgtm--review review-buffer))
         (selected-section (lgtm--modified-file-section-at-point))
         (modified-file (oref selected-section value))
         ;; Read before redrawing, which replaces every section.
         (section-start-pos (marker-position (oref selected-section start)))
         (conf (lgtm--state-configuration (lgtm--review-state review))))
    (funcall (lgtm--file-review-state-backend-mark-reviewed (lgtm-configuration-review-state-backend conf)) modified-file)
    (magit-section-hide selected-section)
    (lgtm--render-review-overview-ui review-buffer)
    (goto-char section-start-pos)))

(defun lgtm-mark-selected-modified-file-unreviewed ()
  "Mark the modified file selected in the UI as having not been reviewed."
  (interactive)
  (let* ((review-buffer (lgtm--review-root))
         (review (buffer-local-value 'lgtm--review review-buffer))
         (modified-file (oref (lgtm--modified-file-section-at-point) value))
         (conf (lgtm--state-configuration (lgtm--review-state review))))
    (funcall (lgtm--file-review-state-backend-mark-unreviewed (lgtm-configuration-review-state-backend conf)) modified-file)
    (lgtm--render-review-overview-ui review-buffer)))

(defun lgtm--ediff-control-window (ui-state)
  "Return the window showing UI-STATE's ediff control buffer, or nil.

Windows on all frames are considered.  This only looks at the control
buffer of UI-STATE, so other ediff sessions are never picked up."
  (when-let* ((buffer (lgtm--ui-state-control-buffer ui-state))
              ((buffer-live-p buffer)))
    (get-buffer-window buffer t)))

(defun lgtm--select-ediff-control-window (ui-state)
  "Select the window showing UI-STATE's ediff control buffer.

Signal a `user-error' if there is no such window."
  (if-let* ((window (lgtm--ediff-control-window ui-state)))
      (select-window window)
    (user-error "No ediff control window for this lgtm review")))

(defun lgtm--move-to-difference (function arg)
  "Call the ediff movement command FUNCTION with ARG for the current review.

FUNCTION is `ediff-next-difference' or `ediff-previous-difference'.
These only work with the ediff control buffer current, so when called
from another buffer (e.g., a revision buffer with `lgtm-minor-mode'),
FUNCTION is run in the review's control buffer.  The control buffer need
not be shown in any window: ediff only needs it to be current.

Ediff may rebuild its window layout (e.g., when the user deleted one of
its windows, or when `lgtm--hide-empty-ediff-pane' hid one), which
selects the control window.  So when called from another buffer, the
window showing that buffer is selected again afterwards, and its point
is moved to the start of the new difference in that buffer, as it is
when moving from the control pane.

Signal a `user-error' if the review has no active file review."
  (let* ((review (lgtm--current-review))
         (control-buffer (lgtm--ui-state-control-buffer (lgtm--review-ui review)))
         (buffer (current-buffer))
         (window (selected-window)))
    (unless (and (lgtm--state-active-reviewed-file (lgtm--review-state review))
                 (buffer-live-p control-buffer))
      (user-error "No file is being reviewed"))
    (if (eq buffer control-buffer)
        (funcall function arg)
      (let ((position
             (with-current-buffer control-buffer
               (funcall function arg)
               (when-let* (((ediff-valid-difference-p))
                           (buffer-type (cond ((eq buffer ediff-buffer-A) 'A)
                                              ((eq buffer ediff-buffer-B) 'B))))
                 (ediff-get-diff-posn buffer-type 'beg))))
            (target (if (and (window-live-p window)
                             (eq (window-buffer window) buffer))
                        window
                      (get-buffer-window buffer))))
        (when target
          (select-window target)
          ;; Ediff positioned the window at the difference, but the point of
          ;; the buffer of the selected window can move afterwards.
          (when position
            (with-current-buffer buffer
              (goto-char position))))))))

(defun lgtm-next-hunk (&optional arg)
  "Go to the next hunk, or the ARGth next one.

This works from the ediff control pane and from the revision buffers."
  (interactive "p")
  (lgtm--move-to-difference #'ediff-next-difference arg))

(defun lgtm-previous-hunk (&optional arg)
  "Go to the previous hunk, or the ARGth previous one.

This works from the ediff control pane and from the revision buffers."
  (interactive "p")
  (lgtm--move-to-difference #'ediff-previous-difference arg))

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

          (with-selected-window (lgtm--ediff-control-window ui-state)
            (let ((last-command-event ?b))
              (ediff-jump-to-difference-at-point nil)))

          (when current-file-location
            (with-selected-window (get-buffer-window current-revision-buffer)
              (goto-char current-file-location)))

          (when base-file-location
            (with-selected-window (get-buffer-window base-revision-buffer)
              (goto-char base-file-location))))
      ;; Ediff only needs its control buffer current, not its window shown.
      (with-current-buffer (lgtm--ui-state-control-buffer ui-state)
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

(defun lgtm--render-comment-thread (comment-manager selected-index threads thread target-buffer)
  "Render THREAD of THREADS into TARGET-BUFFER using magit-sections.

The comments are read from COMMENT-MANAGER.  The SELECTED-INDEX is passed
in so that the highlighted comment in the thread (if any) can be rendered
distinctively.

Returns the position (as a `marker') of the selected comment in the
thread.  There is an invariant that there is always a selected comment
in each active thread, so this always returns non-nil."
  (let ((linear-comments (lgtm-comment-thread-linearize-with-depth
                          threads comment-manager 0 thread))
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

(defun lgtm--effective-thread-display ()
  "Return the value of `lgtm-comment-thread-display' to use.

`posframe' falls back to `side-window' where posframes do not work."
  (if (and (eq lgtm-comment-thread-display 'posframe)
           (not (posframe-workable-p)))
      'side-window
    lgtm-comment-thread-display))

(defun lgtm--comment-header-line (comment)
  "Return the one-line header (author, time, draft status) of COMMENT."
  (let* ((timestamp (lgtm-comment-created-timestamp comment))
         (time-str (if timestamp (lgtm--format-timestamp timestamp) "")))
    (concat "| " (lgtm-comment-author comment) " at " time-str
            (if (not (lgtm-comment-is-published comment)) " [DRAFT]")
            " |")))

(defun lgtm--render-comment-lines (comment indent face)
  "Return COMMENT rendered for an overlay as a list of lines.

Each line ends in a newline and has FACE.  The lines are indented by
INDENT columns."
  (let ((text (with-temp-buffer
                (lgtm--render-string-with-comment-mode
                 (concat (lgtm--comment-header-line comment) "\n\n" (lgtm-comment-content comment))
                 indent)
                (buffer-string))))
    (mapcar (lambda (line) (propertize (concat line "\n") 'face face))
            (split-string (string-trim-right text "\n+") "\n"))))

(defun lgtm--thread-lines (comment-manager selected-ref threads thread indent)
  "Return all comments of THREAD of THREADS rendered as overlay lines.

The comments are read from COMMENT-MANAGER and indented by INDENT plus
their reply depth.  The comment whose ref is SELECTED-REF is highlighted.
Return (LINES . SELECTED-LINE), where SELECTED-LINE is the index of the
first line of the selected comment (0 if it is not in THREAD)."
  (let ((lines nil)
        (selected-line 0))
    (seq-doseq (positioned-comment (lgtm-comment-thread-linearize-with-depth
                                    threads comment-manager 0 thread))
      (let* ((comment (aref positioned-comment 1))
             (is-selected (equal (lgtm-comment-ref comment) selected-ref))
             (face (if is-selected 'lgtm-selected-comment-face 'lgtm-default-comment-face)))
        (when lines
          (push (propertize "\n" 'face 'lgtm-default-comment-face) lines))
        (when is-selected
          (setq selected-line (length lines)))
        (dolist (line (lgtm--render-comment-lines
                       comment (+ indent (* tab-width (aref positioned-comment 0))) face))
          (push line lines))))
    (cons (nreverse lines) selected-line)))

(defun lgtm--thread-summary-line (comment-manager threads thread indent)
  "Return a one-line summary of THREAD of THREADS, indented by INDENT.

The comments are read from COMMENT-MANAGER.  This is how threads that
are not selected are shown when `lgtm-comment-thread-display' is
`collapsed'."
  (let* ((comments (lgtm-comment-thread-linearize-with-depth threads comment-manager 0 thread))
         (root (aref (seq-first comments) 1))
         (replies (1- (length comments)))
         (first-line (car (split-string (string-trim (lgtm-comment-content root)) "\n"))))
    (propertize (concat (make-string indent ?\s)
                        "▸ " (lgtm-comment-author root)
                        (if (lgtm-comment-is-published root) "" " [DRAFT]")
                        ": " (truncate-string-to-width first-line 60 nil nil "…")
                        (cond ((= replies 1) "  [1 reply]")
                              ((> replies 1) (format "  [%d replies]" replies))
                              (t ""))
                        "\n")
                'face 'lgtm-default-comment-face)))

(defun lgtm--window-lines (lines offset max-lines)
  "Return the part of LINES that an overlay of MAX-LINES lines shows.

OFFSET is the index of the first line to show; it is clamped so that the
view never extends past either end of LINES.  MAX-LINES nil shows every
line.  Return (VISIBLE CLAMPED-OFFSET LINES-BELOW)."
  (let* ((total (length lines))
         (count (if max-lines (max 1 max-lines) total))
         (offset (max 0 (min offset (- total count))))
         (end (min total (+ offset count))))
    (list (seq-subseq lines offset end) offset (- total end))))

(defun lgtm--overlay-indicator (count where hint face)
  "Return a line saying that COUNT lines are WHERE (above/below), plus HINT.
It is shown with FACE."
  (propertize (format "  ⋮ %d more line%s %s%s\n" count (if (= count 1) "" "s") where hint)
              'face (list 'italic face)))

(defun lgtm--overlay-string (lines face offset hint)
  "Return the overlay text showing LINES from OFFSET with FACE.

At most `lgtm-comment-overlay-max-lines' of LINES are shown; lines left
out are summarized by an indicator line, the one below followed by HINT.
Return (STRING . CLAMPED-OFFSET)."
  (pcase-let ((`(,visible ,offset ,below)
               (lgtm--window-lines lines offset lgtm-comment-overlay-max-lines)))
    (cons (concat (when (> offset 0) (lgtm--overlay-indicator offset "above" "" face))
                  (apply #'concat visible)
                  (when (> below 0) (lgtm--overlay-indicator below "below" hint face))
                  ;; Leave a blank line between the comment and the code.
                  (propertize "\n" 'face face))
          offset)))

(defun lgtm--thread-overlay-text (ui-state comment-manager selected-index threads thread display indent)
  "Return the overlay text of THREAD of THREADS, indented by INDENT.

The comments are read from COMMENT-MANAGER.  SELECTED-INDEX is the
selected comment, if any; DISPLAY is the value of
`lgtm-comment-thread-display' in effect.  When the full selected thread
is shown inline, its scroll position is read from (and clamped in)
UI-STATE."
  (let* ((root (lgtm--comment-manager-get comment-manager (lgtm--comment-thread-value thread)))
         ;; Threads are compared by root ref: every update rebuilds the thread values
         (is-selected (and selected-index
                           (equal (lgtm--comment-thread-value (lgtm--selected-comment-thread selected-index))
                                  (lgtm--comment-thread-value thread))))
         (inline-p (memq display '(inline collapsed))))
    (cond
     ((and is-selected inline-p)
      ;; The whole thread, scrollable with `lgtm-scroll-thread-forward'.
      (let* ((selected-ref (lgtm--selected-comment-comment selected-index))
             (lines-and-line (lgtm--thread-lines comment-manager selected-ref threads thread indent)))
        (unless (equal selected-ref (lgtm--ui-state-inline-scroll-anchor ui-state))
          (setf (lgtm--ui-state-inline-scroll-anchor ui-state) selected-ref
                (lgtm--ui-state-inline-scroll-offset ui-state) (cdr lines-and-line)))
        (let ((string-and-offset
               (lgtm--overlay-string
                (car lines-and-line) 'lgtm-selected-comment-face
                (lgtm--ui-state-inline-scroll-offset ui-state)
                (format " (%s to scroll)"
                        (substitute-command-keys "\\<lgtm-minor-mode-map>\\[lgtm-scroll-thread-forward]")))))
          (setf (lgtm--ui-state-inline-scroll-offset ui-state) (cdr string-and-offset))
          (car string-and-offset))))
     ((and (not is-selected) (eq display 'collapsed))
      (concat (lgtm--thread-summary-line comment-manager threads thread indent)
              (propertize "\n" 'face 'lgtm-default-comment-face)))
     (t
      ;; A preview of the root comment.
      (let ((face (if is-selected 'lgtm-selected-comment-face 'lgtm-default-comment-face)))
        (car (lgtm--overlay-string
              (lgtm--render-comment-lines root indent face) face 0
              (cond ((not is-selected) " (select the thread to read more)")
                    ((eq display 'posframe) " (see the thread popup)")
                    (t " (see the thread window)")))))))))

(defun lgtm--add-comment-overlays (review buffer selected-index depth threads thread &optional no-scroll)
  "Add overlays for THREAD of THREADS in the currently-viewed file BUFFER.

The comments are read from the state of REVIEW.  The SELECTED-INDEX is
the highlighted comment, if any.  Indent the comment according to DEPTH,
which encodes the reply structure.

If THREAD is selected, it is also shown according to
`lgtm-comment-thread-display', and BUFFER is scrolled to it unless
NO-SCROLL is non-nil."
  (let* ((ui-state (lgtm--review-ui review))
         (comment-manager (lgtm--state-comment-manager (lgtm--review-state review)))
         (display (lgtm--effective-thread-display))
         (root-comment (lgtm--comment-manager-get comment-manager
                                                  (lgtm--comment-thread-value thread)))
         (is-selected (and selected-index
                           (equal (lgtm--comment-thread-value (lgtm--selected-comment-thread selected-index))
                                  (lgtm--comment-thread-value thread)))))

    ;; Install the region overlay
    (let* ((ov (lgtm--get-comment-region-overlay buffer root-comment)))
      (overlay-put ov 'lgtm-comment-id (lgtm-comment-ref root-comment))
      (overlay-put ov 'lgtm-overlay-type 'region)
      (overlay-put ov 'face 'ansi-color-fast-blink))

    ;; Install the header overlay
    (let ((ov (lgtm--get-comment-header-overlay buffer root-comment)))
      (overlay-put ov 'lgtm-comment-id (lgtm-comment-ref root-comment))
      (overlay-put ov 'lgtm-overlay-type 'header)
      (overlay-put ov 'before-string
                   (lgtm--thread-overlay-text ui-state comment-manager selected-index
                                              threads thread display (* tab-width depth))))

    (when is-selected
      ;; Scroll the window to the selected comment so that is visible
      (unless no-scroll
        (when-let* ((window (get-buffer-window buffer)))
          (with-current-buffer buffer
            (with-selected-window window
              (goto-char (point-min))
              (forward-line (1- (lgtm-comment-file-location-start-line
                                 (lgtm--comment-file-location root-comment))))))))
      ;; Placing the popup depends on the window layout, so do it last.
      (lgtm--show-thread review buffer selected-index threads thread display))))

(defun lgtm--live-buffer-window (buffer)
  "Return the window showing BUFFER on the selected frame, or nil."
  (and (buffer-live-p buffer) (get-buffer-window buffer)))

(defun lgtm--thread-frame-placement (ui-state commented-buffer)
  "Return where to put the comment thread popup, as (WINDOW . SIDE).

When both ediff panes of UI-STATE are visible, the popup covers the
pane that is not focused, so that the code being discussed stays
visible: SIDE is `cover'.  If neither pane is selected (e.g., the
comment editor is), the popup covers the pane that does not show
COMMENTED-BUFFER, the buffer of the thread.  Otherwise the popup goes on
the right side of the visible pane: SIDE is `right'."
  (let ((base-window (lgtm--live-buffer-window (lgtm--ui-state-base-revision-buffer ui-state)))
        (current-window (lgtm--live-buffer-window (lgtm--ui-state-current-revision-buffer ui-state)))
        (selected (selected-window)))
    (if (and base-window current-window (not (eq base-window current-window)))
        (let ((focused (if (memq selected (list base-window current-window))
                           selected
                         (get-buffer-window commented-buffer))))
          (cons (if (eq focused base-window) current-window base-window) 'cover))
      (cons (or base-window current-window selected) 'right))))

(defun lgtm--thread-frame-size (window side)
  "Return the size of the thread popup placed at SIDE of WINDOW.

Return (COLUMNS . MAX-LINES); see `lgtm-comment-thread-frame-width' and
`lgtm-comment-thread-frame-height'.  The popup always fits in WINDOW."
  (let* ((body-width (window-body-width window))
         (width (pcase lgtm-comment-thread-frame-width
                  ((pred integerp) lgtm-comment-thread-frame-width)
                  ((pred floatp) (floor (* lgtm-comment-thread-frame-width body-width)))
                  (_ (if (eq side 'cover) body-width (/ body-width 2))))))
    ;; Leave room for the border.
    (cons (max 1 (min width (1- body-width)))
          (max 1 (min lgtm-comment-thread-frame-height (1- (window-body-height window)))))))

(defun lgtm--thread-frame-hide-p (ui-state review-buffer)
  "Return non-nil if the thread popup of UI-STATE should be hidden.

The popup is hidden when the selected window shows a buffer that is not
part of the review of REVIEW-BUFFER, or when it is the pane the popup
covers."
  (let* ((window (selected-window))
         (buffer (window-buffer window)))
    (cond ((minibufferp buffer) nil)
          ((not (buffer-live-p review-buffer)) t)
          ((eq window (lgtm--ui-state-covered-window ui-state)) t)
          (t (not (or (eq buffer review-buffer)
                      (eq (buffer-local-value 'lgtm--review-buffer buffer) review-buffer)))))))

(defun lgtm--show-thread-frame (ui-state commented-buffer thread-buffer selected-pos)
  "Show THREAD-BUFFER in the thread popup of UI-STATE.

COMMENTED-BUFFER is the revision buffer of the thread; see
`lgtm--thread-frame-placement'.  The popup is scrolled to SELECTED-POS."
  (pcase-let* ((`(,window . ,side) (lgtm--thread-frame-placement ui-state commented-buffer))
               (`(,width . ,max-height) (lgtm--thread-frame-size window side))
               (review-buffer (buffer-local-value 'lgtm--review-buffer thread-buffer)))
    (setf (lgtm--ui-state-covered-window ui-state) (and (eq side 'cover) window))
    (posframe-show thread-buffer
                   :poshandler (lambda (info)
                                 (pcase-let ((`(,left ,top ,right ,_bottom)
                                              (window-inside-pixel-edges window)))
                                   (if (eq side 'cover)
                                       (cons left top)
                                     (cons (max left (- right (plist-get info :posframe-width))) top))))
                   :width width
                   :max-height max-height
                   :min-height 1
                   :border-width 1
                   :border-color "black"
                   :hidehandler (lambda (_info) (lgtm--thread-frame-hide-p ui-state review-buffer)))
    ;; Scroll the contents of the posframe to ensure the active comment is visible.  We have
    ;; to do this after showing it, as showing the frame seems to reset the point.  I.e.,
    ;; setting the point when rendering the contents of the comment buffer seems to have no
    ;; effect.
    (posframe-funcall thread-buffer #'goto-char selected-pos)))

(defun lgtm--thread-windows (thread-buffer)
  "Return the windows showing THREAD-BUFFER, other than in its popup."
  (seq-remove (lambda (window) (frame-parameter (window-frame window) 'posframe-buffer))
              (get-buffer-window-list thread-buffer nil t)))

(defun lgtm--delete-thread-frame (ui-state)
  "Delete the thread popup of UI-STATE, if any."
  (setf (lgtm--ui-state-covered-window ui-state) nil)
  (when-let* ((name (lgtm--ui-state-posframe-buffer ui-state)))
    (posframe-delete-frame name)))

(defun lgtm--quit-thread-windows (ui-state)
  "Quit the windows showing the thread buffer of UI-STATE, if any."
  (when-let* ((buffer (get-buffer (or (lgtm--ui-state-posframe-buffer ui-state) ""))))
    (dolist (window (lgtm--thread-windows buffer))
      (quit-window nil window))))

(defun lgtm--hide-thread-display (review)
  "Hide the selected thread of REVIEW, wherever it is shown."
  (let ((ui-state (lgtm--review-ui review)))
    (lgtm--delete-thread-frame ui-state)
    (lgtm--quit-thread-windows ui-state)))

(defun lgtm--show-thread (review commented-buffer selected-index threads thread display)
  "Show THREAD of THREADS, the selected thread of REVIEW, per DISPLAY.

DISPLAY is the value of `lgtm-comment-thread-display' in effect.  The
thread is in COMMENTED-BUFFER, and SELECTED-INDEX is the selected
comment.  When the thread is only shown inline, any popup or window
showing a thread is hidden."
  (let ((ui-state (lgtm--review-ui review)))
    (if (not (memq display '(posframe side-window)))
        (lgtm--hide-thread-display review)
      (let* ((comment-manager (lgtm--state-comment-manager (lgtm--review-state review)))
             (thread-buffer (get-buffer-create (lgtm--ui-state-posframe-buffer ui-state)))
             (selected-pos (lgtm--render-comment-thread comment-manager selected-index
                                                        threads thread thread-buffer)))
        (pcase display
          ('posframe
           (lgtm--quit-thread-windows ui-state)
           (lgtm--show-thread-frame ui-state commented-buffer thread-buffer selected-pos))
          ('side-window
           (lgtm--delete-thread-frame ui-state)
           (when-let* ((window (display-buffer thread-buffer lgtm-comment-thread-window-action)))
             (set-window-start window selected-pos)
             (set-window-point window selected-pos))))))))

(defun lgtm--init-comment-overlays (review modified-file &optional no-scroll)
  "Initialize comment overlays for the given MODIFIED-FILE file.

This reads the comments from the state of REVIEW and the buffers from its
UI state.  The selected thread, if any, is shown according to
`lgtm-comment-thread-display', and its buffer is scrolled to it unless
NO-SCROLL is non-nil.  If no thread is selected, the thread display is
hidden."
  (let* ((state (lgtm--review-state review))
         (ui-state (lgtm--review-ui review))
         (comment-manager (lgtm--state-comment-manager state))
         (modified-file-state (lgtm--file-state state modified-file))
         (selected-comment (lgtm--modified-file-state-selected-comment modified-file-state))
         (base-pool (lgtm--modified-file-state-base-threads modified-file-state))
         (current-pool (lgtm--modified-file-state-current-threads modified-file-state))
         (base-threads (lgtm--comment-threads-as-alist base-pool comment-manager))
         (current-threads (lgtm--comment-threads-as-alist current-pool comment-manager))
         (base-buffer (lgtm--ui-state-base-revision-buffer ui-state))
         (current-buffer (lgtm--ui-state-current-revision-buffer ui-state)))

    (seq-doseq (threads-at-loc base-threads)
      (let ((threads (aref threads-at-loc 1)))
        (seq-doseq (thread threads)
          (lgtm--add-comment-overlays review base-buffer selected-comment 0 base-pool thread no-scroll))))

    (seq-doseq (threads-at-loc current-threads)
      (let ((threads (aref threads-at-loc 1)))
        (seq-doseq (thread threads)
          (lgtm--add-comment-overlays review current-buffer selected-comment 0 current-pool thread no-scroll))))

    (unless selected-comment
      (setf (lgtm--ui-state-inline-scroll-anchor ui-state) nil)
      (lgtm--hide-thread-display review))))

(defun lgtm--scroll-window-by (arg direction)
  "Scroll the selected window by ARG lines (nil: a screen) in DIRECTION.
DIRECTION is 1 to scroll forward and -1 to scroll backward."
  (condition-case nil
      (if (> direction 0) (scroll-up arg) (scroll-down arg))
    ((beginning-of-buffer end-of-buffer) nil)))

(defun lgtm--scroll-thread (arg direction)
  "Scroll the selected thread by ARG lines (nil: a screen) in DIRECTION.

DIRECTION is 1 to scroll forward and -1 to scroll backward.  This
scrolls the thread popup or window if there is one, and otherwise the
thread's overlay."
  (let* ((review (lgtm--current-review))
         (state (lgtm--review-state review))
         (ui-state (lgtm--review-ui review))
         (modified-file (lgtm--state-active-reviewed-file state))
         (selected (and modified-file
                        (lgtm--modified-file-state-selected-comment (lgtm--file-state state modified-file))))
         (thread-buffer (get-buffer (or (lgtm--ui-state-posframe-buffer ui-state) ""))))
    (unless selected
      (user-error "No comment thread is selected"))
    (pcase (lgtm--effective-thread-display)
      ('posframe
       (unless (and thread-buffer (get-buffer-window thread-buffer t))
         (user-error "The comment thread is not shown"))
       (posframe-funcall thread-buffer #'lgtm--scroll-window-by arg direction))
      ('side-window
       (if-let* ((window (and thread-buffer (car (lgtm--thread-windows thread-buffer)))))
           (with-selected-window window
             (lgtm--scroll-window-by arg direction))
         (user-error "The comment thread is not shown")))
      (_
       (let ((amount (or arg (max 1 (1- (or lgtm-comment-overlay-max-lines 1))))))
         (cl-incf (lgtm--ui-state-inline-scroll-offset ui-state) (* direction amount))
         (lgtm--init-comment-overlays review modified-file 'no-scroll))))))

(defun lgtm-scroll-thread-forward (&optional arg)
  "Scroll the selected comment thread forward by ARG lines, or by a screen.

The thread is scrolled wherever it is shown; see
`lgtm-comment-thread-display'."
  (interactive "P")
  (lgtm--scroll-thread (and arg (prefix-numeric-value arg)) 1))

(defun lgtm-scroll-thread-backward (&optional arg)
  "Scroll the selected comment thread backward by ARG lines, or by a screen.

The thread is scrolled wherever it is shown; see
`lgtm-comment-thread-display'."
  (interactive "P")
  (lgtm--scroll-thread (and arg (prefix-numeric-value arg)) -1))

(defun lgtm--initialize-ediff-view (review-buffer modified-file)
  "Initialize the ediff view of MODIFIED-FILE in REVIEW-BUFFER's review.

The revision buffers are read from the review's UI state.  The ediff
control buffer is recorded in the UI state and adopted by the review.
MODIFIED-FILE is marked as the active reviewed file only once the ediff
session is up.

This does not clean up if it fails; `lgtm--open-review-file' does."
  (let* ((review (buffer-local-value 'lgtm--review review-buffer))
         (ui-state (lgtm--review-ui review))
         (control-buffer nil))
    ;; Save the window configuration in the review so that closing the file
    ;; review can restore it.
    ;;
    ;; [tag:ediff-window-config]
    (setf (lgtm--review-window-config review) (current-window-configuration))
    (cl-letf* (((symbol-function #'ediff-set-keys) #'ignore)
               (base-revision-buffer (lgtm--ui-state-base-revision-buffer ui-state))
               (current-revision-buffer (lgtm--ui-state-current-revision-buffer ui-state)))
      ;; Ediff runs its startup hooks with the new control buffer current.
      ;; Capturing it there does not depend on which window ends up selected
      ;; (see `ediff-select-control-window-on-setup').
      ;;
      ;; Record and adopt the control buffer right away: closing the file
      ;; review quits ediff through it, and `lgtm--hide-empty-ediff-pane' and
      ;; the commands bound in `lgtm-ediff-mode' find the review through it.
      (ediff-buffers base-revision-buffer current-revision-buffer
                     (list (lambda ()
                             (setq control-buffer (current-buffer))
                             (setf (lgtm--ui-state-control-buffer ui-state) control-buffer)
                             (lgtm--adopt-buffer review-buffer control-buffer))))
      (cl-assert (buffer-live-p control-buffer) t "Ediff did not create a control buffer")

      ;; Only now is there a file review for the commands that check the
      ;; active file to act on.
      (setf (lgtm--review-state review)
            (lgtm--except-value (lgtm--set-active-reviewed-file (lgtm--review-state review) modified-file)))

      ;; Set bindings for the ediff control pane
      (with-selected-window (lgtm--ediff-control-window ui-state)
        (lgtm-ediff-mode)
        ;; Ediff rebuilds its window layout in response to many commands (e.g.,
        ;; `ediff-recenter'); re-hide the empty pane whenever that happens.  This
        ;; must be added after `lgtm-ediff-mode', as changing the major mode
        ;; clears buffer-local hooks.
        (add-hook 'ediff-after-setup-windows-hook #'lgtm--hide-empty-ediff-pane nil t))

      (lgtm--init-comment-overlays review modified-file)
      (lgtm--restore-saved-buffer-locations ui-state modified-file)

      (with-selected-window (lgtm--ediff-control-window ui-state)
        (lgtm--hide-empty-ediff-pane)))))

(defun lgtm--hide-empty-ediff-pane ()
  "Delete the ediff pane for the empty side of an added or deleted file.

These panes don't add any information and just take up screen space.  This
must be called with the ediff control buffer current; the control buffer
must have been adopted by a review (see `lgtm--adopt-buffer').  This is
also run from `ediff-after-setup-windows-hook', so it does nothing if the
buffer is not part of a live review."
  (when-let* ((review (condition-case nil
                          (lgtm--current-review)
                        (user-error nil)))
              (modified-file (lgtm--state-active-reviewed-file (lgtm--review-state review)))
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
  (let* ((review (lgtm--current-review))
         (active-reviewed-file (lgtm--state-active-reviewed-file (lgtm--review-state review))))
    (when active-reviewed-file
      (lgtm--update-state review lgtm-select-next-thread
                          (or (lgtm--get-selected-buffer-tag review)
                              (error "Either the base or current buffer must be selected")))
      (lgtm--init-comment-overlays review active-reviewed-file))))

(defun lgtm-previous-thread ()
  "Select the previous comment in the current file version being reviewed."
  (interactive)
  (let* ((review (lgtm--current-review))
         (active-reviewed-file (lgtm--state-active-reviewed-file (lgtm--review-state review))))
    (when active-reviewed-file
      (lgtm--update-state review lgtm-select-previous-thread
                          (or (lgtm--get-selected-buffer-tag review)
                              (error "Either the base or current buffer must be selected")))
      (lgtm--init-comment-overlays review active-reviewed-file))))

(defun lgtm-next-comment ()
  "Select the next comment in the current thread."
  (interactive)
  (let* ((review (lgtm--current-review))
         (active-reviewed-file (lgtm--state-active-reviewed-file (lgtm--review-state review))))
    (when active-reviewed-file
      (lgtm--update-state review lgtm-select-next-comment)
      (lgtm--init-comment-overlays review active-reviewed-file))))

(defun lgtm-previous-comment ()
  "Select the previous comment in the current thread."
  (interactive)
  (let* ((review (lgtm--current-review))
         (active-reviewed-file (lgtm--state-active-reviewed-file (lgtm--review-state review))))
    (when active-reviewed-file
      (lgtm--update-state review lgtm-select-previous-comment)
      (lgtm--init-comment-overlays review active-reviewed-file))))

(defun lgtm-clear-selected-comment ()
  "Deselect the currently selected comment in the current review buffer."
  (interactive)
  (let* ((review (lgtm--current-review))
         (active-reviewed-file (lgtm--state-active-reviewed-file (lgtm--review-state review))))
    (when active-reviewed-file
      (lgtm--update-state review lgtm--clear-selection)
      (lgtm--init-comment-overlays review active-reviewed-file))))

(defun lgtm-review-selected-modified-file ()
  "Show the review UI for the modified file selected in the overview UI."
  (interactive)
  (let ((review-buffer (lgtm--review-root))
        (modified-file (oref (lgtm--modified-file-section-at-point) value)))
    (lgtm--open-review-file review-buffer modified-file)))

(defun lgtm--open-review-file (review-buffer modified-file)
  "Open the file review of MODIFIED-FILE in REVIEW-BUFFER's review.

A file review that is already open in the review is closed first.  If
opening fails (or is interrupted), the partly opened file review is
rolled back with `lgtm--close-review-file' and the error propagates, so
the review is left with no active file and no ediff session."
  (let* ((review (buffer-local-value 'lgtm--review review-buffer))
         (ui-state (lgtm--review-ui review))
         (opened nil))
    ;; Starting a second ediff session would overwrite the buffers and the
    ;; saved window configuration of the first one in the UI state.  The
    ;; overview is not redrawn in between: the new ediff session replaces it
    ;; right away, and closing (or rolling back) that session redraws it.
    (when (or (lgtm--state-active-reviewed-file (lgtm--review-state review))
              (buffer-live-p (lgtm--ui-state-control-buffer ui-state)))
      (lgtm--close-review-file review-buffer 'no-redraw))
    (unwind-protect
        (progn
          (lgtm--setup-review-buffers review-buffer modified-file)
          (lgtm--initialize-ediff-view review-buffer modified-file)
          (setq opened t))
      (unless opened
        (lgtm--close-review-file review-buffer)))))

(defun lgtm-reply-to-selected-comment ()
  "Create a reply to the selected comment, if any."
  (interactive)
  (let* ((review-buffer (lgtm--review-root))
         (review (buffer-local-value 'lgtm--review review-buffer))
         (state (lgtm--review-state review))
         (active-reviewed-file (lgtm--state-active-reviewed-file state)))
    (if active-reviewed-file
        (let* ((active-file-state (lgtm--file-state state active-reviewed-file))
               (comment-manager (lgtm--state-comment-manager state))
               (selected-comment (lgtm--modified-file-state-selected-comment active-file-state)))
          (when selected-comment
            (let* ((parent-comment-ref (lgtm--selected-comment-comment selected-comment))
                   (parent-comment (lgtm--comment-manager-get comment-manager parent-comment-ref))
                   (reply-to-id (lgtm-comment-reply-to-id parent-comment))
                   (config (lgtm--state-configuration state))
                   (loc (lgtm-comment-location parent-comment))
                   (reply-comment (lgtm--make-new-comment config reply-to-id loc)))

              (lgtm--edit-comment review-buffer "Editing reply comment" reply-comment))))
      ;; This is a top-level comment
      (let* ((current-section (magit-current-section))
             (attached-value (oref current-section value)))
        (if (lgtm-comment-p attached-value)
          (let* ((reply-to-id (lgtm-comment-reply-to-id attached-value))
                 (config (lgtm--state-configuration state))
                 (reply-comment (lgtm--make-new-comment config reply-to-id)))
            (lgtm--edit-comment review-buffer "Editing top-level reply comment" reply-comment))
          (warn "Selected section is not a comment that can be replied to"))))))

(defun lgtm--create-comment-at-point (review)
  "Create a new comment at the point based on the state of REVIEW."
  (let* ((state (lgtm--review-state review))
         (config (lgtm--state-configuration state))
         (active-reviewed-file (lgtm--state-active-reviewed-file state))
         (selected-buffer-tag (lgtm--get-selected-buffer-tag review)))
    (cl-assert (not (eq nil selected-buffer-tag)) t "This function must be called in the context of an active review.")
    (let* ((loc (lgtm-comment-location-at-point active-reviewed-file selected-buffer-tag)))
      (lgtm--make-new-comment config nil loc))))

(defun lgtm-conversation-dwim ()
  "Create or edit a comment in the review UI.

If the comment is new/draft, edit it.  Otherwise, create a reply and edit it."
  (interactive)
  (let* ((review-buffer (lgtm--review-root))
         (comment (lgtm--create-comment-at-point (buffer-local-value 'lgtm--review review-buffer))))
    ;; After we get the location, clear the mark in case the user had highlighted a region to
    ;; comment on
    (deactivate-mark)
    (lgtm--edit-comment review-buffer "Editing a new file comment" comment)))

(defun lgtm-jump-to-ediff-control-pane ()
  "From the ediff review panes, jump back to the control pane."
  (interactive)
  (lgtm--select-ediff-control-window (lgtm--review-ui (lgtm--current-review))))

(defun lgtm-approve ()
  "Approve the review.

This uses the approval function from the configuration, if defined,
to submit the approval to the server."
  (interactive)
  (let* ((review (lgtm--current-review))
         (conf (lgtm--state-configuration (lgtm--review-state review)))
         (approve-function (lgtm-configuration-approve-review-function conf)))
    (message "Approving review")
    (if (and approve-function (y-or-n-p "Approve change?"))
        (funcall approve-function)
      (warn "No review approval function is defined"))))

(defun lgtm--shutdown-review (review-buffer)
  "Shut down the review owned by REVIEW-BUFFER by killing REVIEW-BUFFER.

The cleanup itself (releasing the review's buffers and running the
backend shutdown hook) is done by `lgtm--kill-review-buffer', so killing
the buffer in any other way cleans up the same way."
  (kill-buffer review-buffer))

(defun lgtm-shutdown ()
  "Shut down the LGTM review that the current buffer belongs to."
  (interactive)
  (lgtm--shutdown-review (lgtm--review-root)))

(defun lgtm-refresh-remote-conversations ()
  "Re-fetch the remote conversation state.

This function overwrites all of the comment state.  If there are any
unpublished comments, it asks the user to confirm that unpublished
comments will be lost."
  (interactive)
  (let* ((review-buffer (lgtm--review-root))
         (review (buffer-local-value 'lgtm--review review-buffer))
         (conf (lgtm--state-configuration (lgtm--review-state review)))
         (get-remote-conversations (lgtm-configuration-get-remote-conversations-function conf)))

    (if get-remote-conversations
        (progn
          ;; Replaces all comment state; on failure the state is unchanged
          (setf (lgtm--review-state review)
                (lgtm--except-value (lgtm-add-remote-comments (lgtm--review-state review))))
          (message "Fetched %d comments"
                   (hash-table-count (lgtm--comment-manager-comments (lgtm--state-comment-manager (lgtm--review-state review)))))

          ;; Immediately re-render the UI to reflect the change
          ;;
          ;; The only outstanding comment references are in the Magit sections containing comments.
          ;; They will all be cleared by this operation.
          ;; Close without redrawing: the redraw below shows the overview
          ;; either way.
          (when (lgtm--state-active-reviewed-file (lgtm--review-state review))
            (lgtm--close-review-file review-buffer 'no-redraw))
          (lgtm--render-review-overview-ui review-buffer)
          (lgtm--display-review-buffer review-buffer))
      (warn "No remote conversation fetching function defined"))))

(defun lgtm-start (conf)
  "Review the given changeset.

The backend-specific entrypoint is expected to pass in the necessary CONF.

Several reviews can run at once, each in its own top-level buffer.  If a
review of the same changeset (by `lgtm-configuration-changeset-url') is
already running, switch to its buffer instead of starting another one.
In that case CONF is not used, so its shutdown hook is run right away to
release whatever the backend set up for it.

Return the top-level review buffer."
  (seq-doseq (repository (lgtm-configuration-repositories conf))
    (cl-assert (file-name-absolute-p (lgtm-repository-path repository)) t "All repository paths must be absolute"))

  (if-let* ((existing-buffer (lgtm--find-review-buffer (lgtm-configuration-changeset-url conf))))
      (let ((shutdown-hook (lgtm-configuration-shutdown-hook conf))
            (existing-conf (lgtm--state-configuration
                            (lgtm--review-state (buffer-local-value 'lgtm--review existing-buffer)))))
        (message "Switching to the running review of %s" (lgtm-configuration-changeset-url conf))
        ;; Never run the hook that the running review still depends on.
        (when (and shutdown-hook
                   (not (eq shutdown-hook (lgtm-configuration-shutdown-hook existing-conf))))
          (funcall shutdown-hook))
        (lgtm--render-review-overview-ui existing-buffer)
        (lgtm--display-review-buffer existing-buffer)
        existing-buffer)

    (message "Start review")

    (let* ((get-remote-conversations (lgtm-configuration-get-remote-conversations-function conf))
           (modified-files (lgtm--compute-modified-files (lgtm-configuration-repositories conf)))
           (state (lgtm--state-initial conf modified-files)))

      (when get-remote-conversations
        (setq state (lgtm--except-value (lgtm-add-remote-comments state))))

      (let ((review-buffer (lgtm--make-review-buffer state)))
        (lgtm--render-review-overview-ui review-buffer)
        (lgtm--display-review-buffer review-buffer)
        review-buffer))))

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
    (define-key map (kbd "M-<next>") #'lgtm-scroll-thread-forward)
    (define-key map (kbd "M-<prior>") #'lgtm-scroll-thread-backward)
    (define-key map (kbd "C-M-v") #'lgtm-scroll-thread-forward)
    (define-key map (kbd "C-M-S-v") #'lgtm-scroll-thread-backward)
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
            (define-key map (kbd "M-<next>") #'lgtm-scroll-thread-forward)
            (define-key map (kbd "M-<prior>") #'lgtm-scroll-thread-backward)
            (define-key map (kbd "C-M-v") #'lgtm-scroll-thread-forward)
            (define-key map (kbd "C-M-S-v") #'lgtm-scroll-thread-backward)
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
            (define-key map (kbd "M-<next>") #'lgtm-scroll-thread-forward)
            (define-key map (kbd "M-<prior>") #'lgtm-scroll-thread-backward)
            (define-key map (kbd "C-M-v") #'lgtm-scroll-thread-forward)
            (define-key map (kbd "C-M-S-v") #'lgtm-scroll-thread-backward)
            (define-key map (kbd "n") #'lgtm-next-hunk)
            (define-key map (kbd "p") #'lgtm-previous-hunk)

            map))

(provide 'lgtm)

;;; lgtm.el ends here
