;;; lgtm-core.el --- Review changesets with Ediff core functions -*- lexical-binding: t; -*-

;; Copyright (C) 2022-2023 Niklas Eklund
;; Copyright (C) 2026 Tristan Ravitch

;; Author: Tristan Ravitch <tristan@ravit.ch>, Niklas Eklund <niklas.eklund@posteo.net>
;; Maintainer: Tristan Ravitch <tristan@ravit.ch>
;; URL: https://github.com/travitch/lgtm.el
;; Version: 0.1.0
;; Package-Requires: ((emacs "29.1") (magit-section "4.3.5"))
;; Keywords: convenience tools, git, code review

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

;; These are core functions with no external dependencies that are fairly easy to test.
;;
;; The data model (comments, threads, files, the review `lgtm--state') and its
;; operations are extracted from the verified Lean model into
;; `lgtm-core-lean'.  This file is the boundary between that model and the UI.
;;
;; Rule: the UI never `puthash'es or `remhash'es a model hash table, and never
;; builds or alters a `lgtm--state' except through model operations.

;;; Code:

;;; Requirements
(require 'cl-lib)
(require 'ediff)
(require 'files)
(require 'seq)
(require 'subr-x)

(require 'lgtm-core-lean)

;;; Variables


;;; Customizable

(defgroup lgtm nil
  "Code review interface for Emacs."
  :group 'tools
  :prefix "lgtm-")

(defcustom lgtm-comment-mode-hook nil
  "A list of hooks invoked when the comment mode is entered.

These hooks are invoked after the major mode is applied."
  :type 'hook
  :tag "lgtm-comment-mode-hook"
  :group 'lgtm)

(defcustom lgtm-comment-major-mode #'text-mode
  "Defines the major mode to use for composing comments.

This configuration is separate from the comment hook because the comment
major mode is also used to syntax highlight comments rendered in the UI.
Rendering those comments does not run the hook."
  :type 'symbol
  :group 'lgtm)

(defcustom lgtm-database-file (locate-user-emacs-file "lgtm.sqlite")
  "The SQLite database for modified file review statuses.

Set this to nil to disable storing file review statuses."
  :type 'string
  :group 'lgtm)

(defcustom lgtm-timestamp-format "%F %T"
  "The format string to use to format timestamps in the UI."
  :type 'string
  :group 'lgtm)

(defcustom lgtm-comment-buffer-action
  '(display-buffer-in-side-window
    (side . bottom)
    (slot . -1))
  "The action used to display a comment."
  :group 'lgtm
  :type 'sexp)

(defcustom lgtm-comment-editor-banner 'simple
  "Defines the type of banner to show at the top of the comment editor.

The value can be \='simple for a simple banner.  Any other value will cause the
banner to not be rendered."
  :type 'symbol
  :group 'lgtm)

(defcustom lgtm-comment-thread-frame-height 50
  "The height of the comment thread popup.

This is defined as a number of lines.  The default is 50."
  :type 'number
  :group 'lgtm)

;;; Faces

(defface lgtm-default-comment-face
  '((t :extend t :background "powder blue"))
  "Face used to highlight comments that are not selected."
  :group 'lgtm)

(defface lgtm-selected-comment-face
  '((t :extend t :background "light goldenrod"))
  "Face used to highlight comments that are selected."
  :group 'lgtm)

;;; Model boundary helpers

(defun lgtm--except-value (result)
  "Return the value of the model `except' RESULT.
Signal a `user-error' with the message if RESULT is an error."
  (pcase result
    (`[lgtm-except-ok ,v] v)
    (`[lgtm-except-error ,msg] (user-error "%s" (if (stringp msg) msg (format "%S" msg))))
    (_ (error "Not a model `except' value: %S" result))))

(defmacro lgtm--update-state (op &rest args)
  "Replace `lgtm--current-state' with (OP `lgtm--current-state' ARGS...).
OP must be a model operation returning a new state."
  `(setq lgtm--current-state (,op lgtm--current-state ,@args)))

(defun lgtm--file-state (state file-ref)
  "Return the `lgtm--modified-file-state' of FILE-REF in STATE, or nil."
  (lgtm--hash-map-get (lgtm--modified-file-manager-state (lgtm--state-file-manager state)) file-ref))

(defun lgtm--comment-file-location (comment)
  "Return the `lgtm-comment-file-location' of COMMENT, or nil if top-level."
  (pcase (lgtm-comment-location comment)
    (`[lgtm-comment-location-file-location ,floc] floc)
    (_ nil)))

;;; Comment queries

(defun lgtm--comment-threads-comment-count (comment-threads)
  "Return the number of comments in COMMENT-THREADS."
  (hash-table-count (lgtm--comment-threads-comment-tree-nodes comment-threads)))

(defun lgtm--top-level-threads (comment-manager)
  "Get the top-level comment threads from the COMMENT-MANAGER."
  (lgtm--comment-threads-to-threads-ordered (lgtm--comment-manager-top-level-threads comment-manager)
                                            comment-manager))

(defun lgtm--top-level-unpublished-comments (comment-manager)
  "Calculate the list of unpublished comments in COMMENT-MANAGER."
  (let ((threads (lgtm--comment-manager-top-level-threads comment-manager)))
    (seq-filter (lambda (comment) (not (lgtm-comment-is-published comment)))
                (seq-mapcat (lambda (thread)
                              (lgtm--comment-thread-linearize threads comment-manager thread))
                            (lgtm--top-level-threads comment-manager)))))

(defun lgtm--path-of-file-at-version (version modified-file)
  "Get the path of the VERSION of the MODIFIED-FILE (a `lgtm--modified-file-ref')."
  (pcase version
    ('lgtm-file-version-current (lgtm--modified-file-ref-current-file-name modified-file))
    ('lgtm-file-version-base (lgtm--modified-file-ref-base-file-name modified-file))
    (_ (error "Invalid version for file `%s'" modified-file))))

;;; * Repositories

(defun lgtm--repository-ref-matches (repository repository-ref)
  "Return non-nil if REPOSITORY-REF refers to REPOSITORY."
  (and (equal (lgtm-repository-name repository) (lgtm--repository-ref-name repository-ref))
       (equal (lgtm-repository-path repository) (lgtm--repository-ref-path repository-ref))
       (equal (lgtm-repository-base-revision repository) (lgtm--repository-ref-base-revision repository-ref))))

;;; * Comments

(defun lgtm-comment-location-at-point (modified-file buffer-version)
  "Create a comment location based on the current point/region.

The caller must provide the BUFFER-VERSION (a `lgtm-file-version-*'
symbol) and the MODIFIED-FILE to which the comment is attached."
  (let* ((start-position (min (mark) (point)))
         (end-position (max (mark) (point))))
    (cl-assert (memq buffer-version lgtm-file-version-constructors) t "BUFFER-VERSION must be a file version")
    (vector 'lgtm-comment-location-file-location
            (make-lgtm-comment-file-location
             :version buffer-version
             :file-ref modified-file
             :start-line (save-excursion (goto-char start-position) (line-number-at-pos))
             :start-column (save-excursion (goto-char start-position) (current-column))
             :end-line (save-excursion (goto-char end-position) (line-number-at-pos))
             :end-column (save-excursion (goto-char end-position) (current-column))))))

(defun lgtm--modified-file-comment-count (state modified-file)
  "Count the number of comments attached to the given MODIFIED-FILE in STATE."
  (let ((modified-file-state (lgtm--file-state state modified-file)))
    (+ (lgtm--comment-threads-comment-count (lgtm--modified-file-state-base-threads modified-file-state))
       (lgtm--comment-threads-comment-count (lgtm--modified-file-state-current-threads modified-file-state)))))

(defun lgtm--comment-start-point (buffer comment)
  "Return the start point of COMMENT in the BUFFER."
  (with-current-buffer buffer
    (let ((loc (lgtm--comment-file-location comment)))
      (save-excursion
        (goto-char (point-min))
        (forward-line (lgtm-comment-file-location-start-line loc))
        (if (lgtm-comment-file-location-start-column loc)
            (move-to-column (lgtm-comment-file-location-start-column loc))
          (back-to-indentation))
        (point)))))

(defun lgtm--comment-end-point (buffer comment)
  "Return the start point of COMMENT in the BUFFER."
  (with-current-buffer buffer
    (let ((loc (lgtm--comment-file-location comment)))
      (save-excursion
        (goto-char (point-min))
        (forward-line (lgtm-comment-file-location-end-line loc))
        (if (lgtm-comment-file-location-end-column loc)
            (move-to-column (lgtm-comment-file-location-end-column loc))
          (forward-to-indentation))
        (point)))))

;;; * Modified Files

(cl-defstruct lgtm--file-review-state-backend
  "An adapter to track the review state of modified files.

This adapter is called when the user marks a file in a changeset as
reviewed or unreviewed.  This functionality is encapsulated in an
adapter because some users will not want read-state persistence and some
backends may support tracking this state on the server.

The API only takes the `lgtm-modified-file' as an input.  If a backend
that supports server-side storage needs more information (e.g., a
changeset ID) it should be captured in closure state when the adapter is
created."
  (mark-reviewed (lambda (_modified-file) nil) :read-only t :documentation "Mark the given modified-file as reviewed.")
  (mark-unreviewed (lambda (_modified-file) nil) :read-only t :documentation "Mark the given modified-file as unreviewed.")
  (file-reviewed-p (lambda (_modified-file) nil) :read-only t :documentation "Test if the given file has been reviewed or not."))

(defun lgtm--make-no-op-review-state-backend ()
  "A no-op adapter for the review state backend.

This backend discards all state changes."
  (make-lgtm--file-review-state-backend))

(defconst lgtm--sqlite-review-state-create-table-query
  "CREATE TABLE IF NOT EXISTS review_state (base_revision TEXT, current_revision TEXT, timestamp INTEGER, PRIMARY KEY (base_revision, current_revision))")

(defun lgtm--sqlite-review-state-backend-file-hash (modified-file field-accessor)
  "For the given MODIFIED-FILE and FIELD-ACCESSOR, return the hash.

If the change is an addition or a deletion of MODIFIED-FILE, return
either \='added or \='deleted for the missing hash.

We need to have a non-nil value for both revisions in the SQLite table,
as those fields are part of the composite primary key."
  (let ((the-hash (funcall field-accessor modified-file)))
    (if the-hash
        (lgtm--git-revision-hash the-hash)
      (pcase (lgtm--modified-file-ref-modification-type modified-file)
        ('lgtm-modification-type-added "added")
        ('lgtm-modification-type-deleted "deleted")
        (_ (error "Invariant violation: the file hash should only be missing for an added or deleted file: %s" modified-file))))))

(defun lgtm--make-sqlite-review-state-backend (db-file)
  "A local sqlite adapter for the review state backend.

The database will be named DB-FILE.  This assumes that the caller has
already validated that sqlite is available.

A file is marked as reviewed if it has an entry in the `review_state'
table.  Each entry is keyed by the git hash of the base revision and the
current revision of the file.  This accommodates additions and deletions
and also ensures that files reviewed in an earlier revision of a
changeset are preserved as long as their hash does not change."
  (require 'sqlite)
  (cl-assert db-file t "The database file must be specified")
  (let ((db (sqlite-open db-file)))
    (sqlite-execute db lgtm--sqlite-review-state-create-table-query)
    (let ((mark-reviewed (lambda (modified-file)
                           (let ((base (lgtm--sqlite-review-state-backend-file-hash modified-file #'lgtm--modified-file-ref-base-file-hash))
                                 (current (lgtm--sqlite-review-state-backend-file-hash modified-file #'lgtm--modified-file-ref-current-file-hash)))
                             (sqlite-execute db "INSERT INTO review_state VALUES (?, ?, unixepoch(CURRENT_TIMESTAMP))" `(,base ,current)))))
          (mark-unreviewed (lambda (modified-file)
                             (let ((base (lgtm--sqlite-review-state-backend-file-hash modified-file #'lgtm--modified-file-ref-base-file-hash))
                                   (current (lgtm--sqlite-review-state-backend-file-hash modified-file #'lgtm--modified-file-ref-current-file-hash)))
                               (sqlite-execute db "DELETE FROM review_state WHERE base_revision = ? AND current_revision = ?" `(,base ,current)))))
          (file-reviewed-p (lambda (modified-file)
                             (let* ((base (lgtm--sqlite-review-state-backend-file-hash modified-file #'lgtm--modified-file-ref-base-file-hash))
                                    (current (lgtm--sqlite-review-state-backend-file-hash modified-file #'lgtm--modified-file-ref-current-file-hash))
                                    (results (sqlite-select db "SELECT timestamp FROM review_state WHERE base_revision = ? AND current_revision = ?" `(,base ,current))))
                               (> (length results) 0)))))
      (make-lgtm--file-review-state-backend
       :mark-reviewed mark-reviewed
       :mark-unreviewed mark-unreviewed
       :file-reviewed-p file-reviewed-p))))

;;; * Top-level application state

(defun lgtm--make-default-config ()
  "Create a default configuration.

This assumes that the working directory is the root of the git repository
associated with the change.  Note that this default is not able to submit
reviews or fetch remote conversations.  This configuration is only useful
for experimentation.  See the forge-specific backends for other options.

Note that this can be useful for experimentation but is not useful for
day-to-day work, as it does not have a connection to a changeset host."
  (let* ((commits (lgtm--compute-change-commits default-directory "HEAD~1"))
         (repo (make-lgtm-repository :base-revision (lgtm--git-revision--create "HEAD~1") :path default-directory :name default-directory :commits commits)))
    (make-lgtm-configuration
     :user (user-login-name)
     :changeset-id "default"
     :repositories (list repo)
     :changeset-description (shell-command-to-string "git log -1"))))


(defun lgtm--parse-modified-type (type-string)
  "Parse TYPE-STRING into a `lgtm-modification-type-*' symbol.

This only inspects the first character of the modification type.  There
are sometimes modifier suffixes that we don't need to account for, but
that we don't want to error on."
  (pcase (substring type-string 0 1)
    ("M" 'lgtm-modification-type-modified)
    ("A" 'lgtm-modification-type-added)
    ("D" 'lgtm-modification-type-deleted)
    ("T" 'lgtm-modification-type-type-change)
    ("R" 'lgtm-modification-type-renamed)
    ("C" 'lgtm-modification-type-copied)
    (_ (error "Unsupported file modification type `%s`" type-string))))

(defun lgtm--hash-of-file-at-revision (filename revision)
  "Compute the hash of the given FILENAME at the given REVISION.

Returns a `lgtm--git-revision', or nil if the file does not exist there.

This currently uses git `ls-tree', which returns an output in the form:
<mode> <type> <hash> <filename>."
  (let* ((cmd (format "git ls-tree %s '%s'" revision filename))
         (git-output (shell-command-to-string cmd))
         (fields (string-split git-output))
         (hash (elt fields 2)))
    (when hash
      (lgtm--git-revision--create hash))))

(defconst lgtm--parse-git-short-commit-rx "^\\([[:xdigit:]]+\\) \\(.*\\)")

(defun lgtm--parse-git-short-commit (line)
  "Parse a LINE from git short log output.

This produces a pair (commit . commit-message)."
  (if (string-match lgtm--parse-git-short-commit-rx line)
      (let ((commit-hash (match-string 1 line))
            (message (match-string 2 line)))
        (cons commit-hash message))
    (error "Could not parse short git log entry %s" line)))

(defun lgtm--parse-git-file-status (repository git-modified-entry)
  "Parse a git diff status entry.
Parses GIT-MODIFIED-ENTRY into a `lgtm--modified-file-ref' referencing
the containing REPOSITORY.

This assumes that the working directory is set to the repository
containing the file."
  (let* ((elements (split-string git-modified-entry))
         (base-revision (lgtm--git-revision-hash (lgtm-repository-base-revision repository)))
         (repository-ref (make-lgtm--repository-ref :name (lgtm-repository-name repository)
                                                    :path (lgtm-repository-path repository)
                                                    :base-revision (lgtm-repository-base-revision repository))))
    (pcase elements
      (`(,type ,filename) (make-lgtm--modified-file-ref
                           :repository-ref repository-ref
                           :modification-type (lgtm--parse-modified-type type)
                           :current-file-name filename
                           :current-file-hash (lgtm--hash-of-file-at-revision filename "HEAD")
                           :base-file-name filename
                           :base-file-hash (lgtm--hash-of-file-at-revision filename base-revision)))
      (`(,type ,base-filename ,filename) (make-lgtm--modified-file-ref
                                          :repository-ref repository-ref
                                          :modification-type (lgtm--parse-modified-type type)
                                          :current-file-name filename
                                          :current-file-hash (lgtm--hash-of-file-at-revision filename "HEAD")
                                          :base-file-name base-filename
                                          :base-file-hash (lgtm--hash-of-file-at-revision base-filename base-revision)))
      (_ (error "Unhandled git modification entry `%s`" git-modified-entry)))))

(defun lgtm--compute-repository-modified-files (repository)
  "Return a list of all of the modified files in the given Git REPOSITORY."
  (let* ((default-directory (lgtm-repository-path repository))
         (git-diff-command (format "git diff --name-status %s..HEAD" (lgtm--git-revision-hash (lgtm-repository-base-revision repository))))
         (git-output (shell-command-to-string git-diff-command))
         (entry-list (split-string (string-trim git-output) "\n")))
    (seq-map (lambda (it) (lgtm--parse-git-file-status repository it)) entry-list)))

(defun lgtm--compute-change-commits (repository-dir base-revision)
  "Return a list of commits in the changeset.

The commits are computed for the repository at REPOSITORY-DIR between
the current revision on disk and the BASE-REVISION (a hash string).
Each commit is a vector [`lgtm--git-revision' message], as stored in
`lgtm-repository-commits'."
  (let* ((default-directory repository-dir)
         (cmd (format "git log --oneline --no-decorate --no-abbrev-commit %s..HEAD" base-revision))
         (git-output (shell-command-to-string cmd))
         (entry-list (split-string (string-trim git-output) "\n")))
    (seq-map (lambda (entry)
               (let ((commit (lgtm--parse-git-short-commit entry)))
                 (vector (lgtm--git-revision--create (car commit)) (cdr commit))))
             entry-list)))

(defun lgtm--compute-modified-files (repositories)
  "Return a list of all modified files in the list of REPOSITORIES."
  (seq-mapcat #'lgtm--compute-repository-modified-files repositories))

(defun lgtm--format-comment-count (count)
  "Format comment count COUNT suitably for display in the UI.

We include the space here under the assumption that the caller accounts for it."
  (if (eql count 0) "" (format " (%d)" count)))

(defun lgtm--format-file-modification-type (ty)
  "Format the file modification type symbol.

Format TY as a string suitable for display in the UI."
  (pcase ty
    ('lgtm-modification-type-modified "M")
    ('lgtm-modification-type-added "A")
    ('lgtm-modification-type-deleted "D")
    ('lgtm-modification-type-type-change "T")
    ('lgtm-modification-type-renamed "R")
    ('lgtm-modification-type-copied "C")
    (_ (error "Invalid file modification type `%s'" ty))))

(defun lgtm--format-file-review-status (file-review-status)
  "Format the modification status FILE-REVIEW-STATUS for the UI."
  (if file-review-status "✓" " "))

(defun lgtm--format-modified-file-diff (modified-file)
  "Format the diff for a single MODIFIED-FILE.

This diff is meant to be used in the main UI as a preview of the change."
  (let* ((default-directory (lgtm--repository-ref-path (lgtm--modified-file-ref-repository-ref modified-file)))
         (current-filename (lgtm--modified-file-ref-current-file-name modified-file))
         (real-base-filename (lgtm--modified-file-ref-base-file-name modified-file))
         (base-revision (lgtm--git-revision-hash (lgtm--repository-ref-base-revision (lgtm--modified-file-ref-repository-ref modified-file)))))

    (pcase (lgtm--modified-file-ref-modification-type modified-file)
      ('lgtm-modification-type-deleted (let ((git-diff-command (format "git diff %s -- %s" base-revision real-base-filename)))
                                         (string-trim (shell-command-to-string git-diff-command))))
      ('lgtm-modification-type-added (let ((git-diff-command (format "git diff %s -- %s" base-revision real-base-filename)))
                                       (string-trim (shell-command-to-string git-diff-command))))
      (_ (let ((git-diff-command (format "git diff %s:'%s'..HEAD:'%s'" base-revision real-base-filename current-filename)))
           (string-trim (shell-command-to-string git-diff-command)))))))

(defun lgtm--format-modified-file (state modified-file)
  "Create the top-level description for MODIFIED-FILE.

The STATE is required here to access saved review comments."
  (let* ((review-state-backend (lgtm-configuration-review-state-backend (lgtm--state-configuration state)))
         (current-filename (lgtm--modified-file-ref-current-file-name modified-file))
         (base-filename (lgtm--modified-file-ref-base-file-name modified-file))
         (comment-count (lgtm--modified-file-comment-count state modified-file))
         (comment-count-string (lgtm--format-comment-count comment-count))
         (modification-type (lgtm--modified-file-ref-modification-type modified-file))
         (modification-type-string (lgtm--format-file-modification-type modification-type))
         (modification-status-string (lgtm--format-file-review-status (funcall (lgtm--file-review-state-backend-file-reviewed-p review-state-backend) modified-file))))
    (pcase modification-type
      ((or 'lgtm-modification-type-renamed 'lgtm-modification-type-copied) (format "  %s [%s] %s -> %s%s" modification-status-string modification-type-string base-filename current-filename comment-count-string))
      (_ (format "  %s [%s] %s%s" modification-status-string modification-type-string current-filename comment-count-string)))))

(cl-defstruct lgtm--git-repository-commit-history
  (inferred-base-commit nil :read-only t :documentation "The base commit in the history against
which the other commits are applied.")
  (change-commits nil :read-only t :documentation "The commits applied by the changeset to
this repository."))

(defun lgtm--get-commits-from-HEAD (repository-path max-count)
  "Return the sequence of commits from REPOSITORY-PATH.

The sequence is computed from HEAD of the current branch.  Each commit
is a pair of (commit-hash, commit-message).  Limits the query to MAX-COUNT
entries for efficiency."
  (let* ((default-directory repository-path)
         ;; We use --no-abbrev-commit to get full-length commit hashes
         (history-command (format "git log --max-count=%d --oneline --no-decorate --no-abbrev-commit" max-count))
         (git-output (shell-command-to-string history-command))
         (entry-list (split-string (string-trim git-output) "\n")))
    (seq-map #'lgtm--parse-git-short-commit entry-list)))

(defun lgtm--repository-history-index (history-index-alist)
  "Convert HISTORY-INDEX-ALIST to the model's history index.
The alist maps repository paths to lists of (hash . message) pairs; the
result is a list of [path [[hash message] ...]]."
  (seq-map (lambda (entry)
             (vector (car entry)
                     (seq-into (seq-map (lambda (c) (vector (car c) (cdr c))) (cdr entry)) 'vector)))
           history-index-alist))

(defun lgtm--assign-commits-to-repositories (repository-paths commits)
  "Assign a list of COMMITS to a list of REPOSITORY-PATHS.

This returns a list of `lgtm-repository' objects.  Signals a `user-error'
if a commit is in no repository or a repository has no commits.

This function is a wrapper around the model function
\(`lgtm--assign-commits-to-repository-histories') that handles
interacting with git repositories."
  (seq-doseq (repository-path repository-paths)
    (cl-assert (file-name-absolute-p repository-path) t "All repository paths must be absolute"))

  (let* ((max-count (+ (length commits) (length repository-paths)))
         (history-index-alist (seq-map (lambda (repository-path) (cons repository-path (lgtm--get-commits-from-HEAD repository-path max-count))) repository-paths))
         (result (lgtm--assign-commits-to-repository-histories (lgtm--repository-history-index history-index-alist) commits)))
    (pcase result
      (`[lgtm-except-error ,errors]
       (user-error "Could not assign commits to repositories; commits without a repository: %s; repositories without commits: %s"
                   (lgtm--repository-errors-commits-without-repository errors)
                   (lgtm--repository-errors-repositories-without-commits errors)))
      (_ (lgtm--except-value result)))))

(provide 'lgtm-core)

;;; lgtm-core.el ends here
