;; test-review-buffers.el -*- lexical-binding: t; -*-
;;
;; Tests for the per-buffer review state: reviews live in their top-level
;; buffers, several reviews can run at once, and killing a top-level buffer
;; cleans up everything that belongs to its review.
;;
;; Each test drives `lgtm-start' against a small temporary git repository
;; whose last commit modifies a.txt and adds b.txt.

(require 'ert)
(require 'cl-lib)
(require 'lgtm)

;;; Code:

(defun test-review-buffers--git (dir &rest args)
  "Run git with ARGS in DIR, signaling an error if it fails."
  (let ((default-directory dir))
    (unless (zerop (apply #'call-process "git" nil nil nil
                          "-c" "user.name=lgtm-test" "-c" "user.email=lgtm-test@example.com"
                          "-c" "commit.gpgsign=false" "-c" "init.defaultBranch=main"
                          args))
      (error "Command failed: git %S" args))))

(defun test-review-buffers--make-repo ()
  "Create a temporary git repository with two commits and return its path."
  (let ((dir (file-name-as-directory (make-temp-file "lgtm-test-repo" t))))
    (test-review-buffers--git dir "init" "-q")
    (with-temp-file (expand-file-name "a.txt" dir) (insert "one\ntwo\nthree\n"))
    (test-review-buffers--git dir "add" "a.txt")
    (test-review-buffers--git dir "commit" "-q" "-m" "one")
    (with-temp-file (expand-file-name "a.txt" dir) (insert "one\nTWO\nthree\nfour\n"))
    (with-temp-file (expand-file-name "b.txt" dir) (insert "new file\n"))
    (test-review-buffers--git dir "add" "a.txt" "b.txt")
    (test-review-buffers--git dir "commit" "-q" "-m" "two")
    dir))

(defun test-review-buffers--conf (repo url &optional shutdown-hook review-state-backend
                                       get-remote-conversations)
  "Return a review configuration of the last commit of REPO.

The changeset is identified by URL.  SHUTDOWN-HOOK is the backend
shutdown hook.  REVIEW-STATE-BACKEND defaults to a no-op backend.
GET-REMOTE-CONVERSATIONS is the function fetching remote comments.
Created comments are accepted and given a fixed id."
  (make-lgtm-configuration
   :user "me"
   :changeset-id url
   :repositories (list (make-lgtm-repository
                        :base-revision (lgtm--git-revision--create "HEAD~1")
                        :path repo
                        :name "repo"
                        :commits (lgtm--compute-change-commits repo "HEAD~1")))
   :changeset-description "Description"
   :changeset-title "Title"
   :state (lgtm-changeset-status--create "open")
   :author "me"
   :created-at 0
   :changeset-url url
   :review-state-backend (or review-state-backend (make-lgtm--file-review-state-backend))
   :create-review-comment-function (lambda (&rest _) (lgtm-server-id--create 42))
   :get-remote-conversations-function get-remote-conversations
   :shutdown-hook shutdown-hook))

(defun test-review-buffers--lgtm-buffers ()
  "Return the live buffers that belong to an lgtm review."
  (seq-filter (lambda (buffer)
                (or (buffer-local-value 'lgtm--review buffer)
                    (buffer-local-value 'lgtm--review-buffer buffer)))
              (buffer-list)))

(defmacro test-review-buffers--with-repos (repos &rest body)
  "Bind each symbol in REPOS to a new temporary repository and run BODY.

Afterwards, kill every lgtm buffer, delete the repositories and restore
the window configuration."
  (declare (indent 1))
  `(let ((window-config (current-window-configuration))
         ,@(mapcar (lambda (repo) `(,repo (test-review-buffers--make-repo))) repos))
     (unwind-protect
         (progn ,@body)
       (mapc #'kill-buffer (lgtm--review-buffers))
       (mapc #'kill-buffer (test-review-buffers--lgtm-buffers))
       ,@(mapcar (lambda (repo) `(delete-directory ,repo t)) repos)
       (set-window-configuration window-config))))

(defun test-review-buffers--review (review-buffer)
  "Return the review owned by REVIEW-BUFFER."
  (buffer-local-value 'lgtm--review review-buffer))

(defun test-review-buffers--open-file (review-buffer file-name)
  "Open the file review of FILE-NAME from the overview in REVIEW-BUFFER."
  (with-current-buffer review-buffer
    (goto-char (point-min))
    (search-forward file-name)
    (lgtm-review-selected-modified-file)))

(defun test-review-buffers--close-file (review-buffer)
  "Run `lgtm-close-review-file' from the control buffer of REVIEW-BUFFER.

The control buffer is displayed first if needed: only one ediff session
fits in the single frame of batch Emacs, so another review's session may
have replaced it."
  (let ((control (lgtm--ui-state-control-buffer
                  (lgtm--review-ui (test-review-buffers--review review-buffer)))))
    (unless (get-buffer-window control t)
      (pop-to-buffer control))
    (with-current-buffer control
      (lgtm-close-review-file))))

(defun test-review-buffers--active-file (review-buffer)
  "Return the active reviewed file of the review in REVIEW-BUFFER."
  (lgtm--state-active-reviewed-file
   (lgtm--review-state (test-review-buffers--review review-buffer))))

(defun test-review-buffers--comment-count (review-buffer)
  "Return the number of comments in the review of REVIEW-BUFFER."
  (hash-table-count
   (lgtm--comment-manager-comments
    (lgtm--state-comment-manager
     (lgtm--review-state (test-review-buffers--review review-buffer))))))

(defun test-review-buffers--add-file-comment (review-buffer text)
  "Comment TEXT on the second line of the active file of REVIEW-BUFFER.

Return the comment editor buffer that was used."
  (let* ((ui-state (lgtm--review-ui (test-review-buffers--review review-buffer)))
         (current (lgtm--ui-state-current-revision-buffer ui-state)))
    (with-current-buffer current
      (goto-char (point-min))
      (forward-line 1)
      (set-mark (point))
      (lgtm-conversation-dwim))
    (let ((comment-buffer (lgtm--ui-state-comment-buffer ui-state)))
      (with-current-buffer comment-buffer
        (insert text)
        (lgtm-complete-comment))
      comment-buffer)))

(ert-deftest test-review-buffers-survive-redraw ()
  "The review and its kill hook survive `lgtm-mode' being re-run."
  (test-review-buffers--with-repos (repo)
    (let* ((root (lgtm-start (test-review-buffers--conf repo "url-a")))
           (review (test-review-buffers--review root)))
      (should (lgtm--review-p review))
      (with-current-buffer root
        (should (memq #'lgtm--kill-review-buffer kill-buffer-hook))
        (lgtm-redraw)
        (should (eq lgtm--review review))
        (should (memq #'lgtm--kill-review-buffer kill-buffer-hook))
        (lgtm-mode)
        (should (eq lgtm--review review))
        (should (memq #'lgtm--kill-review-buffer kill-buffer-hook))))))

(ert-deftest test-review-buffers-unique-names ()
  "Reviews with the same title get distinct top-level and posframe buffers."
  (test-review-buffers--with-repos (repo)
    (let* ((root-a (lgtm-start (test-review-buffers--conf repo "url-a")))
           (root-b (lgtm-start (test-review-buffers--conf repo "url-b")))
           (posframe-a (lgtm--ui-state-posframe-buffer (lgtm--review-ui (test-review-buffers--review root-a))))
           (posframe-b (lgtm--ui-state-posframe-buffer (lgtm--review-ui (test-review-buffers--review root-b)))))
      (should-not (eq root-a root-b))
      (should (string-prefix-p "*lgtm: Title*" (buffer-name root-a)))
      (should (string-prefix-p "*lgtm: Title*" (buffer-name root-b)))
      (should-not (equal posframe-a posframe-b))
      (should (memq (get-buffer posframe-a) (lgtm--review-owned-buffers (test-review-buffers--review root-a))))
      (should (memq (get-buffer posframe-b) (lgtm--review-owned-buffers (test-review-buffers--review root-b))))
      (should (equal (sort (list root-a root-b) (lambda (a b) (string< (buffer-name a) (buffer-name b))))
                     (sort (lgtm--review-buffers) (lambda (a b) (string< (buffer-name a) (buffer-name b)))))))))

(ert-deftest test-review-buffers-review-title-fallback ()
  "Buffer titles fall back to the URL, then to \"review\"."
  (should (equal (lgtm--review-title nil) "review"))
  (let ((state (lambda (title url)
                 (lgtm--state--create (make-lgtm-configuration :changeset-title title :changeset-url url)
                                      nil nil nil nil))))
    (should (equal (lgtm--review-title (funcall state "T" "u")) "T"))
    (should (equal (lgtm--review-title (funcall state "" "u")) "u"))
    (should (equal (lgtm--review-title (funcall state nil nil)) "review"))))

(ert-deftest test-review-buffers-independent-state ()
  "Two reviews started side by side keep independent state and buffers."
  (test-review-buffers--with-repos (repo-a repo-b)
    (let* ((root-a (lgtm-start (test-review-buffers--conf repo-a "url-a")))
           (root-b (lgtm-start (test-review-buffers--conf repo-b "url-b")))
           (ui-a (lgtm--review-ui (test-review-buffers--review root-a)))
           (ui-b (lgtm--review-ui (test-review-buffers--review root-b))))
      ;; Opening a file in one review does not change the other.
      (test-review-buffers--open-file root-a "a.txt")
      (should (test-review-buffers--active-file root-a))
      (should-not (test-review-buffers--active-file root-b))
      (should-not (lgtm--ui-state-control-buffer ui-b))
      (test-review-buffers--close-file root-a)

      ;; The same file in both reviews gets distinct base revision buffers.
      (test-review-buffers--open-file root-b "a.txt")
      (let ((base-b (lgtm--ui-state-base-revision-buffer ui-b)))
        (test-review-buffers--close-file root-b)
        (should-not (buffer-live-p base-b)))
      (test-review-buffers--open-file root-a "a.txt")
      (test-review-buffers--open-file root-b "a.txt")
      (let ((base-a (lgtm--ui-state-base-revision-buffer ui-a))
            (base-b (lgtm--ui-state-base-revision-buffer ui-b)))
        (should (buffer-live-p base-a))
        (should (buffer-live-p base-b))
        (should-not (eq base-a base-b))
        (should (eq root-a (buffer-local-value 'lgtm--review-buffer base-a)))
        (should (eq root-b (buffer-local-value 'lgtm--review-buffer base-b)))
        (should-not (eq (lgtm--ui-state-control-buffer ui-a) (lgtm--ui-state-control-buffer ui-b))))

      ;; Completing a comment in A only changes and redraws A.
      (let ((redrawn '()))
        (cl-letf* ((render (symbol-function #'lgtm--render-review-overview-ui))
                   ((symbol-function #'lgtm--render-review-overview-ui)
                    (lambda (review-buffer)
                      (push review-buffer redrawn)
                      (funcall render review-buffer))))
          (with-selected-window (display-buffer root-a)
            (display-buffer root-b)
            (test-review-buffers--add-file-comment root-a "comment in A")))
        (should (equal redrawn (list root-a))))
      (should (= 1 (test-review-buffers--comment-count root-a)))
      (should (= 0 (test-review-buffers--comment-count root-b)))

      ;; Selecting a thread in A does not select one in B.  Reopen the file so
      ;; that its ediff session is shown again (the redraws above replaced it).
      (test-review-buffers--close-file root-a)
      (test-review-buffers--open-file root-a "a.txt")
      (with-current-buffer (lgtm--ui-state-current-revision-buffer ui-a)
        (lgtm-next-thread))
      (let ((selected (lambda (root)
                        (let ((state (lgtm--review-state (test-review-buffers--review root))))
                          (lgtm--modified-file-state-selected-comment
                           (lgtm--file-state state (lgtm--state-active-reviewed-file state)))))))
        (should (funcall selected root-a))
        (should-not (funcall selected root-b))))))

(ert-deftest test-review-buffers-same-url-reuses-review ()
  "Starting a review of a running changeset switches to the running review."
  (test-review-buffers--with-repos (repo)
    (let* ((shutdowns '())
           (root (lgtm-start (test-review-buffers--conf repo "url-a" (lambda () (push 'first shutdowns)))))
           (review (test-review-buffers--review root))
           (again (lgtm-start (test-review-buffers--conf repo "url-a" (lambda () (push 'second shutdowns))))))
      (should (eq root again))
      (should (eq review (test-review-buffers--review again)))
      (should (equal (lgtm--review-buffers) (list root)))
      ;; Only the unused configuration's shutdown hook ran.
      (should (equal shutdowns '(second)))
      (should (eq (window-buffer (selected-window)) root))
      ;; A different changeset gets its own review.
      (should-not (eq root (lgtm-start (test-review-buffers--conf repo "url-b"))))
      (should (= 2 (length (lgtm--review-buffers)))))))

(defun test-review-buffers--check-kill (open-file kill)
  "Check that killing a review cleans up every buffer it owns.

If OPEN-FILE is non-nil, a file review and a comment editor are active
when the review is killed.  KILL is called with the top-level buffer."
  (test-review-buffers--with-repos (repo)
    (let* ((shutdowns 0)
           (root (lgtm-start (test-review-buffers--conf repo "url-a" (lambda () (cl-incf shutdowns)))))
           (other (lgtm-start (test-review-buffers--conf repo "url-b")))
           (review (test-review-buffers--review root))
           (ui-state (lgtm--review-ui review)))
      (when open-file
        (test-review-buffers--open-file root "a.txt")
        (should (buffer-live-p (lgtm--ui-state-control-buffer ui-state)))
        (with-current-buffer (lgtm--ui-state-current-revision-buffer ui-state)
          (goto-char (point-min))
          (set-mark (point))
          (lgtm-conversation-dwim))
        (should (buffer-live-p (lgtm--ui-state-comment-buffer ui-state))))
      (let ((owned (lgtm--review-owned-buffers review)))
        (should owned)
        (funcall kill root)
        (should-not (buffer-live-p root))
        (should (= shutdowns 1))
        (should-not (seq-some #'buffer-live-p owned)))
      (should-not (seq-some (lambda (buffer)
                              (not (eq other (lgtm--review-root buffer))))
                            (test-review-buffers--lgtm-buffers)))
      ;; The other review is untouched.
      (should (buffer-live-p other))
      (should (eq (lgtm--review-root other) other)))))

(ert-deftest test-review-buffers-kill-buffer-cleans-up ()
  "Killing the top-level buffer kills owned buffers and runs the hook once."
  (test-review-buffers--check-kill nil #'kill-buffer))

(ert-deftest test-review-buffers-kill-buffer-during-file-review ()
  "Killing the top-level buffer during a file review cleans up ediff too."
  (test-review-buffers--check-kill t #'kill-buffer))

(ert-deftest test-review-buffers-shutdown-cleans-up ()
  "`lgtm-shutdown' (q) cleans up the same way as killing the buffer."
  (test-review-buffers--check-kill nil (lambda (root) (with-current-buffer root (lgtm-shutdown))))
  (test-review-buffers--check-kill t (lambda (root)
                                       (with-current-buffer (lgtm--ui-state-control-buffer
                                                             (lgtm--review-ui (test-review-buffers--review root)))
                                         (lgtm-shutdown)))))

(ert-deftest test-review-buffers-command-after-root-killed ()
  "A command in a child buffer whose top-level buffer is dead is a `user-error'."
  (test-review-buffers--with-repos (repo)
    (let ((root (lgtm-start (test-review-buffers--conf repo "url-a")))
          (child (generate-new-buffer " *test-lgtm-child*")))
      (unwind-protect
          (progn
            ;; Point at the review without adopting, so the buffer outlives it.
            (with-current-buffer child
              (setq lgtm--review-buffer root))
            (with-current-buffer child
              (should (eq (lgtm--review-root) root)))
            (kill-buffer root)
            (with-current-buffer child
              (should-error (lgtm-redraw) :type 'user-error)
              (should-error (lgtm-next-thread) :type 'user-error)
              (should-error (lgtm-shutdown) :type 'user-error)))
        (kill-buffer child)))))

(ert-deftest test-review-buffers-back-pointer-survives-mode-change ()
  "The back-pointer of an adopted buffer survives major mode changes."
  (test-review-buffers--with-repos (repo)
    (let* ((root (lgtm-start (test-review-buffers--conf repo "url-a")))
           (ui-state (lgtm--review-ui (test-review-buffers--review root))))
      (with-current-buffer root
        (lgtm-add-top-level-comment))
      (let ((comment-buffer (lgtm--ui-state-comment-buffer ui-state)))
        (should (eq root (buffer-local-value 'lgtm--review-buffer comment-buffer)))
        (should (string-prefix-p "*lgtm-comment: Title*" (buffer-name comment-buffer)))
        (with-current-buffer comment-buffer
          (fundamental-mode)
          (should (eq root lgtm--review-buffer))
          (funcall lgtm-comment-major-mode)
          (should (eq root lgtm--review-buffer))
          (should (eq root (lgtm--review-root))))
        ;; Editing another comment reuses this review's comment buffer.
        (with-current-buffer root
          (lgtm-add-top-level-comment))
        (should (eq comment-buffer (lgtm--ui-state-comment-buffer ui-state)))
        (with-current-buffer comment-buffer
          (lgtm-quit-comment))
        (should-not (buffer-live-p comment-buffer))
        (should-not (lgtm--ui-state-comment-buffer ui-state))))))

;;; Borrowed buffers

(defun test-review-buffers--lgtm-overlays (buffer)
  "Return the lgtm comment overlays in BUFFER."
  (with-current-buffer buffer
    (save-restriction
      (widen)
      (seq-filter (lambda (ov) (overlay-get ov 'lgtm-overlay-type))
                  (overlays-in (point-min) (point-max))))))

(defun test-review-buffers--should-be-released (buffer read-only)
  "Check that BUFFER is live and carries no lgtm state.

Its `buffer-read-only' must be READ-ONLY (t or nil)."
  (should (buffer-live-p buffer))
  (with-current-buffer buffer
    (should-not lgtm-minor-mode)
    (should-not (local-variable-p 'lgtm--review-buffer))
    (should-not (local-variable-p 'lgtm--saved-read-only))
    (should (eq (and buffer-read-only t) read-only)))
  (should-not (test-review-buffers--lgtm-overlays buffer)))

(defun test-review-buffers--should-be-in-use (buffer root)
  "Check that BUFFER is live and in use by the review of ROOT."
  (should (buffer-live-p buffer))
  (with-current-buffer buffer
    (should lgtm-minor-mode)
    (should buffer-read-only)
    (should (eq root lgtm--review-buffer))))

(defun test-review-buffers--classification (root buffer)
  "Return how the review of ROOT adopted BUFFER: owned, borrowed or nil.

Signal an error if BUFFER is in both of the review's lists."
  (let* ((review (test-review-buffers--review root))
         (owned (memq buffer (lgtm--review-owned-buffers review)))
         (borrowed (memq buffer (lgtm--review-borrowed-buffers review))))
    (cond ((and owned borrowed) (error "Buffer is both owned and borrowed"))
          (owned 'owned)
          (borrowed 'borrowed))))

(defmacro test-review-buffers--with-file-buffer (var path &rest body)
  "Visit PATH in a buffer bound to VAR, run BODY, then kill the buffer.

The buffer stands for a file the user opened before starting a review."
  (declare (indent 2))
  `(let ((,var (find-file-noselect ,path)))
     (unwind-protect
         (progn ,@body)
       (when (buffer-live-p ,var)
         (with-current-buffer ,var
           (set-buffer-modified-p nil))
         (kill-buffer ,var)))))

(defun test-review-buffers--current-buffer-of (root)
  "Return the current revision buffer of the review of ROOT."
  (lgtm--ui-state-current-revision-buffer
   (lgtm--review-ui (test-review-buffers--review root))))

(defun test-review-buffers--check-borrowed-close (read-only)
  "Check closing a file review of a file that was open before the review.

The file buffer is made READ-ONLY (t or nil) before the review."
  (test-review-buffers--with-repos (repo)
    (test-review-buffers--with-file-buffer file-buffer (expand-file-name "a.txt" repo)
      (with-current-buffer file-buffer
        (read-only-mode (if read-only 1 -1)))
      (let ((root (lgtm-start (test-review-buffers--conf repo "url-a"))))
        (test-review-buffers--open-file root "a.txt")
        (should (eq file-buffer (test-review-buffers--current-buffer-of root)))
        (should (eq 'borrowed (test-review-buffers--classification root file-buffer)))
        (test-review-buffers--should-be-in-use file-buffer root)
        (test-review-buffers--add-file-comment root "a comment")
        (test-review-buffers--select-next-thread root)
        (should (test-review-buffers--lgtm-overlays file-buffer))
        (test-review-buffers--close-file root)
        (test-review-buffers--should-be-released file-buffer read-only)
        (should-not (test-review-buffers--classification root file-buffer))
        ;; Reviewing the file again borrows it again.
        (test-review-buffers--open-file root "a.txt")
        (should (eq 'borrowed (test-review-buffers--classification root file-buffer)))
        (test-review-buffers--close-file root)
        (test-review-buffers--should-be-released file-buffer read-only)))))

(ert-deftest test-review-buffers-borrowed-writable-restored-on-close ()
  "Closing a file review restores a writable buffer that was open before."
  (test-review-buffers--check-borrowed-close nil))

(ert-deftest test-review-buffers-borrowed-read-only-restored-on-close ()
  "Closing a file review restores a read-only buffer that was open before."
  (test-review-buffers--check-borrowed-close t))

(ert-deftest test-review-buffers-owned-file-buffer-killed-on-close ()
  "Closing a file review kills a file buffer that the review opened."
  (test-review-buffers--with-repos (repo)
    (let ((root (lgtm-start (test-review-buffers--conf repo "url-a"))))
      (should-not (find-buffer-visiting (expand-file-name "a.txt" repo)))
      (test-review-buffers--open-file root "a.txt")
      (let ((file-buffer (test-review-buffers--current-buffer-of root)))
        (should (eq 'owned (test-review-buffers--classification root file-buffer)))
        (test-review-buffers--close-file root)
        (should-not (buffer-live-p file-buffer))
        (should-not (test-review-buffers--classification root file-buffer))))))

(ert-deftest test-review-buffers-kill-releases-borrowed-buffer ()
  "Killing the top-level buffer restores a borrowed buffer and keeps its edits."
  (test-review-buffers--with-repos (repo)
    (test-review-buffers--with-file-buffer file-buffer (expand-file-name "a.txt" repo)
      ;; Unsaved changes at the end of the file, below the reviewed hunk.
      (with-current-buffer file-buffer
        (goto-char (point-max))
        (insert "unsaved\n"))
      (let ((root (lgtm-start (test-review-buffers--conf repo "url-a"))))
        (test-review-buffers--open-file root "a.txt")
        (should (eq 'borrowed (test-review-buffers--classification root file-buffer)))
        (test-review-buffers--add-file-comment root "a comment")
        (test-review-buffers--select-next-thread root)
        (kill-buffer root)
        (test-review-buffers--should-be-released file-buffer nil)
        (with-current-buffer file-buffer
          (should (buffer-modified-p))
          (should (string-suffix-p "unsaved\n" (buffer-string))))))))

(ert-deftest test-review-buffers-readopt-keeps-classification ()
  "Adopting a buffer again in the same review does not reclassify it.

Opening a file while another file review is active closes that one first
\(see `test-review-buffers-open-while-active-closes-first'), so this
calls `lgtm--adopt-buffer' directly."
  (test-review-buffers--with-repos (repo)
    (let ((root (lgtm-start (test-review-buffers--conf repo "url-a")))
          (owned (generate-new-buffer " *test-owned*"))
          (borrowed (generate-new-buffer " *test-borrowed*")))
      (unwind-protect
          (progn
            (lgtm--adopt-buffer root owned)
            (lgtm--adopt-buffer root owned t)
            (should (eq 'owned (test-review-buffers--classification root owned)))
            (lgtm--adopt-buffer root borrowed t)
            ;; The saved read-only state is not overwritten by the state lgtm set.
            (with-current-buffer borrowed
              (read-only-mode 1))
            (lgtm--adopt-buffer root borrowed)
            (lgtm--adopt-buffer root borrowed t)
            (should (eq 'borrowed (test-review-buffers--classification root borrowed)))
            (should (local-variable-p 'lgtm--saved-read-only borrowed))
            (should-not (buffer-local-value 'lgtm--saved-read-only borrowed)))
        (mapc (lambda (buffer) (when (buffer-live-p buffer) (kill-buffer buffer)))
              (list owned borrowed))))))

(ert-deftest test-review-buffers-shared-file-owned-by-first-review ()
  "Two reviews of one checkout share a file buffer that neither borrowed first.

The first review owns the buffer and the second borrows it.  Releasing it
in one review hands it to the other, and the last release kills it."
  (test-review-buffers--with-repos (repo)
    (dolist (close-first '(a b))
      (let* ((root-a (lgtm-start (test-review-buffers--conf repo "url-a")))
             (root-b (lgtm-start (test-review-buffers--conf repo "url-b"))))
        (test-review-buffers--open-file root-a "a.txt")
        (test-review-buffers--open-file root-b "a.txt")
        (let ((file-buffer (test-review-buffers--current-buffer-of root-a))
              (first (if (eq close-first 'a) root-a root-b))
              (second (if (eq close-first 'a) root-b root-a)))
          (should (eq file-buffer (test-review-buffers--current-buffer-of root-b)))
          (should (eq 'owned (test-review-buffers--classification root-a file-buffer)))
          (should (eq 'borrowed (test-review-buffers--classification root-b file-buffer)))
          (test-review-buffers--add-file-comment root-b "a comment")
          (test-review-buffers--close-file first)
          (test-review-buffers--should-be-in-use file-buffer second)
          (should (test-review-buffers--lgtm-overlays file-buffer))
          (should-not (test-review-buffers--classification first file-buffer))
          ;; The buffer is now owned by the review that still uses it.
          (should (eq 'owned (test-review-buffers--classification second file-buffer)))
          (test-review-buffers--close-file second)
          (should-not (buffer-live-p file-buffer)))
        (kill-buffer root-a)
        (kill-buffer root-b)))))

(ert-deftest test-review-buffers-shared-file-borrowed-by-both-reviews ()
  "Two reviews of one checkout borrow a file buffer the user had open.

Shutting down one review leaves the buffer to the other; shutting down
the other restores it."
  (test-review-buffers--with-repos (repo)
    (test-review-buffers--with-file-buffer file-buffer (expand-file-name "a.txt" repo)
      (let* ((root-a (lgtm-start (test-review-buffers--conf repo "url-a")))
             (root-b (lgtm-start (test-review-buffers--conf repo "url-b"))))
        (test-review-buffers--open-file root-a "a.txt")
        (test-review-buffers--open-file root-b "a.txt")
        (should (eq 'borrowed (test-review-buffers--classification root-a file-buffer)))
        (should (eq 'borrowed (test-review-buffers--classification root-b file-buffer)))
        (test-review-buffers--should-be-in-use file-buffer root-b)
        ;; Shut down B, which the back-pointer points at, while A uses the buffer.
        (with-current-buffer root-b
          (lgtm-shutdown))
        (test-review-buffers--should-be-in-use file-buffer root-a)
        (should (eq 'borrowed (test-review-buffers--classification root-a file-buffer)))
        ;; The saved state is still the user's, not the read-only state that
        ;; A set before B borrowed the buffer.
        (should (local-variable-p 'lgtm--saved-read-only file-buffer))
        (should-not (buffer-local-value 'lgtm--saved-read-only file-buffer))
        (with-current-buffer root-a
          (lgtm-shutdown))
        (test-review-buffers--should-be-released file-buffer nil)))))

;;; Opening and closing file reviews robustly
;;
;; Closing a file review demotes errors in its cleanup steps with
;; `with-demoted-errors'.  ERT binds `debug-on-error' to t, which makes
;; `with-demoted-errors' let errors through, so the tests that make a step
;; fail bind it to nil to get the behavior users see.

(defun test-review-buffers--ediff-control-buffers ()
  "Return the live ediff control buffers."
  (seq-filter (lambda (buffer)
                (with-current-buffer buffer
                  (derived-mode-p 'ediff-mode)))
              (buffer-list)))

(defun test-review-buffers--should-have-no-file-review (root)
  "Check that the review of ROOT has no trace of a file review."
  (let* ((review (test-review-buffers--review root))
         (ui-state (lgtm--review-ui review)))
    (should-not (test-review-buffers--active-file root))
    (should-not (lgtm--ui-state-control-buffer ui-state))
    (should-not (lgtm--ui-state-base-revision-buffer ui-state))
    (should-not (lgtm--ui-state-current-revision-buffer ui-state))
    (should-not (lgtm--review-window-config review))
    (should-not (test-review-buffers--ediff-control-buffers))
    (should (seq-every-p #'buffer-live-p (lgtm--review-owned-buffers review)))
    (should (seq-every-p #'buffer-live-p (lgtm--review-borrowed-buffers review)))))

(defun test-review-buffers--file-review-buffers (root)
  "Return (CONTROL BASE CURRENT), the file review buffers of ROOT."
  (let ((ui-state (lgtm--review-ui (test-review-buffers--review root))))
    (list (lgtm--ui-state-control-buffer ui-state)
          (lgtm--ui-state-base-revision-buffer ui-state)
          (lgtm--ui-state-current-revision-buffer ui-state))))

(defun test-review-buffers--check-reopen (root file-name)
  "Check that FILE-NAME can be reviewed (and closed) in the review of ROOT."
  (test-review-buffers--open-file root file-name)
  (should (equal file-name (lgtm--modified-file-ref-current-file-name
                            (test-review-buffers--active-file root))))
  (should (buffer-live-p (car (test-review-buffers--file-review-buffers root))))
  (test-review-buffers--close-file root)
  (test-review-buffers--should-have-no-file-review root))

(ert-deftest test-review-buffers-close-without-control-window ()
  "Closing works when the ediff control buffer is not shown in any window."
  (test-review-buffers--with-repos (repo)
    (test-review-buffers--with-file-buffer file-buffer (expand-file-name "a.txt" repo)
      (let ((root (lgtm-start (test-review-buffers--conf repo "url-a"))))
        (test-review-buffers--open-file root "a.txt")
        (pcase-let ((`(,control ,base ,current) (test-review-buffers--file-review-buffers root)))
          (should (eq current file-buffer))
          (should (eq 'borrowed (test-review-buffers--classification root file-buffer)))
          ;; As if the user ran C-x 1 in another window.
          (let ((window (frame-first-window)))
            (set-window-dedicated-p window nil)
            (delete-other-windows window)
            (set-window-buffer window root)
            (select-window window))
          (should-not (get-buffer-window control t))
          ;; Closing used to signal a `user-error' here and leave the file active.
          (with-current-buffer file-buffer
            (lgtm-close-review-file))
          (should-not (buffer-live-p control))
          (should-not (buffer-live-p base))
          (test-review-buffers--should-have-no-file-review root)
          (test-review-buffers--should-be-released file-buffer nil))
        (test-review-buffers--check-reopen root "a.txt")))))

(ert-deftest test-review-buffers-close-when-ediff-quit-fails ()
  "Closing resets the file review even if quitting ediff signals an error."
  (test-review-buffers--with-repos (repo)
    (let ((root (lgtm-start (test-review-buffers--conf repo "url-a"))))
      (test-review-buffers--open-file root "a.txt")
      (pcase-let ((`(,control ,base ,current) (test-review-buffers--file-review-buffers root)))
        (should (eq 'owned (test-review-buffers--classification root current)))
        (let ((debug-on-error nil)
              (inhibit-message t))
          (cl-letf (((symbol-function #'ediff-really-quit)
                     (lambda (&rest _) (error "Simulated ediff failure"))))
            (with-current-buffer control
              (lgtm-close-review-file))))
        (should-not (buffer-live-p control))
        (should-not (buffer-live-p base))
        (should-not (buffer-live-p current))
        (test-review-buffers--should-have-no-file-review root))
      (test-review-buffers--check-reopen root "a.txt"))))

(defun test-review-buffers--check-failed-open (function)
  "Check that a failure in FUNCTION while opening a file review leaves no trace.

FUNCTION is replaced by a function that signals an error.  The file
under review was open before, so the review borrows it."
  (test-review-buffers--with-repos (repo)
    (test-review-buffers--with-file-buffer file-buffer (expand-file-name "a.txt" repo)
      (let ((root (lgtm-start (test-review-buffers--conf repo "url-a"))))
        (cl-letf (((symbol-function function)
                   (lambda (&rest _) (error "Simulated failure"))))
          (should-error (test-review-buffers--open-file root "a.txt")))
        (test-review-buffers--should-have-no-file-review root)
        (test-review-buffers--should-be-released file-buffer nil)
        (should-not (test-review-buffers--classification root file-buffer))
        ;; Only the posframe buffer is left.
        (should (= 1 (length (lgtm--review-owned-buffers (test-review-buffers--review root)))))
        (test-review-buffers--check-reopen root "a.txt")
        (test-review-buffers--check-reopen root "b.txt")))))

(ert-deftest test-review-buffers-open-fails-after-ediff ()
  "A failure after ediff starts rolls the file review back."
  (test-review-buffers--check-failed-open #'lgtm--init-comment-overlays)
  (test-review-buffers--check-failed-open #'lgtm--restore-saved-buffer-locations))

(ert-deftest test-review-buffers-open-fails-in-ediff ()
  "A failure inside `ediff-buffers' rolls the file review back.

The control buffer already exists when ediff sets up its windows, but
lgtm has not been told about it yet."
  (test-review-buffers--check-failed-open #'ediff-setup-windows))

(ert-deftest test-review-buffers-open-fails-in-setup ()
  "A failure while setting up the revision buffers rolls them back."
  (test-review-buffers--check-failed-open #'lgtm--enable-mode))

(ert-deftest test-review-buffers-open-while-active-closes-first ()
  "Opening a file while a file review is active closes the active one first."
  (test-review-buffers--with-repos (repo)
    ;; Owned buffers of the first file review are killed.
    (let ((root (lgtm-start (test-review-buffers--conf repo "url-a"))))
      (test-review-buffers--open-file root "a.txt")
      (pcase-let ((`(,control ,base ,current) (test-review-buffers--file-review-buffers root)))
        (test-review-buffers--open-file root "b.txt")
        (should (equal "b.txt" (lgtm--modified-file-ref-current-file-name
                                (test-review-buffers--active-file root))))
        (should-not (buffer-live-p control))
        (should-not (buffer-live-p base))
        (should-not (buffer-live-p current))
        (should (equal (list (car (test-review-buffers--file-review-buffers root)))
                       (test-review-buffers--ediff-control-buffers)))
        (should (seq-every-p #'buffer-live-p
                             (lgtm--review-owned-buffers (test-review-buffers--review root))))
        (test-review-buffers--close-file root)
        (test-review-buffers--should-have-no-file-review root))
      (kill-buffer root))
    ;; Reopening a borrowed file restores it in between, so the saved
    ;; read-only state stays the user's.
    (test-review-buffers--with-file-buffer file-buffer (expand-file-name "a.txt" repo)
      (let ((root (lgtm-start (test-review-buffers--conf repo "url-a"))))
        (test-review-buffers--open-file root "a.txt")
        (test-review-buffers--open-file root "a.txt")
        (should (eq file-buffer (test-review-buffers--current-buffer-of root)))
        (should (eq 'borrowed (test-review-buffers--classification root file-buffer)))
        (should-not (buffer-local-value 'lgtm--saved-read-only file-buffer))
        (should (= 1 (length (test-review-buffers--ediff-control-buffers))))
        (test-review-buffers--close-file root)
        (test-review-buffers--should-be-released file-buffer nil)))))

(ert-deftest test-review-buffers-open-not-on-file ()
  "Opening a file review with point off a modified file is a `user-error'."
  (test-review-buffers--with-repos (repo)
    (let ((root (lgtm-start (test-review-buffers--conf repo "url-a"))))
      (with-current-buffer root
        (dolist (text '("Overview" "Modified Files" "Commits" "two"))
          (goto-char (point-max))
          (search-backward text)
          (should-error (lgtm-review-selected-modified-file) :type 'user-error)))
      (test-review-buffers--should-have-no-file-review root)
      (test-review-buffers--check-reopen root "a.txt"))))

;;; Marking files reviewed (M) and unreviewed (U)

(defun test-review-buffers--recording-backend (calls)
  "Return a review state backend that pushes its calls onto the symbol CALLS.

Each call is recorded as (OPERATION MODIFIED-FILE)."
  (make-lgtm--file-review-state-backend
   :mark-reviewed (lambda (file) (push (list 'reviewed file) (symbol-value calls)))
   :mark-unreviewed (lambda (file) (push (list 'unreviewed file) (symbol-value calls)))
   :file-reviewed-p (lambda (_file) nil)))

(defun test-review-buffers--modified-file (root file-name)
  "Return the `lgtm--modified-file-ref' of FILE-NAME in the review of ROOT."
  (seq-find (lambda (file)
              (equal file-name (lgtm--modified-file-ref-current-file-name file)))
            (lgtm--modified-file-manager-modified-files
             (lgtm--state-file-manager
              (lgtm--review-state (test-review-buffers--review root))))))

(defvar test-review-buffers--calls nil
  "The calls recorded by `test-review-buffers--recording-backend'.")

(ert-deftest test-review-buffers-mark-not-on-file ()
  "M and U off a modified file are a `user-error' and do not call the backend."
  (test-review-buffers--with-repos (repo)
    (setq test-review-buffers--calls nil)
    (let ((root (lgtm-start (test-review-buffers--conf
                             repo "url-a" nil
                             (test-review-buffers--recording-backend 'test-review-buffers--calls))))
          (no-sections (generate-new-buffer " *test-lgtm-no-sections*")))
      (unwind-protect
          (progn
            ;; A top-level comment, to have a comment section.
            (with-current-buffer root
              (lgtm-add-top-level-comment))
            (with-current-buffer (lgtm--ui-state-comment-buffer
                                  (lgtm--review-ui (test-review-buffers--review root)))
              (insert "a top-level comment")
              (lgtm-complete-comment))
            (lgtm-redraw root)
            (with-current-buffer root
              (dolist (text '("Overview" "Modified Files" "a top-level comment" "Commits" "two"))
                (goto-char (point-max))
                (search-backward text)
                ;; The top-level headings have no section at point at all.
                (let ((section (magit-section-at)))
                  (should-not (and section (lgtm--modified-file-ref-p (oref section value)))))
                (should-error (lgtm-mark-selected-modified-file-reviewed) :type 'user-error)
                (should-error (lgtm-mark-selected-modified-file-unreviewed) :type 'user-error)
                (should-error (lgtm-review-selected-modified-file) :type 'user-error)))
            ;; No section at all: a buffer of the review that is not the overview.
            (with-current-buffer no-sections
              (setq lgtm--review-buffer root)
              (should-not (magit-section-at))
              (should-error (lgtm-mark-selected-modified-file-reviewed) :type 'user-error)
              (should-error (lgtm-mark-selected-modified-file-unreviewed) :type 'user-error)
              (should-error (lgtm-review-selected-modified-file) :type 'user-error))
            (should-not test-review-buffers--calls)
            (test-review-buffers--should-have-no-file-review root))
        (kill-buffer no-sections)))))

(ert-deftest test-review-buffers-mark-file ()
  "M and U on a modified file call the backend with that file."
  (test-review-buffers--with-repos (repo)
    (setq test-review-buffers--calls nil)
    (let* ((root (lgtm-start (test-review-buffers--conf
                              repo "url-a" nil
                              (test-review-buffers--recording-backend 'test-review-buffers--calls))))
           (a (test-review-buffers--modified-file root "a.txt"))
           (b (test-review-buffers--modified-file root "b.txt")))
      (should (lgtm--modified-file-ref-p a))
      (should (lgtm--modified-file-ref-p b))
      (with-current-buffer root
        (goto-char (point-min))
        (search-forward "b.txt")
        (let ((start (marker-position (oref (magit-section-at) start))))
          (lgtm-mark-selected-modified-file-reviewed)
          ;; Point returns to the start of the file's section after the redraw.
          (should (= (point) start))
          (should (equal b (oref (magit-section-at) value))))
        (goto-char (point-min))
        (search-forward "a.txt")
        (lgtm-mark-selected-modified-file-unreviewed))
      (should (equal (reverse test-review-buffers--calls)
                     (list (list 'reviewed b) (list 'unreviewed a)))))))

(ert-deftest test-review-buffers-mark-reviewed-twice-sqlite ()
  "Marking a file reviewed twice with the sqlite backend is not an error."
  (skip-unless (and (fboundp 'sqlite-available-p) (sqlite-available-p)))
  (test-review-buffers--with-repos (repo)
    (let* ((db-file (make-temp-file "lgtm-test-db" nil ".sqlite"))
           (backend (lgtm--make-sqlite-review-state-backend db-file)))
      (unwind-protect
          (let ((root (lgtm-start (test-review-buffers--conf repo "url-a" nil backend))))
            (with-current-buffer root
              (dotimes (_ 2)
                (goto-char (point-min))
                (search-forward "a.txt")
                (lgtm-mark-selected-modified-file-reviewed)))
            (let ((a (test-review-buffers--modified-file root "a.txt")))
              (should (funcall (lgtm--file-review-state-backend-file-reviewed-p backend) a))
              (with-current-buffer root
                (goto-char (point-min))
                (search-forward "a.txt")
                (lgtm-mark-selected-modified-file-unreviewed))
              (should-not (funcall (lgtm--file-review-state-backend-file-reviewed-p backend) a))))
        (delete-file db-file)))))

;;; Section structure of the overview

(defun test-review-buffers--goto-line (text)
  "Move point to the start of the first line that is exactly TEXT."
  (goto-char (point-min))
  (re-search-forward (concat "^" (regexp-quote text) "$"))
  (goto-char (line-beginning-position)))

(defun test-review-buffers--section-on-line (text)
  "Return the section on the first line that is exactly TEXT."
  (save-excursion
    (test-review-buffers--goto-line text)
    (magit-section-at)))

(defconst test-review-buffers--top-level-headings
  '("Overview" "Modified Files" "Top-level Comments" "Commits")
  "The heading lines of the top-level parts of the overview.")

(ert-deftest test-review-buffers-overview-text ()
  "The overview renders as before: the root section adds no text."
  (test-review-buffers--with-repos (repo)
    (let ((root (lgtm-start (test-review-buffers--conf repo "url-a")))
          (head (with-temp-buffer
                  (let ((default-directory repo))
                    (call-process "git" nil t nil "rev-parse" "HEAD"))
                  (string-trim (buffer-string)))))
      (with-current-buffer root
        (should (equal (buffer-substring-no-properties (point-min) (point-max))
                       (concat "Overview\n"
                               "  Summary: Title\n"
                               "  State: open\n"
                               "  Author: me\n"
                               "  Created at " (lgtm--format-timestamp 0) "\n"
                               "  URL: url-a\n"
                               "\n"
                               "Description\n"
                               "\n"
                               "Description\n"
                               "\n"
                               "Modified Files\n"
                               "  repo\n"
                               "    [M] a.txt\n"
                               "    [A] b.txt\n"
                               "\n"
                               "\n"
                               "Top-level Comments\n"
                               "Commits\n"
                               "  repo\n"
                               "    " head "   two\n")))))))

(ert-deftest test-review-buffers-overview-single-root ()
  "The overview has one root section, and every heading has a section."
  (test-review-buffers--with-repos (repo)
    (let ((root (lgtm-start (test-review-buffers--conf repo "url-a"))))
      (with-current-buffer root
        (should (eq 'lgtm-overview (oref magit-root-section type)))
        (should-not (oref magit-root-section parent))
        ;; Each top-level part is a child of the root, in order.
        (should (equal (mapcar (lambda (text) (test-review-buffers--section-on-line text))
                               test-review-buffers--top-level-headings)
                       (oref magit-root-section children)))
        (dolist (section (oref magit-root-section children))
          (should (eq magit-root-section (oref section parent))))
        ;; The nested headings have sections too.
        (let ((description (test-review-buffers--section-on-line "Description")))
          (should (eq (test-review-buffers--section-on-line "Overview")
                      (oref description parent))))
        (dolist (heading '("Modified Files" "Commits"))
          (let* ((part (test-review-buffers--section-on-line heading))
                 (repo-section (car (oref part children))))
            (should repo-section)
            (should (equal "repo" (oref repo-section value)))
            (should (save-excursion
                      (goto-char (oref repo-section start))
                      (looking-at-p "  repo$")))))
        ;; Every line of the overview belongs to a section below the root.
        (goto-char (point-min))
        (while (not (eobp))
          (should (magit-section-at))
          (should-not (eq magit-root-section (magit-section-at)))
          (forward-line 1))
        ;; Siblings with headings have distinct identities, which the
        ;; visibility cache relies on.
        (let ((idents (mapcar #'magit-section-ident (oref magit-root-section children))))
          (should (equal idents (seq-uniq idents))))))))

(ert-deftest test-review-buffers-overview-toggle ()
  "TAB on a heading hides and shows its body, and that survives a redraw."
  (test-review-buffers--with-repos (repo)
    (let ((root (lgtm-start (test-review-buffers--conf repo "url-a"))))
      (with-current-buffer root
        (dolist (heading '("Overview" "Modified Files" "Commits"))
          (test-review-buffers--goto-line heading)
          (let ((section (magit-current-section))
                ;; The Overview heading spans the summary lines.
                (body (marker-position (oref (magit-current-section) content))))
            (should-not (oref section hidden))
            (should-not (invisible-p body))
            (call-interactively #'magit-section-toggle)
            (should (oref section hidden))
            (should (invisible-p body))
            (call-interactively #'magit-section-toggle)
            (should-not (oref section hidden))
            (should-not (invisible-p body))))
        ;; A file is collapsed by default; TAB shows its diff.
        (test-review-buffers--goto-line "    [M] a.txt")
        (let ((file-section (magit-current-section)))
          (should (oref file-section hidden))
          (call-interactively #'magit-section-toggle)
          (should-not (oref file-section hidden))
          (should (save-excursion (search-forward "+TWO" (oref file-section end) t))))
        ;; Hide Commits, then redraw: Commits stays hidden, the shown diff
        ;; stays shown, and the other parts are unaffected.
        (test-review-buffers--goto-line "Commits")
        (call-interactively #'magit-section-toggle)
        (lgtm-redraw root)
        (should (oref (test-review-buffers--section-on-line "Commits") hidden))
        (should-not (oref (test-review-buffers--section-on-line "Modified Files") hidden))
        (should-not (oref (test-review-buffers--section-on-line "Overview") hidden))
        (should-not (oref (test-review-buffers--section-on-line "    [M] a.txt") hidden))
        (should (oref (test-review-buffers--section-on-line "    [A] b.txt") hidden))))))

(ert-deftest test-review-buffers-overview-navigation ()
  "`magit-section-forward' and `-backward' move between top-level headings."
  (test-review-buffers--with-repos (repo)
    (let ((root (lgtm-start (test-review-buffers--conf repo "url-a"))))
      (with-current-buffer root
        ;; With the parts collapsed, the next section is the next part.
        (dolist (section (oref magit-root-section children))
          (magit-section-hide section))
        (test-review-buffers--goto-line "Overview")
        (dolist (heading (cdr test-review-buffers--top-level-headings))
          (call-interactively #'magit-section-forward)
          (should (= (point) (oref (test-review-buffers--section-on-line heading) start))))
        (dolist (heading (cdr (reverse test-review-buffers--top-level-headings)))
          (call-interactively #'magit-section-backward)
          (should (= (point) (oref (test-review-buffers--section-on-line heading) start))))
        ;; With the parts expanded, siblings are still reachable directly.
        (dolist (section (oref magit-root-section children))
          (magit-section-show section))
        (test-review-buffers--goto-line "Overview")
        (dolist (heading (cdr test-review-buffers--top-level-headings))
          (call-interactively #'magit-section-forward-sibling)
          (should (= (point) (oref (test-review-buffers--section-on-line heading) start))))))))

(ert-deftest test-review-buffers-overview-redraw-keeps-point ()
  "Redrawing the overview keeps point."
  (test-review-buffers--with-repos (repo)
    (let ((root (lgtm-start (test-review-buffers--conf repo "url-a"))))
      (with-current-buffer root
        (test-review-buffers--goto-line "Commits")
        (forward-char 3)
        (let ((pos (point)))
          (lgtm-redraw root)
          (should (= pos (point))))))))

;;; Moving between hunks (n and p)
;;
;; a.txt has two differences (line 2 changed, line 4 added); b.txt is added,
;; so its base pane is hidden and has one difference.  Opening a file moves
;; to its first difference.

(defun test-review-buffers--current-difference (root)
  "Return ediff's current difference in the file review of ROOT."
  (buffer-local-value 'ediff-current-difference
                      (car (test-review-buffers--file-review-buffers root))))

(defun test-review-buffers--hunk-from (root buffer command &optional arg)
  "Run the hunk COMMAND with ARG as if typed in BUFFER's window in ROOT's review.

Check that BUFFER's window is selected afterwards and that its point is
at the start of the new current difference, if there is one."
  (let ((window (get-buffer-window buffer)))
    (should window)
    (select-window window)
    (with-current-buffer buffer
      (funcall command arg))
    (should (eq buffer (window-buffer (selected-window))))
    (let* ((control (car (test-review-buffers--file-review-buffers root)))
           (n (test-review-buffers--current-difference root))
           (base (cadr (test-review-buffers--file-review-buffers root))))
      (when (and (>= n 0) (< n (buffer-local-value 'ediff-number-of-differences control)))
        (should (= (window-point (selected-window))
                   (ediff-get-diff-posn (if (eq buffer base) 'A 'B) 'beg n control)))))))

(ert-deftest test-review-buffers-hunks-from-revision-buffers ()
  "n and p work from the current and base revision buffers."
  (test-review-buffers--with-repos (repo)
    (let ((root (lgtm-start (test-review-buffers--conf repo "url-a"))))
      (test-review-buffers--open-file root "a.txt")
      (pcase-let ((`(,_control ,base ,current) (test-review-buffers--file-review-buffers root)))
        (should (= 0 (test-review-buffers--current-difference root)))
        (test-review-buffers--hunk-from root current #'lgtm-next-hunk)
        (should (= 1 (test-review-buffers--current-difference root)))
        (test-review-buffers--hunk-from root current #'lgtm-previous-hunk)
        (should (= 0 (test-review-buffers--current-difference root)))
        (test-review-buffers--hunk-from root base #'lgtm-next-hunk)
        (should (= 1 (test-review-buffers--current-difference root)))
        (test-review-buffers--hunk-from root base #'lgtm-previous-hunk)
        (should (= 0 (test-review-buffers--current-difference root)))
        ;; Prefix arguments are passed on to ediff.
        (test-review-buffers--hunk-from root current #'lgtm-previous-hunk)
        (should (= -1 (test-review-buffers--current-difference root)))
        (test-review-buffers--hunk-from root current #'lgtm-next-hunk 2)
        (should (= 1 (test-review-buffers--current-difference root)))
        ;; Ediff stops just past the last difference, and its error for
        ;; moving further is a user error.
        (test-review-buffers--hunk-from root current #'lgtm-next-hunk 5)
        (should (= 2 (test-review-buffers--current-difference root)))
        (should-error (test-review-buffers--hunk-from root current #'lgtm-next-hunk)
                      :type 'user-error))
      (test-review-buffers--close-file root)
      (test-review-buffers--should-have-no-file-review root))))

(ert-deftest test-review-buffers-hunks-from-control-pane ()
  "n and p still work from the ediff control pane."
  (test-review-buffers--with-repos (repo)
    (let ((root (lgtm-start (test-review-buffers--conf repo "url-a"))))
      (test-review-buffers--open-file root "a.txt")
      (let* ((control (car (test-review-buffers--file-review-buffers root)))
             (window (get-buffer-window control)))
        (select-window window)
        (with-current-buffer control
          (lgtm-next-hunk 1))
        (should (= 1 (test-review-buffers--current-difference root)))
        (with-current-buffer control
          (lgtm-previous-hunk 1))
        (should (= 0 (test-review-buffers--current-difference root)))
        (should (eq window (selected-window))))
      (test-review-buffers--close-file root))))

(ert-deftest test-review-buffers-hunks-without-ediff-windows ()
  "n and p work after the ediff windows were deleted (as by C-x 1).

Ediff only needs its control buffer to be current; it rebuilds its
window layout, and the user's window stays selected."
  (test-review-buffers--with-repos (repo)
    (let ((root (lgtm-start (test-review-buffers--conf repo "url-a"))))
      (test-review-buffers--open-file root "a.txt")
      (pcase-let ((`(,control ,base ,current) (test-review-buffers--file-review-buffers root)))
        (select-window (get-buffer-window current))
        (delete-other-windows)
        (should-not (get-buffer-window control t))
        (should-not (get-buffer-window base t))
        (test-review-buffers--hunk-from root current #'lgtm-next-hunk)
        (should (= 1 (test-review-buffers--current-difference root)))
        ;; Ediff restored its layout around the user's window.
        (should (get-buffer-window control))
        (should (get-buffer-window base)))
      (test-review-buffers--close-file root)
      (test-review-buffers--should-have-no-file-review root))))

(ert-deftest test-review-buffers-hunks-with-hidden-pane ()
  "n and p keep the empty pane of an added file hidden."
  (test-review-buffers--with-repos (repo)
    (let ((root (lgtm-start (test-review-buffers--conf repo "url-a"))))
      (test-review-buffers--open-file root "b.txt")
      (pcase-let ((`(,_control ,base ,current) (test-review-buffers--file-review-buffers root)))
        (should-not (get-buffer-window base))
        (should (= 0 (test-review-buffers--current-difference root)))
        ;; Ediff rebuilds the layout on every move, as one pane is missing;
        ;; the hook hides the pane again, and the file window is reselected.
        (test-review-buffers--hunk-from root current #'lgtm-previous-hunk)
        (should (= -1 (test-review-buffers--current-difference root)))
        (should-not (get-buffer-window base))
        (test-review-buffers--hunk-from root current #'lgtm-next-hunk)
        (should (= 0 (test-review-buffers--current-difference root)))
        (should-not (get-buffer-window base)))
      (test-review-buffers--close-file root))))

(ert-deftest test-review-buffers-hunks-without-file-review ()
  "n and p without an active file review are a `user-error'."
  (test-review-buffers--with-repos (repo)
    (let ((root (lgtm-start (test-review-buffers--conf repo "url-a"))))
      (with-current-buffer root
        (should-error (lgtm-next-hunk 1) :type 'user-error)
        (should-error (lgtm-previous-hunk 1) :type 'user-error))
      ;; The control buffer was killed behind lgtm's back.
      (test-review-buffers--open-file root "a.txt")
      (pcase-let ((`(,control ,_base ,current) (test-review-buffers--file-review-buffers root)))
        (let ((ediff-keep-variants t))
          (with-current-buffer control
            (ediff-really-quit nil)))
        (should-not (buffer-live-p control))
        (with-current-buffer current
          (should-error (lgtm-next-hunk 1) :type 'user-error)
          (should-error (lgtm-previous-hunk 1) :type 'user-error)))
      (with-current-buffer root
        (lgtm-close-review-file))
      (test-review-buffers--should-have-no-file-review root))))

;;; Redrawing the overview once per command

(defmacro test-review-buffers--counting-redraws (var &rest body)
  "Run BODY, binding VAR to the list of buffers redrawn so far, oldest first.

Each call of `lgtm--render-review-overview-ui' is recorded and then runs
the original function."
  (declare (indent 1))
  (let ((render (make-symbol "render"))
        (redrawn (make-symbol "redrawn")))
    `(let ((,redrawn '()))
       (cl-letf* ((,render (symbol-function #'lgtm--render-review-overview-ui))
                  ((symbol-function #'lgtm--render-review-overview-ui)
                   (lambda (review-buffer)
                     (setq ,redrawn (append ,redrawn (list review-buffer)))
                     (funcall ,render review-buffer))))
         (cl-symbol-macrolet ((,var ,redrawn))
           ,@body)))))

(defun test-review-buffers--remote-conf (repo calls)
  "Return a configuration of REPO whose remote fetches are counted in CALLS.

CALLS is a symbol whose value is incremented on each fetch.  There are
no remote comments, and no network is involved."
  (test-review-buffers--conf repo "url-a" nil nil
                             (lambda (_file-manager)
                               (set calls (1+ (symbol-value calls)))
                               (list nil))))

(defvar test-review-buffers--fetches 0
  "The number of remote fetches made by `test-review-buffers--remote-conf'.")

(ert-deftest test-review-buffers-refresh-with-file-open-redraws-once ()
  "Refreshing during a file review closes it and redraws the overview once."
  (test-review-buffers--with-repos (repo)
    (setq test-review-buffers--fetches 0)
    (let ((root (lgtm-start (test-review-buffers--remote-conf repo 'test-review-buffers--fetches))))
      (test-review-buffers--open-file root "a.txt")
      (should (test-review-buffers--active-file root))
      (should-not (get-buffer-window root))
      (test-review-buffers--counting-redraws redrawn
        (with-current-buffer root
          (lgtm-refresh-remote-conversations))
        (should (equal redrawn (list root))))
      (should (= 2 test-review-buffers--fetches))
      (test-review-buffers--should-have-no-file-review root)
      (should (eq root (window-buffer (selected-window)))))))

(ert-deftest test-review-buffers-refresh-without-file-redraws-once ()
  "Refreshing without a file review redraws and shows the overview once."
  (test-review-buffers--with-repos (repo)
    (setq test-review-buffers--fetches 0)
    (let ((root (lgtm-start (test-review-buffers--remote-conf repo 'test-review-buffers--fetches)))
          (other (generate-new-buffer " *test-other*")))
      (unwind-protect
          (progn
            (delete-other-windows)
            (switch-to-buffer other)
            (should-not (get-buffer-window root))
            (test-review-buffers--counting-redraws redrawn
              (with-current-buffer root
                (lgtm-refresh-remote-conversations))
              (should (equal redrawn (list root))))
            (should (= 2 test-review-buffers--fetches))
            (should (eq root (window-buffer (selected-window)))))
        (kill-buffer other)))))

(ert-deftest test-review-buffers-close-redraws-once ()
  "Closing a file review (q) redraws the overview once."
  (test-review-buffers--with-repos (repo)
    (let ((root (lgtm-start (test-review-buffers--conf repo "url-a"))))
      (test-review-buffers--open-file root "a.txt")
      (test-review-buffers--counting-redraws redrawn
        (test-review-buffers--close-file root)
        (should (equal redrawn (list root))))
      (test-review-buffers--should-have-no-file-review root)
      (should (eq root (window-buffer (selected-window)))))))

(ert-deftest test-review-buffers-switch-file-does-not-redraw ()
  "Opening a file while another is open does not redraw the overview.

A failed open still redraws it once, when it is rolled back."
  (test-review-buffers--with-repos (repo)
    (let ((root (lgtm-start (test-review-buffers--conf repo "url-a"))))
      (test-review-buffers--open-file root "a.txt")
      (test-review-buffers--counting-redraws redrawn
        (test-review-buffers--open-file root "b.txt")
        (should-not redrawn))
      (should (equal "b.txt" (lgtm--modified-file-ref-current-file-name
                              (test-review-buffers--active-file root))))
      (test-review-buffers--counting-redraws redrawn
        (cl-letf (((symbol-function #'lgtm--init-comment-overlays)
                   (lambda (&rest _) (error "Simulated failure"))))
          (should-error (test-review-buffers--open-file root "a.txt")))
        (should (equal redrawn (list root))))
      (test-review-buffers--should-have-no-file-review root)
      (should (eq root (window-buffer (selected-window)))))))

(ert-deftest test-review-buffers-close-redraw-argument ()
  "The REDRAW argument of `lgtm--close-review-file' is checked.

An invalid value signals before anything is closed."
  (test-review-buffers--with-repos (repo)
    (let ((root (lgtm-start (test-review-buffers--conf repo "url-a"))))
      (test-review-buffers--open-file root "a.txt")
      (dolist (invalid '(t no-redraws 1))
        (should-error (lgtm--close-review-file root invalid))
        (should (test-review-buffers--active-file root))
        (should (buffer-live-p (car (test-review-buffers--file-review-buffers root)))))
      (test-review-buffers--counting-redraws redrawn
        (lgtm--close-review-file root 'no-redraw)
        (should-not redrawn))
      (test-review-buffers--should-have-no-file-review root)
      (test-review-buffers--open-file root "a.txt")
      (test-review-buffers--counting-redraws redrawn
        (lgtm--close-review-file root 'redraw)
        (should (equal redrawn (list root))))
      (test-review-buffers--should-have-no-file-review root))))

;;; Creating file comments with C

(defun test-review-buffers--comment-with-content (root content)
  "Return the comment of the review of ROOT whose content is CONTENT."
  (seq-find (lambda (comment) (equal content (lgtm-comment-content comment)))
            (hash-table-values
             (lgtm--comment-manager-comments
              (lgtm--state-comment-manager
               (lgtm--review-state (test-review-buffers--review root)))))))

(defun test-review-buffers--comment-lines (root content)
  "Return (START-LINE END-LINE) of the comment of ROOT with CONTENT."
  (let ((loc (lgtm--comment-file-location
              (test-review-buffers--comment-with-content root content))))
    (list (lgtm-comment-file-location-start-line loc)
          (lgtm-comment-file-location-end-line loc))))

(defun test-review-buffers--create-comment (root text)
  "Run C in the current buffer of ROOT's file review, and complete TEXT."
  (lgtm-conversation-dwim)
  (should-not (region-active-p))
  (with-current-buffer (lgtm--ui-state-comment-buffer
                        (lgtm--review-ui (test-review-buffers--review root)))
    (insert text)
    (lgtm-complete-comment)))

(ert-deftest test-review-buffers-create-comment-at-point ()
  "C comments on the line at point, or on the lines of the active region."
  (test-review-buffers--with-repos (repo)
    (let ((root (lgtm-start (test-review-buffers--conf repo "url-a"))))
      (test-review-buffers--open-file root "a.txt")
      (let ((current (test-review-buffers--current-buffer-of root))
            (transient-mark-mode t))
        (with-current-buffer current
          ;; The review opened the file, so the mark was never set.
          (should-not (mark t))
          (goto-char (point-min))
          (forward-line 2)
          (test-review-buffers--create-comment root "on line 3")
          (should (equal '(3 3) (test-review-buffers--comment-lines root "on line 3")))
          ;; The region overlay covers line 3.
          (let ((region (seq-find (lambda (ov) (eq 'region (overlay-get ov 'lgtm-overlay-type)))
                                  (overlays-in (point-min) (point-max)))))
            (should region)
            (should (= 3 (line-number-at-pos (overlay-start region))))
            (should (= 3 (line-number-at-pos (overlay-end region)))))
          ;; Lines 1 and 2 selected as whole lines (C-SPC C-n C-n).
          (goto-char (point-min))
          (push-mark (point) t t)
          (forward-line 2)
          (test-review-buffers--create-comment root "on lines 1-2")
          (should (equal '(1 2) (test-review-buffers--comment-lines root "on lines 1-2")))
          ;; The mark is now inactive but set, at the start of the buffer.
          (should (mark t))
          (goto-char (point-max))
          (forward-line -1)
          (test-review-buffers--create-comment root "on line 4")
          (should (equal '(4 4) (test-review-buffers--comment-lines root "on line 4"))))))))

;;; Comment thread display

(defconst test-review-buffers--long-comment
  (mapconcat (lambda (i) (format "paragraph %d" i)) (number-sequence 1 15) "\n\n")
  "A comment that renders to many more lines than an overlay shows.")

(defun test-review-buffers--header-overlays (buffer)
  "Return the header overlays (the inline comment text) in BUFFER."
  (seq-filter (lambda (ov) (eq 'header (overlay-get ov 'lgtm-overlay-type)))
              (test-review-buffers--lgtm-overlays buffer)))

(defun test-review-buffers--overlay-text (buffer)
  "Return the inline comment text of the only thread in BUFFER."
  (let ((overlays (test-review-buffers--header-overlays buffer)))
    (should (= 1 (length overlays)))
    (overlay-get (car overlays) 'before-string)))

(defun test-review-buffers--select-next-thread (review-buffer)
  "Select the next thread in the current revision buffer of REVIEW-BUFFER."
  (with-current-buffer (test-review-buffers--current-buffer-of review-buffer)
    (lgtm-next-thread)))

(defun test-review-buffers--line-count (string)
  "Return the number of lines in STRING."
  (cl-count ?\n string))

(ert-deftest test-review-buffers-window-lines ()
  "The overlay view of a thread is clamped to the lines there are."
  (let ((lines '("a" "b" "c" "d" "e")))
    (should (equal '(("a" "b") 0 3) (lgtm--window-lines lines 0 2)))
    (should (equal '(("c" "d") 2 1) (lgtm--window-lines lines 2 2)))
    ;; Scrolling past either end stops at the end.
    (should (equal '(("d" "e") 3 0) (lgtm--window-lines lines 10 2)))
    (should (equal '(("a" "b") 0 3) (lgtm--window-lines lines -4 2)))
    ;; No limit, or a limit larger than the thread, shows everything.
    (should (equal (list lines 0 0) (lgtm--window-lines lines 3 nil)))
    (should (equal (list lines 0 0) (lgtm--window-lines lines 3 50)))))

(ert-deftest test-review-buffers-long-comment-overlay-is-capped ()
  "A long comment is cut off in its overlay, saying how much is left out."
  (let ((lgtm-comment-thread-display 'side-window)
        (lgtm-comment-overlay-max-lines 6))
    (test-review-buffers--with-repos (repo)
      (let ((root (lgtm-start (test-review-buffers--conf repo "url-a"))))
        (test-review-buffers--open-file root "a.txt")
        (test-review-buffers--add-file-comment root test-review-buffers--long-comment)
        (test-review-buffers--select-next-thread root)
        (let ((text (test-review-buffers--overlay-text (test-review-buffers--current-buffer-of root))))
          ;; The shown lines, the indicator and the blank separator line.
          (should (= 8 (test-review-buffers--line-count text)))
          (should (string-match-p "paragraph 1\n" text))
          (should-not (string-match-p "paragraph 15" text))
          (should (string-match-p "more lines below (see the thread window)" text)))))))

(ert-deftest test-review-buffers-short-comment-overlay-is-whole ()
  "A comment that fits in its overlay is shown without an indicator."
  (let ((lgtm-comment-thread-display 'side-window))
    (test-review-buffers--with-repos (repo)
      (let ((root (lgtm-start (test-review-buffers--conf repo "url-a"))))
        (test-review-buffers--open-file root "a.txt")
        (test-review-buffers--add-file-comment root "short")
        (test-review-buffers--select-next-thread root)
        (let ((text (test-review-buffers--overlay-text (test-review-buffers--current-buffer-of root))))
          (should (string-match-p "| me at .* \\[DRAFT\\] |\n\nshort\n\n\\'" text))
          (should-not (string-match-p "more line" text)))))))

(ert-deftest test-review-buffers-inline-thread-scrolls ()
  "With `inline' display, the scroll commands move the overlay's view."
  (let ((lgtm-comment-thread-display 'inline)
        (lgtm-comment-overlay-max-lines 6))
    (test-review-buffers--with-repos (repo)
      (let* ((root (lgtm-start (test-review-buffers--conf repo "url-a")))
             (ui-state (lgtm--review-ui (test-review-buffers--review root))))
        (test-review-buffers--open-file root "a.txt")
        (test-review-buffers--add-file-comment root test-review-buffers--long-comment)
        (test-review-buffers--select-next-thread root)
        (let ((current (test-review-buffers--current-buffer-of root)))
          (should (string-search (format "(%s to scroll)"
                                         (substitute-command-keys "\\<lgtm-minor-mode-map>\\[lgtm-scroll-thread-forward]"))
                                 (test-review-buffers--overlay-text current)))
          (with-current-buffer current
            (lgtm-scroll-thread-forward 3))
          (let ((text (test-review-buffers--overlay-text current)))
            (should (= 3 (lgtm--ui-state-inline-scroll-offset ui-state)))
            (should (string-match-p "3 more lines above" text))
            (should (string-match-p "more lines below" text)))
          ;; A page is one line less than the overlay shows.
          (with-current-buffer current
            (lgtm-scroll-thread-backward))
          (should (= 0 (lgtm--ui-state-inline-scroll-offset ui-state)))
          ;; Scrolling stops at the end of the thread.
          (with-current-buffer current
            (lgtm-scroll-thread-forward 1000))
          (let ((text (test-review-buffers--overlay-text current)))
            (should (string-match-p "paragraph 15" text))
            (should-not (string-match-p "more lines below" text)))
          ;; No other window shows the thread.
          (should-not (get-buffer-window (lgtm--ui-state-posframe-buffer ui-state) t)))))))

(ert-deftest test-review-buffers-scroll-without-selection ()
  "Scrolling the thread with no thread selected is a user error."
  (let ((lgtm-comment-thread-display 'inline))
    (test-review-buffers--with-repos (repo)
      (let ((root (lgtm-start (test-review-buffers--conf repo "url-a"))))
        (test-review-buffers--open-file root "a.txt")
        (with-current-buffer (test-review-buffers--current-buffer-of root)
          (should-error (lgtm-scroll-thread-forward) :type 'user-error))))))

(ert-deftest test-review-buffers-collapsed-threads ()
  "With `collapsed' display, only the selected thread is expanded."
  (let ((lgtm-comment-thread-display 'collapsed))
    (test-review-buffers--with-repos (repo)
      (let ((root (lgtm-start (test-review-buffers--conf repo "url-a"))))
        (test-review-buffers--open-file root "a.txt")
        (test-review-buffers--add-file-comment root "first thread\n\nmore text")
        (test-review-buffers--add-file-comment root "second thread")
        (test-review-buffers--select-next-thread root)
        (let* ((texts (mapcar (lambda (ov) (overlay-get ov 'before-string))
                              (test-review-buffers--header-overlays
                               (test-review-buffers--current-buffer-of root))))
               (collapsed (seq-filter (lambda (text) (string-prefix-p "▸ " text)) texts)))
          (should (= 2 (length texts)))
          ;; The new comment is selected; the other thread is one line.
          (should (equal '("▸ me [DRAFT]: first thread\n\n") collapsed))
          (should (seq-some (lambda (text) (string-match-p "\n\nsecond thread\n" text)) texts)))))))

(ert-deftest test-review-buffers-side-window-thread ()
  "With `side-window' display, the selected thread is shown in a window."
  (let ((lgtm-comment-thread-display 'side-window))
    (test-review-buffers--with-repos (repo)
      (let* ((root (lgtm-start (test-review-buffers--conf repo "url-a")))
             (thread-buffer (get-buffer (lgtm--ui-state-posframe-buffer
                                         (lgtm--review-ui (test-review-buffers--review root))))))
        (test-review-buffers--open-file root "a.txt")
        (test-review-buffers--add-file-comment root "a comment")
        (test-review-buffers--select-next-thread root)
        (should (get-buffer-window thread-buffer))
        (should (string-match-p "a comment" (with-current-buffer thread-buffer (buffer-string))))
        (with-current-buffer (test-review-buffers--current-buffer-of root)
          (lgtm-clear-selected-comment))
        (should-not (get-buffer-window thread-buffer))))))

(ert-deftest test-review-buffers-thread-frame-placement ()
  "The thread popup covers the pane that is not focused."
  (test-review-buffers--with-repos (repo)
    (let* ((root (lgtm-start (test-review-buffers--conf repo "url-a")))
           (ui-state (lgtm--review-ui (test-review-buffers--review root))))
      (test-review-buffers--open-file root "a.txt")
      (let* ((base (lgtm--ui-state-base-revision-buffer ui-state))
             (current (lgtm--ui-state-current-revision-buffer ui-state))
             (base-window (get-buffer-window base))
             (current-window (get-buffer-window current)))
        (should (and base-window current-window))
        (with-selected-window current-window
          (should (equal (cons base-window 'cover) (lgtm--thread-frame-placement ui-state current))))
        (with-selected-window base-window
          (should (equal (cons current-window 'cover) (lgtm--thread-frame-placement ui-state base))))
        ;; When neither pane is focused (e.g., the comment editor is), keep
        ;; the commented buffer visible.
        (with-selected-window (lgtm--ediff-control-window ui-state)
          (should (equal (cons base-window 'cover) (lgtm--thread-frame-placement ui-state current)))
          (should (equal (cons current-window 'cover) (lgtm--thread-frame-placement ui-state base))))))))

(ert-deftest test-review-buffers-thread-frame-placement-single-pane ()
  "With one ediff pane, the thread popup goes on its right side."
  (test-review-buffers--with-repos (repo)
    (let* ((root (lgtm-start (test-review-buffers--conf repo "url-a")))
           (ui-state (lgtm--review-ui (test-review-buffers--review root))))
      ;; b.txt is added, so lgtm hides the empty base pane.
      (test-review-buffers--open-file root "b.txt")
      (let* ((current (lgtm--ui-state-current-revision-buffer ui-state))
             (current-window (get-buffer-window current)))
        (should-not (get-buffer-window (lgtm--ui-state-base-revision-buffer ui-state)))
        (with-selected-window current-window
          (should (equal (cons current-window 'right) (lgtm--thread-frame-placement ui-state current))))))))

(ert-deftest test-review-buffers-thread-frame-size ()
  "The popup size follows the options and always fits in its window."
  (let* ((window (selected-window))
         (width (window-body-width window))
         (height (window-body-height window)))
    (let ((lgtm-comment-thread-frame-width nil)
          (lgtm-comment-thread-frame-height 1000))
      (should (equal (cons (1- width) (1- height)) (lgtm--thread-frame-size window 'cover)))
      (should (equal (/ width 2) (car (lgtm--thread-frame-size window 'right)))))
    (let ((lgtm-comment-thread-frame-width 0.25)
          (lgtm-comment-thread-frame-height 5))
      (should (equal (cons (floor (* 0.25 width)) 5) (lgtm--thread-frame-size window 'cover))))
    (let ((lgtm-comment-thread-frame-width 10000))
      (should (= (1- width) (car (lgtm--thread-frame-size window 'right)))))))

(ert-deftest test-review-buffers-thread-frame-hide ()
  "The popup hides outside the review and over the focused pane."
  (test-review-buffers--with-repos (repo)
    (let* ((root (lgtm-start (test-review-buffers--conf repo "url-a")))
           (ui-state (lgtm--review-ui (test-review-buffers--review root)))
           (other (generate-new-buffer " *test-other*")))
      (unwind-protect
          (progn
            (test-review-buffers--open-file root "a.txt")
            (let ((base-window (get-buffer-window (lgtm--ui-state-base-revision-buffer ui-state)))
                  (current-window (get-buffer-window (lgtm--ui-state-current-revision-buffer ui-state))))
              (setf (lgtm--ui-state-covered-window ui-state) base-window)
              (with-selected-window current-window
                (should-not (lgtm--thread-frame-hide-p ui-state root)))
              (with-selected-window (lgtm--ediff-control-window ui-state)
                (should-not (lgtm--thread-frame-hide-p ui-state root)))
              (with-selected-window base-window
                (should (lgtm--thread-frame-hide-p ui-state root)))
              (with-selected-window current-window
                (switch-to-buffer other)
                (should (lgtm--thread-frame-hide-p ui-state root)))))
        (kill-buffer other)))))

(provide 'test-review-buffers)

;;; test-review-buffers.el ends here
