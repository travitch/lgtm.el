;; test-github-utils.el -*- lexical-binding: t; -*-
;;
;; This file has tests for the Github adapter

(require 'cl-lib)
(require 'lgtm-github)

;;; Code:

(ert-deftest test-empty-data ()
  (should (equal (lgtm-github--graphql-select nil '(foo bar)) nil)))

(ert-deftest test- ()
  (let ((data '(root (body)))
        (path '((root . 0)))
        (expected '(body)))
    (should (equal (lgtm-github--graphql-select data path) expected))))

(ert-deftest test-mutation-parsing1 ()
  (let ((data '(data (addPullRequestReview (pullRequestReview (id . "PRR_kwDONpeWls7YEzTP")))))
        (path '((data . 0) (addPullRequestReview . 0) (pullRequestReview . 0) id))
        (expected "PRR_kwDONpeWls7YEzTP"))
    (should (equal (lgtm-github--graphql-select data path) expected))))

;;; Creating file comments in the pending review
;;
;; Adding a file comment deletes the pending review and recreates it with the
;; new comment plus the existing drafts.  These tests stub out the network
;; calls to check that drafts are not silently lost when that goes wrong.

(defun test-github--file-ref (name)
  "A modified file NAME in a test repository."
  (make-lgtm--modified-file-ref
   :repository-ref (make-lgtm--repository-ref :name "repo" :path "/repo" :base-revision (make-lgtm--git-revision :hash "abc"))
   :modification-type 'lgtm-modification-type-modified
   :base-file-name name :base-file-hash nil
   :current-file-name name :current-file-hash nil))

(defun test-github--draft (id file-ref line content)
  "An unpublished comment ID with CONTENT at LINE of the current version of FILE-REF."
  (make-lgtm-comment :ref (make-lgtm-comment-ref :id id)
                     :location (vector 'lgtm-comment-location-file-location
                                       (make-lgtm-comment-file-location :version 'lgtm-file-version-current
                                                                        :file-ref file-ref :start-line line :end-line line))
                     :author "me" :created-timestamp 1 :updated-timestamp 1
                     :content content :is-published nil))

(defun test-github--pr-info ()
  "A PR with a cached pending review."
  (make-lgtm-github--pr-info :owner "owner" :repository-name "repo" :number 1 :review-id "R1"))

(defmacro test-github--with-stubs (drafts create-fn &rest body)
  "Run BODY with the GitHub network calls stubbed.

The pending review holds DRAFTS (a list of comments, or a
`lgtm-github--pending-review-comments') and creating a review calls CREATE-FN with
the list of comments.  The server's pending review is `server-review-id'
\(initially \"R1\"), which BODY can set (nil for none).  BODY can inspect
`deleted' (the ids of the deleted reviews), `created' (the comment lists
passed to review creation, in order), `warnings' (the (MESSAGE LEVEL)
pairs that were displayed) and `messages' (the strings shown with
`message')."
  (declare (indent 2))
  `(let ((deleted nil) (created nil) (warnings nil) (messages nil) (server-review-id "R1"))
     (cl-letf (((symbol-function 'lgtm-github--get-existing-pending-review)
                (lambda (_user _pr-info) server-review-id))
               ((symbol-function 'lgtm-github--get-pending-review-comments)
                (lambda (&rest _)
                  (let ((pending ,drafts))
                    (if (lgtm-github--pending-review-comments-p pending)
                        pending
                      (make-lgtm-github--pending-review-comments :comments pending)))))
               ((symbol-function 'lgtm-github--delete-pending-review)
                (lambda (_pr-info review-id) (push review-id deleted)))
               ((symbol-function 'lgtm-github--create-new-review)
                (lambda (_pr-info comments)
                  (setq created (append created (list comments)))
                  (funcall ,create-fn comments)))
               ((symbol-function 'display-warning)
                (lambda (_type message &optional level _buffer)
                  (push (list message (or level :warning)) warnings)))
               ((symbol-function 'message)
                (lambda (format-string &rest args)
                  (push (apply #'format format-string args) messages))))
       ,@body)))

(ert-deftest test-github-create-comment-success ()
  (let* ((file (test-github--file-ref "a.el"))
         (old (list (test-github--draft "old" file 1 "old draft")))
         (new (test-github--draft "new" file 2 "new comment"))
         (pr-info (test-github--pr-info)))
    (test-github--with-stubs old (lambda (_) "R2")
      (should (lgtm-server-id-p (lgtm-github--create-review-comment "me" nil pr-info new)))
      (should (equal deleted '("R1")))
      (should (equal created (list (cons new old))))
      (should (equal (lgtm-github--pr-info-review-id pr-info) "R2"))
      (should (null warnings)))))

(ert-deftest test-github-create-comment-non-http-error-recovers ()
  "A non-HTTP error while recreating the review still restores the old drafts."
  (let* ((file (test-github--file-ref "a.el"))
         (old (list (test-github--draft "old" file 1 "old draft")))
         (new (test-github--draft "new" file 2 "new comment"))
         (pr-info (test-github--pr-info)))
    (test-github--with-stubs old (lambda (comments)
                                   (if (memq new comments) (error "Connection reset") "R2"))
      (should (null (lgtm-github--create-review-comment "me" nil pr-info new)))
      (should (equal deleted '("R1")))
      (should (equal created (list (cons new old) old)))
      (should (equal (lgtm-github--pr-info-review-id pr-info) "R2"))
      ;; Only an ordinary warning: the drafts were restored.
      (should (= 1 (length warnings)))
      (should-not (eq :error (cadr (car warnings)))))))

(defun test-github--lost-comments-file (message)
  "Return the lost-comments file named in MESSAGE, or nil."
  (when (string-match "saved to \\(.*lgtm-lost-comments-[^ \n]*\\.md\\)" message)
    (match-string 1 message)))

(ert-deftest test-github-create-comment-recovery-failure-saves-drafts ()
  "If the drafts cannot be restored, save them to a file and point the user to it."
  (let* ((file (test-github--file-ref "a.el"))
         (old (list (test-github--draft "old1" file 1 "first old draft")
                    (test-github--draft "old2" file 7 "second old draft")))
         (new (test-github--draft "new" file 2 "new comment"))
         (pr-info (test-github--pr-info))
         (saved nil))
    (unwind-protect
        (test-github--with-stubs old (lambda (_) (signal 'ghub-http-error '(422 "Unprocessable")))
          (should (null (lgtm-github--create-review-comment "me" nil pr-info new)))
          (should (equal deleted '("R1")))
          (should (equal created (list (cons new old) old)))
          ;; The deleted review must not be reused.
          (should (null (lgtm-github--pr-info-review-id pr-info)))
          (should (= 1 (length messages)))
          (setq saved (test-github--lost-comments-file (car messages)))
          (should saved)
          (should (file-in-directory-p saved temporary-file-directory))
          (should (file-exists-p saved))
          (let ((contents (with-temp-buffer
                            (insert-file-contents saved)
                            (buffer-string))))
            (should (string-match-p "owner/repo#1" contents))
            (should (string-match-p "^## a\\.el (current), lines 1-1$" contents))
            (should (string-match-p "^## a\\.el (current), lines 7-7$" contents))
            (should (string-match-p "first old draft" contents))
            (should (string-match-p "second old draft" contents)))
          ;; The warning is still an error and points to the file, without the bodies.
          (should (= 1 (length warnings)))
          (pcase-let ((`(,message ,level) (car warnings)))
            (should (eq level :error))
            (should (string-match-p "Unprocessable" message))
            (should (string-match-p (regexp-quote saved) message))
            (should-not (string-match-p "old draft" message))))
      (when (and saved (file-exists-p saved))
        (delete-file saved)))))

(ert-deftest test-github-create-comment-recovery-failure-save-fails ()
  "If the lost drafts cannot be saved, they are put in the warning instead."
  (let* ((file (test-github--file-ref "a.el"))
         (old (list (test-github--draft "old1" file 1 "first old draft")
                    (test-github--draft "old2" file 7 "second old draft")))
         (new (test-github--draft "new" file 2 "new comment"))
         (pr-info (test-github--pr-info))
         (attempted nil))
    (unwind-protect
        (test-github--with-stubs old (lambda (_) (signal 'ghub-http-error '(422 "Unprocessable")))
          (cl-letf (((symbol-function 'write-region)
                     (lambda (_start _end filename &rest _)
                       (push filename attempted)
                       (signal 'file-error (list "Disk full" filename)))))
            (should (null (lgtm-github--create-review-comment "me" nil pr-info new))))
          (should attempted)
          ;; The half-created file is cleaned up.
          (should-not (seq-some #'file-exists-p attempted))
          (should (null (lgtm-github--pr-info-review-id pr-info)))
          (should (null messages))
          (should (= 1 (length warnings)))
          (pcase-let ((`(,message ,level) (car warnings)))
            (should (eq level :error))
            (should (string-match-p "first old draft" message))
            (should (string-match-p "second old draft" message))
            (should (string-match-p "a\\.el (current), lines 7-7" message))))
      (dolist (f attempted)
        (when (file-exists-p f) (delete-file f))))))

(ert-deftest test-github-create-comment-unconvertible-draft-aborts ()
  "A draft with no path at its version cannot be resubmitted, so nothing is deleted."
  (let* ((file (test-github--file-ref "a.el"))
         ;; An added file has no base version, so a comment on its base has no path.
         (added (make-lgtm--modified-file-ref
                 :repository-ref (lgtm--modified-file-ref-repository-ref file)
                 :modification-type 'lgtm-modification-type-added
                 :base-file-name nil :base-file-hash nil
                 :current-file-name "new.el" :current-file-hash nil))
         (orphan (make-lgtm-comment :ref (make-lgtm-comment-ref :id "orphan")
                                    :location (vector 'lgtm-comment-location-file-location
                                                      (make-lgtm-comment-file-location :version 'lgtm-file-version-base
                                                                                       :file-ref added :start-line 3 :end-line 3))
                                    :author "me" :content "orphaned draft" :is-published nil))
         (old (list (test-github--draft "old" file 1 "old draft") orphan))
         (new (test-github--draft "new" file 2 "new comment"))
         (pr-info (test-github--pr-info)))
    (test-github--with-stubs old (lambda (_) "R2")
      (should (null (lgtm-github--create-review-comment "me" nil pr-info new)))
      (should (null deleted))
      (should (null created))
      (should (equal (lgtm-github--pr-info-review-id pr-info) "R1"))
      (should (= 1 (length warnings)))
      (pcase-let ((`(,message ,level) (car warnings)))
        (should (eq level :error))
        (should (string-match-p "orphaned draft" message))
        (should-not (string-match-p "lines 1-1" message))))))

(ert-deftest test-github-create-comment-unparsed-draft-aborts ()
  "A pending draft that could not be parsed would be lost, so nothing is deleted."
  (let* ((file (test-github--file-ref "a.el"))
         (pending (make-lgtm-github--pending-review-comments
                   :comments (list (test-github--draft "old" file 1 "old draft"))
                   :unparsed (list '((id . "PRRC_x") (body . "unreadable draft")
                                     (path . "gone.el") (startLine . 4) (line . 6) (state . "PENDING")))))
         (new (test-github--draft "new" file 2 "new comment"))
         (pr-info (test-github--pr-info)))
    (test-github--with-stubs pending (lambda (_) "R2")
      (should (null (lgtm-github--create-review-comment "me" nil pr-info new)))
      (should (null deleted))
      (should (null created))
      (should (equal (lgtm-github--pr-info-review-id pr-info) "R1"))
      (should (= 1 (length warnings)))
      (pcase-let ((`(,message ,level) (car warnings)))
        (should (eq level :error))
        (should (string-match-p "gone\\.el, lines 4-6" message))
        (should (string-match-p "left unchanged" message))))))

;;; The cached id of the pending review
;;
;; Submitting the pending review makes it no longer pending, and the user can
;; also submit or delete it on github.com, so the cached id must not be
;; trusted when it is about to be deleted.

(defmacro test-github--with-posts (post-fn &rest body)
  "Run BODY with `ghub-post' calling POST-FN with the resource and arguments.

BODY can inspect `posts', the (RESOURCE ARGUMENTS) pairs posted, in order."
  (declare (indent 1))
  `(let ((posts nil))
     (cl-letf (((symbol-function 'ghub-post)
                (lambda (resource arguments &rest _)
                  (setq posts (append posts (list (list resource arguments))))
                  (funcall ,post-fn resource arguments))))
       ,@body)))

(ert-deftest test-github-submit-clears-review-id ()
  "Submitting and approving post to the cached review and then forget it."
  (dolist (case '((lgtm-github--submit-review "COMMENT")
                  (lgtm-github--approve-pr "APPROVE")))
    (pcase-let ((`(,submit ,event) case)
                (pr-info (test-github--pr-info)))
      (test-github--with-posts (lambda (&rest _) nil)
        (should (null (funcall submit "me" pr-info)))
        (should (equal (mapcar #'car posts) '("/repos/owner/repo/pulls/1/reviews/R1/events")))
        (should (equal (alist-get 'event (cadr (car posts))) event))
        (should (null (lgtm-github--pr-info-review-id pr-info)))))))

(ert-deftest test-github-failed-submit-keeps-review-id ()
  "If submitting fails, the review is still pending, so its id is kept."
  (dolist (submit '(lgtm-github--submit-review lgtm-github--approve-pr))
    (let ((pr-info (test-github--pr-info)))
      (test-github--with-posts (lambda (&rest _) (signal 'ghub-http-error '(422 "Unprocessable")))
        (should-error (funcall submit "me" pr-info) :type 'ghub-http-error)
        (should (= 1 (length posts)))
        (should (equal (lgtm-github--pr-info-review-id pr-info) "R1"))))))

(ert-deftest test-github-create-comment-after-submit ()
  "A file comment after a submit uses a new pending review, not the submitted one."
  (let* ((file (test-github--file-ref "a.el"))
         (new (test-github--draft "new" file 2 "new comment"))
         (pr-info (test-github--pr-info))
         (next-id 1))
    (test-github--with-stubs nil (lambda (_) (format "R%d" (cl-incf next-id)))
      (test-github--with-posts (lambda (&rest _) nil)
        (should (null (lgtm-github--submit-review "me" pr-info))))
      ;; R1 was submitted, so the server has no pending review any more.
      (setq server-review-id nil)
      (should (lgtm-server-id-p (lgtm-github--create-review-comment "me" nil pr-info new)))
      (should-not (member "R1" deleted))
      ;; An empty review R2 is created, then replaced by R3 holding the comment.
      (should (equal created (list nil (list new))))
      (should (equal deleted '("R2")))
      (should (equal (lgtm-github--pr-info-review-id pr-info) "R3"))
      (should (null warnings)))))

(ert-deftest test-github-create-comment-ignores-stale-cached-id ()
  "A cached id that went stale outside lgtm is never deleted.

The user submitted R1 on github.com and started a new pending review R5."
  (let* ((file (test-github--file-ref "a.el"))
         (old (list (test-github--draft "old" file 1 "old draft")))
         (new (test-github--draft "new" file 2 "new comment"))
         (pr-info (test-github--pr-info)))
    (test-github--with-stubs old (lambda (_) "R6")
      (setq server-review-id "R5")
      (should (lgtm-server-id-p (lgtm-github--create-review-comment "me" nil pr-info new)))
      (should (equal deleted '("R5")))
      (should (equal created (list (cons new old))))
      (should (equal (lgtm-github--pr-info-review-id pr-info) "R6"))
      (should (null warnings)))))

(ert-deftest test-github-create-comment-stale-id-safety-checks-still-abort ()
  "With a stale cached id, an unparsed draft still aborts before any delete."
  (let* ((file (test-github--file-ref "a.el"))
         (pending (make-lgtm-github--pending-review-comments
                   :comments (list (test-github--draft "old" file 1 "old draft"))
                   :unparsed (list '((id . "PRRC_x") (body . "unreadable draft")
                                     (path . "gone.el") (startLine . 4) (line . 6) (state . "PENDING")))))
         (new (test-github--draft "new" file 2 "new comment"))
         (pr-info (test-github--pr-info)))
    (test-github--with-stubs pending (lambda (_) "R6")
      (setq server-review-id "R5")
      (should (null (lgtm-github--create-review-comment "me" nil pr-info new)))
      (should (null deleted))
      (should (null created))
      ;; The id of the actual pending review replaces the stale one.
      (should (equal (lgtm-github--pr-info-review-id pr-info) "R5"))
      (should (= 1 (length warnings)))
      (should (eq :error (cadr (car warnings)))))))

;;; Parsing the drafts of the pending review

(defun test-github--file-manager (&rest files)
  "A file manager for the modified FILES."
  (make-lgtm--modified-file-manager :modified-files files))

(defmacro test-github--capturing-warnings (&rest body)
  "Run BODY, collecting displayed warning messages in `warnings'."
  `(let ((warnings nil))
     (cl-letf (((symbol-function 'display-warning)
                (lambda (_type message &rest _) (push message warnings))))
       ,@body)))

(ert-deftest test-github-parse-review-comment-unknown-path-skipped ()
  "A pending comment on a file that is not part of the change is skipped with a warning."
  (let ((fm (test-github--file-manager (test-github--file-ref "a.el"))))
    (test-github--capturing-warnings
     (should (null (lgtm-github--parse-review-comment
                    fm '((id . "PRRC_1") (body . "hi") (path . "unknown.el") (line . 3) (state . "PENDING")))))
     (should (= 1 (length warnings)))
     (should (string-match-p "unknown\\.el" (car warnings))))))

(ert-deftest test-github-parse-review-comment-outdated-skipped ()
  "A pending comment with no line at all (outdated) is skipped with a warning."
  (let ((fm (test-github--file-manager (test-github--file-ref "a.el"))))
    (test-github--capturing-warnings
     (should (null (lgtm-github--parse-review-comment
                    fm '((id . "PRRC_1") (body . "hi") (path . "a.el") (state . "PENDING")))))
     (should (= 1 (length warnings))))))

(ert-deftest test-github-parse-review-comment-single-line ()
  "A single-line comment has no startLine, so it starts and ends on its line."
  (let* ((file (test-github--file-ref "a.el"))
         (fm (test-github--file-manager file)))
    (test-github--capturing-warnings
     (let* ((comment (lgtm-github--parse-review-comment
                      fm '((id . "PRRC_1") (body . "hi") (path . "a.el") (line . 5) (state . "PENDING"))))
            (loc (lgtm--comment-file-location comment)))
       (should loc)
       (should (eq (lgtm-comment-file-location-file-ref loc) file))
       (should (eq (lgtm-comment-file-location-version loc) 'lgtm-file-version-current))
       (should (= (lgtm-comment-file-location-start-line loc) 5))
       (should (= (lgtm-comment-file-location-end-line loc) 5))
       (should (equal (lgtm-comment-content comment) "hi"))
       (should (null warnings))))))

(ert-deftest test-github-get-pending-review-comments-separates-unparsed ()
  "Drafts that cannot be parsed are reported separately instead of as nil."
  (let* ((file (test-github--file-ref "a.el"))
         (fm (test-github--file-manager file))
         (good '((id . "PRRC_1") (body . "good") (path . "a.el") (startLine . 2) (line . 4) (state . "PENDING")))
         (bad '((id . "PRRC_2") (body . "bad") (path . "gone.el") (line . 3) (state . "PENDING"))))
    (test-github--capturing-warnings
     (cl-letf (((symbol-function 'ghub-query) (lambda (&rest _) nil))
               ((symbol-function 'lgtm-github--graphql-select) (lambda (&rest _) (list good bad))))
       (let ((pending (lgtm-github--get-pending-review-comments "me" fm (test-github--pr-info))))
         (should (equal (mapcar #'lgtm-comment-content (lgtm-github--pending-review-comments-comments pending))
                        '("good")))
         (should (equal (lgtm-github--pending-review-comments-unparsed pending) (list bad))))))))

(provide 'test-github-utils)

;;; test-github-utils.el ends here
