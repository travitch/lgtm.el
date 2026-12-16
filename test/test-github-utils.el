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

The pending review holds DRAFTS and creating a review calls CREATE-FN with
the list of comments.  BODY can inspect `deleted' (the ids of the deleted
reviews), `created' (the comment lists passed to review creation, in order),
`warnings' (the (MESSAGE LEVEL) pairs that were displayed) and
`messages' (the strings shown with `message')."
  (declare (indent 2))
  `(let ((deleted nil) (created nil) (warnings nil) (messages nil))
     (cl-letf (((symbol-function 'lgtm-github--get-or-create-draft-review)
                (lambda (_user pr-info) (lgtm-github--pr-info-review-id pr-info)))
               ((symbol-function 'lgtm-github--get-pending-review-comments)
                (lambda (&rest _) ,drafts))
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
  "An existing draft without a file cannot be resubmitted, so nothing is deleted."
  (let* ((file (test-github--file-ref "a.el"))
         (old (list (test-github--draft "old" file 1 "old draft")
                    (test-github--draft "orphan" nil 3 "orphaned draft")))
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

(provide 'test-github-utils)

;;; test-github-utils.el ends here
