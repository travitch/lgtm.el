;; test-comment-index.el -*- lexical-binding: t; -*-

(require 'lgtm-core)

;;; Code:

(defun make-test-location (line)
  "A base-version file location at LINE."
  (vector 'lgtm-comment-location-file-location
          (make-lgtm-comment-file-location :version 'lgtm-file-version-base :start-line line :end-line line)))

;; These are a few location definitions to make specifying tests easier.
;;
;; The test cases specify their inputs without using these to ensure that the location objects are
;; not pointer equal, which helps test that the implementation is not accidentally using pointer
;; equality.
(defconst location1 (make-test-location 1))
(defconst location2 (make-test-location 2))

(defun make-test-comment (id timestamp location &optional parent-id)
  "A published comment with ref ID and backend id \"backend-ID\".
PARENT-ID is the ID of the comment it replies to."
  (make-lgtm-comment :ref (make-lgtm-comment-ref :id id)
                     :backend-id (make-lgtm-server-id :id (concat "backend-" id))
                     :location location
                     :author "author"
                     :created-timestamp timestamp
                     :updated-timestamp timestamp
                     :parent (when parent-id (make-lgtm-server-id :id (concat "backend-" parent-id)))
                     :reply-to-id nil
                     :content (concat "content-" id)
                     :is-published t))

(defun make-test-manager (comments)
  "A comment manager holding COMMENTS."
  (lgtm--comment-manager--create (lgtm--comment-bootstrap-state-comments-by-ref comments (make-hash-table :test #'equal))
                                 (lgtm--comment-threads-empty)
                                 nil))

(defun expect-comment-at (located-threads line thread-num c)
  "Assert that C roots thread THREAD-NUM at LINE in LOCATED-THREADS.
Returns the thread."
  (let* ((entry (seq-find (lambda (e) (equal (aref e 0) (vector 'lgtm--thread-location-line-number line)))
                          located-threads))
         (threads-at-loc (and entry (aref entry 1))))
    (cl-assert threads-at-loc t (format "Expect at least one thread at %s" line))
    (cl-assert (< thread-num (length threads-at-loc)) t (format "Expect there to be at least %d threads" thread-num))
    (let ((thread (seq-elt threads-at-loc thread-num)))
      (cl-assert (equal (lgtm-comment-ref c) (lgtm--comment-thread-value thread)) t "Expected to find target comment")
      thread)))

(defun thread-linearization (threads manager thread)
  "The (depth . ref id) pairs of THREAD, in render order."
  (seq-map (lambda (dc) (cons (aref dc 0) (lgtm-comment-ref-id (lgtm-comment-ref (aref dc 1)))))
           (lgtm-comment-thread-linearize-with-depth threads manager 0 thread)))

(defun thread-root-id (thread)
  "The ref id of the root of THREAD."
  (lgtm-comment-ref-id (lgtm--comment-thread-value thread)))

(ert-deftest test-indexing-empty-comments-list-is-empty ()
  (let* ((threads (lgtm--assemble-comment-trees '()))
         (manager (make-test-manager '())))
    (should (equal '() (lgtm--comment-threads-as-alist threads manager)))
    (should (equal '() (lgtm--comment-threads-to-threads-ordered threads manager)))
    (should (equal 0 (lgtm--comment-threads-comment-count threads)))))

(ert-deftest test-indexing-singleton-list ()
  (let* ((c0 (make-test-comment "ref" 5 location1))
         (manager (make-test-manager (list c0)))
         (threads-index (lgtm--assemble-comment-trees (list c0)))
         (comment-trees-alist (lgtm--comment-threads-as-alist threads-index manager))
         (comment-trees (lgtm--comment-threads-to-threads-ordered threads-index manager)))
    (should (equal (length comment-trees-alist) 1))
    (should (equal (length comment-trees) 1))
    (expect-comment-at comment-trees-alist 1 0 c0)))

(ert-deftest test-index-comments-at-different-locs ()
  (let* ((c1 (make-test-comment "ref-1" 5 location1))
         (c2 (make-test-comment "ref-2" 5 location2))
         (manager (make-test-manager (list c1 c2)))
         (threads-index (lgtm--assemble-comment-trees (list c1 c2)))
         (comment-trees-alist (lgtm--comment-threads-as-alist threads-index manager)))
    (should (equal (length comment-trees-alist) 2))
    (expect-comment-at comment-trees-alist 1 0 c1)
    (expect-comment-at comment-trees-alist 2 0 c2)))

(ert-deftest test-index-two-comments-at-same-loc ()
  (let* ((c1 (make-test-comment "ref-1" 5 location1))
         (c2 (make-test-comment "ref-2" 6 location1))
         (manager (make-test-manager (list c1 c2)))
         (threads-index (lgtm--assemble-comment-trees (list c1 c2)))
         (comment-trees-alist (lgtm--comment-threads-as-alist threads-index manager)))

    (should (equal (length comment-trees-alist) 1))

    ;; c1 should be first in the list because it has a lower timestamp
    (expect-comment-at comment-trees-alist 1 0 c1)
    (expect-comment-at comment-trees-alist 1 1 c2)
    (should-error (expect-comment-at comment-trees-alist 2 0 c1))))

;; Testing what happens when the server returns the comments with the newer timestamp first
(ert-deftest test-index-two-comments-at-same-loc-reversed ()
  (let* ((c1 (make-test-comment "ref-1" 6 location1))
         (c2 (make-test-comment "ref-2" 5 location1))
         (manager (make-test-manager (list c1 c2)))
         (threads-index (lgtm--assemble-comment-trees (list c1 c2)))
         (comment-trees-alist (lgtm--comment-threads-as-alist threads-index manager)))

    (should (equal (length comment-trees-alist) 1))

    ;; c2 should be first in the list because it has a lower timestamp
    (expect-comment-at comment-trees-alist 1 1 c1)
    (expect-comment-at comment-trees-alist 1 0 c2)
    (should-error (expect-comment-at comment-trees-alist 2 0 c1))))

(ert-deftest test-index-two-comment-thread ()
  (let* ((c1 (make-test-comment "ref-1" 5 (make-test-location 1) "ref-2"))
         (c2 (make-test-comment "ref-2" 6 (make-test-location 1)))
         (manager (make-test-manager (list c1 c2)))
         (threads-index (lgtm--assemble-comment-trees (list c1 c2)))
         (comment-trees-alist (lgtm--comment-threads-as-alist threads-index manager)))

    (should (equal (length comment-trees-alist) 1))

    (let ((thread (expect-comment-at comment-trees-alist 1 0 c2)))
      (should (equal (thread-linearization threads-index manager thread)
                     '((0 . "ref-2") (1 . "ref-1")))))))

(ert-deftest test-reply-structure-supercedes-location ()
  ;; The location on c1 is malformed since only the parent matters
  (let* ((c1 (make-test-comment "ref-1" 5 (make-test-location 10) "ref-2"))
         (c2 (make-test-comment "ref-2" 6 location1))
         (manager (make-test-manager (list c1 c2)))
         (threads-index (lgtm--assemble-comment-trees (list c1 c2)))
         (comment-trees-alist (lgtm--comment-threads-as-alist threads-index manager)))

    (should (equal (length comment-trees-alist) 1))
    (let ((thread (expect-comment-at comment-trees-alist 1 0 c2)))
      (should (equal (thread-linearization threads-index manager thread)
                     '((0 . "ref-2") (1 . "ref-1")))))))

(ert-deftest test-insert-comment-at-new-loc ()
  (let* ((c1 (make-test-comment "ref-1" 5 location1))
         (c2 (make-test-comment "ref-2" 5 location2))
         (c3 (make-test-comment "ref-3" 10 (make-test-location 3)))
         (manager (make-test-manager (list c1 c2 c3)))
         (threads-index (lgtm--comment-threads-add-comment (lgtm--assemble-comment-trees (list c1 c2)) c3))
         (comment-trees-alist (lgtm--comment-threads-as-alist threads-index manager)))
    (should (equal (length comment-trees-alist) 3))
    (expect-comment-at comment-trees-alist 1 0 c1)
    (expect-comment-at comment-trees-alist 2 0 c2)
    (expect-comment-at comment-trees-alist 3 0 c3)))

;; In this test c3 is the earliest comment in the file; it shouldn't matter.
(ert-deftest test-insert-comment-at-new-loc-before-others ()
  (let* ((c1 (make-test-comment "ref-1" 5 location1))
         (c2 (make-test-comment "ref-2" 5 location2))
         (c3 (make-test-comment "ref-3" 10 (make-test-location 0)))
         (manager (make-test-manager (list c1 c2 c3)))
         (threads-index (lgtm--comment-threads-add-comment (lgtm--assemble-comment-trees (list c1 c2)) c3))
         (comment-trees-alist (lgtm--comment-threads-as-alist threads-index manager)))
    (should (equal (length comment-trees-alist) 3))
    (expect-comment-at comment-trees-alist 1 0 c1)
    (expect-comment-at comment-trees-alist 2 0 c2)
    (expect-comment-at comment-trees-alist 0 0 c3)))

;; c3 should come after c1 at location 1
(ert-deftest test-insert-comment-at-existing-loc-after-original ()
  (let* ((c1 (make-test-comment "ref-1" 5 location1))
         (c2 (make-test-comment "ref-2" 5 location2))
         (c3 (make-test-comment "ref-3" 10 location1))
         (manager (make-test-manager (list c1 c2 c3)))
         (threads-index (lgtm--comment-threads-add-comment (lgtm--assemble-comment-trees (list c1 c2)) c3))
         (comment-trees-alist (lgtm--comment-threads-as-alist threads-index manager)))
    (should (equal (length comment-trees-alist) 2))
    (expect-comment-at comment-trees-alist 1 0 c1)
    (expect-comment-at comment-trees-alist 2 0 c2)
    (expect-comment-at comment-trees-alist 1 1 c3)))

;; c3 should come before c1 at location 1
(ert-deftest test-insert-comment-at-existing-loc-before-original ()
  (let* ((c1 (make-test-comment "ref-1" 5 location1))
         (c2 (make-test-comment "ref-2" 5 location2))
         (c3 (make-test-comment "ref-3" 1 location1))
         (manager (make-test-manager (list c1 c2 c3)))
         (threads-index (lgtm--comment-threads-add-comment (lgtm--assemble-comment-trees (list c1 c2)) c3))
         (comment-trees-alist (lgtm--comment-threads-as-alist threads-index manager)))
    (should (equal (length comment-trees-alist) 2))
    (expect-comment-at comment-trees-alist 1 1 c1)
    (expect-comment-at comment-trees-alist 2 0 c2)
    (expect-comment-at comment-trees-alist 1 0 c3)))

(ert-deftest test-insert-comment-in-two-comment-thread-after ()
  (let* ((c1 (make-test-comment "ref-1" 5 (make-test-location 1) "ref-2"))
         (c2 (make-test-comment "ref-2" 6 (make-test-location 1)))
         (c3 (make-test-comment "ref-3" 10 location1 "ref-2"))
         (manager (make-test-manager (list c1 c2 c3)))
         (threads-index (lgtm--comment-threads-add-comment (lgtm--assemble-comment-trees (list c1 c2)) c3))
         (comment-trees-alist (lgtm--comment-threads-as-alist threads-index manager)))

    (should (equal (length comment-trees-alist) 1))

    (let ((thread (expect-comment-at comment-trees-alist 1 0 c2)))
      (should (equal (thread-linearization threads-index manager thread)
                     '((0 . "ref-2") (1 . "ref-1") (1 . "ref-3")))))))

(ert-deftest test-insert-comment-in-two-comment-thread-before ()
  (let* ((c1 (make-test-comment "ref-1" 5 (make-test-location 1) "ref-2"))
         (c2 (make-test-comment "ref-2" 6 (make-test-location 1)))
         (c3 (make-test-comment "ref-3" 1 location1 "ref-2"))
         (manager (make-test-manager (list c1 c2 c3)))
         (threads-index (lgtm--comment-threads-add-comment (lgtm--assemble-comment-trees (list c1 c2)) c3))
         (comment-trees-alist (lgtm--comment-threads-as-alist threads-index manager)))

    (should (equal (length comment-trees-alist) 1))

    (let ((thread (expect-comment-at comment-trees-alist 1 0 c2)))
      (should (equal (thread-linearization threads-index manager thread)
                     '((0 . "ref-2") (1 . "ref-3") (1 . "ref-1")))))))

(defun make-test-selection (version thread)
  "Select the root of THREAD in VERSION."
  (lgtm--selected-comment--create version thread (lgtm--comment-thread-value thread)))

(ert-deftest test-next-comment-no-start-selection ()
  (let* ((c1 (make-test-comment "ref-1" 5 location1))
         (c2 (make-test-comment "ref-2" 5 location2))
         (manager (make-test-manager (list c1 c2)))
         (threads-index (lgtm--assemble-comment-trees (list c1 c2))))

    (let ((next-selection (lgtm--comment-threads-next-thread threads-index manager 'lgtm-file-version-base nil)))
      (should (equal (thread-root-id (lgtm--selected-comment-thread next-selection)) "ref-1")))))

(ert-deftest test-previous-comment-no-start-selection-is-last ()
  (let* ((c1 (make-test-comment "ref-1" 5 location1))
         (c2 (make-test-comment "ref-2" 5 location2))
         (manager (make-test-manager (list c1 c2)))
         (threads-index (lgtm--assemble-comment-trees (list c1 c2))))

    (let ((next-selection (lgtm--comment-threads-previous-thread threads-index manager 'lgtm-file-version-base nil)))
      (should (equal (thread-root-id (lgtm--selected-comment-thread next-selection)) "ref-2")))))

(ert-deftest test-next-comment-with-first-selected ()
  (let* ((c1 (make-test-comment "ref-1" 5 location1))
         (c2 (make-test-comment "ref-2" 5 location2))
         (manager (make-test-manager (list c1 c2)))
         (threads-index (lgtm--assemble-comment-trees (list c1 c2)))
         (comment-trees-alist (lgtm--comment-threads-as-alist threads-index manager))
         (initial-selection (make-test-selection 'lgtm-file-version-base (expect-comment-at comment-trees-alist 1 0 c1))))

    (let ((next-selection (lgtm--comment-threads-next-thread threads-index manager 'lgtm-file-version-base initial-selection)))
      (should (equal (thread-root-id (lgtm--selected-comment-thread next-selection)) "ref-2")))))

(ert-deftest test-next-comment-with-last-selected-is-id ()
  (let* ((c1 (make-test-comment "ref-1" 5 location1))
         (c2 (make-test-comment "ref-2" 5 location2))
         (manager (make-test-manager (list c1 c2)))
         (threads-index (lgtm--assemble-comment-trees (list c1 c2)))
         (comment-trees-alist (lgtm--comment-threads-as-alist threads-index manager))
         (initial-selection (make-test-selection 'lgtm-file-version-base (expect-comment-at comment-trees-alist 2 0 c2))))

    (let ((next-selection (lgtm--comment-threads-next-thread threads-index manager 'lgtm-file-version-base initial-selection)))
      (should (equal (thread-root-id (lgtm--selected-comment-thread next-selection)) "ref-2")))))

(ert-deftest test-next-comment-with-other-buffer ()
  (let* ((c1 (make-test-comment "ref-1" 5 location1))
         (c2 (make-test-comment "ref-2" 5 location2))
         (manager (make-test-manager (list c1 c2)))
         (threads-index (lgtm--assemble-comment-trees (list c1 c2)))
         (comment-trees-alist (lgtm--comment-threads-as-alist threads-index manager))
         (initial-selection (make-test-selection 'lgtm-file-version-base (expect-comment-at comment-trees-alist 2 0 c2))))

    (let ((next-selection (lgtm--comment-threads-next-thread threads-index manager 'lgtm-file-version-current initial-selection)))
      (should (equal (thread-root-id (lgtm--selected-comment-thread next-selection)) "ref-1")))))

;;; State-level operations, through the boundary helpers in `lgtm-core'

(defun make-test-file-ref ()
  "A modified file in a test repository."
  (make-lgtm--modified-file-ref
   :repository-ref (make-lgtm--repository-ref :name "repo" :path "/repo" :base-revision (make-lgtm--git-revision :hash "abc"))
   :modification-type 'lgtm-modification-type-modified
   :base-file-name "file"
   :base-file-hash nil
   :current-file-name "file"
   :current-file-hash nil))

(defun make-test-state (file)
  "A state reviewing FILE whose server assigns ids \"srv-REF\"."
  (let ((config (make-lgtm-configuration
                 :user "me"
                 :create-review-comment-function
                 (lambda (_file-manager c)
                   (make-lgtm-server-id :id (concat "srv-" (lgtm-comment-ref-id (lgtm-comment-ref c))))))))
    (lgtm--except-value (lgtm--set-active-reviewed-file (lgtm--state-initial config (list file)) file))))

(defun make-test-draft (id file line)
  "An unpublished, empty comment ID at LINE of the current version of FILE."
  (make-lgtm-comment :ref (make-lgtm-comment-ref :id id)
                     :location (vector 'lgtm-comment-location-file-location
                                       (make-lgtm-comment-file-location :version 'lgtm-file-version-current
                                                                        :file-ref file :start-line line :end-line line))
                     :author "me" :created-timestamp 1 :updated-timestamp 1
                     :content "" :is-published nil))

(ert-deftest test-state-complete-comment-then-select ()
  (let* ((file (make-test-file-ref))
         (state1 (lgtm--except-value (lgtm--begin-comment-creation (make-test-state file) (make-test-draft "new" file 3))))
         (state2 (aref (lgtm--except-value (lgtm-complete-comment-with-content state1 "hello")) 0))
         (state3 (lgtm-select-next-thread state2 'lgtm-file-version-current))
         (selection (lgtm--modified-file-state-selected-comment (lgtm--file-state state3 file))))
    (should (null (lgtm--state-comment-being-edited state2)))
    (should (equal "hello" (lgtm-comment-content (lgtm--comment-manager-get (lgtm--state-comment-manager state2)
                                                                            (make-lgtm-comment-ref :id "new")))))
    (should (equal 1 (lgtm--modified-file-manager-modified-file-comment-count state2 file)))
    (should (equal (make-lgtm-comment-ref :id "new") (lgtm--selected-comment-comment selection)))
    (should (null (lgtm--modified-file-state-selected-comment (lgtm--file-state (lgtm--clear-selection state3) file))))))

(ert-deftest test-state-empty-comment-is-rejected ()
  (let* ((file (make-test-file-ref))
         (state1 (lgtm--except-value (lgtm--begin-comment-creation (make-test-state file) (make-test-draft "new" file 3)))))
    (should-error (lgtm--except-value (lgtm-complete-comment-with-content state1 "")) :type 'user-error)
    (should (null (lgtm--state-comment-being-edited
                   (lgtm--except-value (lgtm-cancel-comment-creation state1)))))))

(ert-deftest test-state-begin-comment-creation-rejects ()
  (let* ((file (make-test-file-ref))
         (state1 (lgtm--except-value (lgtm--begin-comment-creation (make-test-state file) (make-test-draft "new" file 3))))
         (state2 (aref (lgtm--except-value (lgtm-complete-comment-with-content state1 "hello")) 0))
         (reply-to (lambda (sid)
                     (let ((c (make-test-draft "reply" file 3)))
                       (make-lgtm-comment :ref (lgtm-comment-ref c) :location (lgtm-comment-location c)
                                          :author "me" :created-timestamp 2 :updated-timestamp 2
                                          :parent (make-lgtm-server-id :id sid)
                                          :content "" :is-published nil))))
         (other-file (make-lgtm--modified-file-ref
                      :repository-ref (lgtm--modified-file-ref-repository-ref file)
                      :modification-type 'lgtm-modification-type-modified
                      :base-file-name "other" :current-file-name "other")))
    ;; The ref is already in the file's threads
    (should-error (lgtm--except-value (lgtm--begin-comment-creation state2 (make-test-draft "new" file 5)))
                  :type 'user-error)
    ;; The parent is not a comment the threads hold
    (should-error (lgtm--except-value (lgtm--begin-comment-creation state2 (funcall reply-to "srv-missing")))
                  :type 'user-error)
    ;; The file is not part of the review
    (should-error (lgtm--except-value (lgtm--begin-comment-creation state2 (make-test-draft "x" other-file 1)))
                  :type 'user-error)
    ;; A reply to a registered comment is accepted
    (should (lgtm--state-comment-being-edited
             (lgtm--except-value (lgtm--begin-comment-creation state2 (funcall reply-to "srv-new")))))))

(provide 'test-comment-index)

;;; test-comment-index.el ends here
