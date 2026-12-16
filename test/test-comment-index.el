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

;;; Comment locations at point

(defmacro test-location--in-buffer (&rest body)
  "Run BODY in a buffer of ten lines \"line N\" (indented on even lines).

Transient Mark mode is on, as in interactive sessions (it is off in
batch Emacs)."
  (declare (indent 0))
  `(with-temp-buffer
     (dotimes (i 10)
       (insert (format "%sline %d\n" (if (cl-evenp (1+ i)) "  " "") (1+ i))))
     (let ((transient-mark-mode t))
       ,@body)))

(defun test-location--goto (line column)
  "Move point to LINE (1-based) and COLUMN."
  (goto-char (point-min))
  (forward-line (1- line))
  (move-to-column column))

(defun test-location--at-point ()
  "Return (START-LINE START-COLUMN END-LINE END-COLUMN) of a location at point."
  (let ((loc (lgtm--comment-file-location
              (make-lgtm-comment :location (lgtm-comment-location-at-point
                                            'file 'lgtm-file-version-current)))))
    (should (eq 'lgtm-file-version-current (lgtm-comment-file-location-version loc)))
    (should (eq 'file (lgtm-comment-file-location-file-ref loc)))
    (list (lgtm-comment-file-location-start-line loc)
          (lgtm-comment-file-location-start-column loc)
          (lgtm-comment-file-location-end-line loc)
          (lgtm-comment-file-location-end-column loc))))

(defun test-location--with-region (mark-line mark-column point-line point-column)
  "Activate the region from MARK-LINE/MARK-COLUMN to POINT-LINE/POINT-COLUMN."
  (test-location--goto mark-line mark-column)
  (push-mark (point) t t)
  (test-location--goto point-line point-column)
  (should (use-region-p)))

(ert-deftest test-location-without-mark ()
  "Without a mark, the location is the line at point, without columns."
  (test-location--in-buffer
    (should-not (mark t))
    (test-location--goto 4 3)
    (should (equal (test-location--at-point) '(4 nil 4 nil)))
    (let ((mark-even-if-inactive nil))
      (should (equal (test-location--at-point) '(4 nil 4 nil))))))

(ert-deftest test-location-inactive-mark ()
  "An inactive mark left elsewhere is not used."
  (test-location--in-buffer
    (test-location--goto 1 0)
    (push-mark (point) t nil)
    (should (mark t))
    (should-not (region-active-p))
    (test-location--goto 9 2)
    (should (equal (test-location--at-point) '(9 nil 9 nil)))
    ;; An empty active region is treated the same way.
    (push-mark (point) t t)
    (should (region-active-p))
    (should-not (use-region-p))
    (should (equal (test-location--at-point) '(9 nil 9 nil)))))

(ert-deftest test-location-active-region ()
  "An active region gives its lines and columns, in either direction."
  (test-location--in-buffer
    (test-location--with-region 3 2 5 4)
    (should (equal (test-location--at-point) '(3 2 5 4)))
    (test-location--with-region 5 4 3 2)
    (should (equal (test-location--at-point) '(3 2 5 4)))))

(ert-deftest test-location-region-of-whole-lines ()
  "A region ending at the start of a line ends on the line before."
  (test-location--in-buffer
    ;; Lines 3 to 5 selected with C-SPC and C-n: point is at the start of line 6.
    (test-location--with-region 3 0 6 0)
    (should (equal (test-location--at-point) '(3 0 5 6)))
    (test-location--with-region 6 0 3 0)
    (should (equal (test-location--at-point) '(3 0 5 6)))
    ;; A single whole line.
    (test-location--with-region 4 0 5 0)
    (should (equal (test-location--at-point) '(4 0 4 8)))))

(defun test-location--points (start-line start-column end-line end-column)
  "Return the start and end points of a comment at the given location.

The points are returned as (LINE . COLUMN) pairs."
  (let ((comment (make-lgtm-comment
                  :location (vector 'lgtm-comment-location-file-location
                                    (make-lgtm-comment-file-location
                                     :version 'lgtm-file-version-current
                                     :start-line start-line :start-column start-column
                                     :end-line end-line :end-column end-column)))))
    (mapcar (lambda (pos)
              (save-excursion
                (goto-char pos)
                (cons (line-number-at-pos) (current-column))))
            (list (lgtm--comment-start-point (current-buffer) comment)
                  (lgtm--comment-end-point (current-buffer) comment)))))

(ert-deftest test-location-comment-points ()
  "Comment overlays cover the lines of the location, which are 1-based."
  (test-location--in-buffer
    (should (equal (test-location--points 3 2 5 4) '((3 . 2) (5 . 4))))
    (should (equal (test-location--points 1 0 1 6) '((1 . 0) (1 . 6))))
    ;; Without columns (a comment at point without a region, or from a
    ;; server), the overlay spans from the indentation to the end of line.
    (should (equal (test-location--points 4 nil 4 nil) '((4 . 2) (4 . 8))))
    (should (equal (test-location--points 3 nil 4 nil) '((3 . 0) (4 . 8))))
    ;; A location made at point covers the line it was made on.
    (test-location--goto 6 3)
    (pcase-let ((`(,start-line ,start-column ,end-line ,end-column) (test-location--at-point)))
      (should (equal (test-location--points start-line start-column end-line end-column)
                     '((6 . 2) (6 . 8)))))))

(provide 'test-comment-index)

;;; test-comment-index.el ends here
