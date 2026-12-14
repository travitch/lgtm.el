;; test-git-analysis.el -*- lexical-binding: t; -*-
;;
;; This file has tests for git analysis infrastructure functions

(require 'lgtm-core)

;;; Code:

;; Define a few test repository histories as inputs

(defconst lgtm--test-repository1-name "repository1")
(defconst lgtm--test-repository1-path "/repository1")

(defconst lgtm--test-repository1-history
  '(
    ("d73b0a1aaee3da752f4ead53ab7512408ed2bbd5" . "Add more tests")
    ("875c2cb3de236703a6f15424d54ea9cfc11bc8e7" . "Add a test harness")
    ("fdd5f5937463b7f39aeae502248901ec034647d1" . "Split some core functions with minimal dependencies into a separate module")
    ("c59c1bb80d75fbffb51bbfb57124adf19957634f" . "Add comment selection")))

(defconst lgtm--test-repository2-name "repository2")
(defconst lgtm--test-repository2-path "/repository2")

(defconst lgtm--test-repository2-history
  '(
    ("b23450a2084757c25a048df8f597f07b4a49eea6" . "Add a slot to track the currently-selected conversation in each file")
    ("93e7d58699670874f2bd1f55142f7cb20f21af50" . "Use an assertion")
    ("2f97be8b845133ea7622eafc471353cec6ca3e29" . "Start a github adapter")))

(defconst lgtm--test-repository3-name "repository3")

(defconst lgtm--test-repository3-history
  '(
    ("3d6df6942557da544b0ad3638309d2374ee7dd51" . "Fix more comment formatting")
    ("5ecd923587ef01df106fc1e0c019f49d5b7f3820" . "Fix timestamp parsing")
    ("6183cbb6b0006e15d6f8bd557fbc6cefac825099" . "Fetch comments from github")))

(defun lgtm--test-assign (history-index-alist commits)
  "Run the model's commit assignment on HISTORY-INDEX-ALIST and COMMITS."
  (lgtm--assign-commits-to-repository-histories (lgtm--repository-history-index history-index-alist) commits))

(defun lgtm--test-repository (name path base-revision commits)
  "The repository NAME at PATH with BASE-REVISION and changeset COMMITS.
COMMITS are (hash . message) pairs in history order (newest first)."
  (make-lgtm-repository :name name
                        :path path
                        :base-revision (make-lgtm--git-revision :hash base-revision)
                        :commits (seq-map (lambda (c) (vector (make-lgtm--git-revision :hash (car c)) (cdr c))) commits)))

(ert-deftest test-parse-empty-repository-and-commit-list ()
  (let ((repositories (lgtm--except-value (lgtm--test-assign '() '()))))
    (should (equal repositories '()))))

;; These fail the whole call (the old code warned and dropped them)

(ert-deftest test-parse-empty-repository-with-commit-list ()
  (pcase (lgtm--test-assign '() '("6183cbb6b0006e15d6f8bd557fbc6cefac825099"))
    (`[lgtm-except-error ,errors]
     (should (equal (lgtm--repository-errors-commits-without-repository errors) '("6183cbb6b0006e15d6f8bd557fbc6cefac825099")))
     (should (equal (lgtm--repository-errors-repositories-without-commits errors) '())))
    (result (ert-fail (list "Expected an error" result)))))

(ert-deftest test-parse-empty-commit-list-with-repository ()
  (pcase (lgtm--test-assign `((,lgtm--test-repository1-path . ,lgtm--test-repository1-history)) '())
    (`[lgtm-except-error ,errors]
     (should (equal (lgtm--repository-errors-commits-without-repository errors) '()))
     (should (equal (lgtm--repository-errors-repositories-without-commits errors) (list lgtm--test-repository1-path))))
    (result (ert-fail (list "Expected an error" result)))))

(ert-deftest test-one-commit-in-one-repository ()
  (let ((repositories (lgtm--except-value (lgtm--test-assign `((,lgtm--test-repository1-path . ,lgtm--test-repository1-history))
                                                             '("d73b0a1aaee3da752f4ead53ab7512408ed2bbd5"))))
        (expected (lgtm--test-repository lgtm--test-repository1-name lgtm--test-repository1-path
                                         "875c2cb3de236703a6f15424d54ea9cfc11bc8e7"
                                         '(("d73b0a1aaee3da752f4ead53ab7512408ed2bbd5" . "Add more tests")))))
    (should (equal repositories (list expected)))))

(ert-deftest test-two-commits-in-one-repository ()
  (let ((repositories (lgtm--except-value (lgtm--test-assign `((,lgtm--test-repository1-path . ,lgtm--test-repository1-history))
                                                             '("d73b0a1aaee3da752f4ead53ab7512408ed2bbd5" "875c2cb3de236703a6f15424d54ea9cfc11bc8e7"))))
        (expected (lgtm--test-repository lgtm--test-repository1-name lgtm--test-repository1-path
                                         "fdd5f5937463b7f39aeae502248901ec034647d1"
                                         '(("d73b0a1aaee3da752f4ead53ab7512408ed2bbd5" . "Add more tests")
                                           ("875c2cb3de236703a6f15424d54ea9cfc11bc8e7" . "Add a test harness")))))
    (should (equal repositories (list expected)))))

(ert-deftest test-two-commits-in-one-repository-target-order-swapped ()
  (let ((repositories (lgtm--except-value (lgtm--test-assign `((,lgtm--test-repository1-path . ,lgtm--test-repository1-history))
                                                             '("875c2cb3de236703a6f15424d54ea9cfc11bc8e7" "d73b0a1aaee3da752f4ead53ab7512408ed2bbd5"))))
        ;; History order, not the order given
        (expected (lgtm--test-repository lgtm--test-repository1-name lgtm--test-repository1-path
                                         "fdd5f5937463b7f39aeae502248901ec034647d1"
                                         '(("d73b0a1aaee3da752f4ead53ab7512408ed2bbd5" . "Add more tests")
                                           ("875c2cb3de236703a6f15424d54ea9cfc11bc8e7" . "Add a test harness")))))
    (should (equal repositories (list expected)))))


(ert-deftest test-two-commits-in-two-repositories ()
  (let ((repositories (lgtm--except-value (lgtm--test-assign `((,lgtm--test-repository1-path . ,lgtm--test-repository1-history)
                                                               (,lgtm--test-repository2-path . ,lgtm--test-repository2-history))
                                                             '("d73b0a1aaee3da752f4ead53ab7512408ed2bbd5" "b23450a2084757c25a048df8f597f07b4a49eea6"))))
        (expected1 (lgtm--test-repository lgtm--test-repository1-name lgtm--test-repository1-path
                                          "875c2cb3de236703a6f15424d54ea9cfc11bc8e7"
                                          '(("d73b0a1aaee3da752f4ead53ab7512408ed2bbd5" . "Add more tests"))))
        (expected2 (lgtm--test-repository lgtm--test-repository2-name lgtm--test-repository2-path
                                          "93e7d58699670874f2bd1f55142f7cb20f21af50"
                                          '(("b23450a2084757c25a048df8f597f07b4a49eea6" . "Add a slot to track the currently-selected conversation in each file")))))
    (should (equal repositories (list expected1 expected2)))))

(ert-deftest test-two-commits-in-two-repositories-reverse-input ()
  (let ((repositories (lgtm--except-value (lgtm--test-assign `((,lgtm--test-repository2-path . ,lgtm--test-repository2-history)
                                                               (,lgtm--test-repository1-path . ,lgtm--test-repository1-history))
                                                             '("d73b0a1aaee3da752f4ead53ab7512408ed2bbd5" "b23450a2084757c25a048df8f597f07b4a49eea6"))))
        (expected1 (lgtm--test-repository lgtm--test-repository1-name lgtm--test-repository1-path
                                          "875c2cb3de236703a6f15424d54ea9cfc11bc8e7"
                                          '(("d73b0a1aaee3da752f4ead53ab7512408ed2bbd5" . "Add more tests"))))
        (expected2 (lgtm--test-repository lgtm--test-repository2-name lgtm--test-repository2-path
                                          "93e7d58699670874f2bd1f55142f7cb20f21af50"
                                          '(("b23450a2084757c25a048df8f597f07b4a49eea6" . "Add a slot to track the currently-selected conversation in each file")))))
    (should (equal repositories (list expected1 expected2)))))


(provide 'test-git-analysis)

;;; test-git-analysis.el ends here
