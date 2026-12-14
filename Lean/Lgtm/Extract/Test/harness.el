;;; harness.el --- Runner for the extracted-elisp property tests -*- lexical-binding: t; -*-

;;; Commentary:

;; Loaded by `ExtractTest.lean' (run by `lake test') into `emacs -Q --batch',
;; ahead of a byte-compiled extraction and a generated file of checks.  Each
;; check pairs a call into the extracted code with what the Lean interpreter
;; says the call evaluates to: a value, rendered as elisp, or a signal of
;; `lgtm-unreachable'.

;;; Code:

(require 'cl-lib)
(require 'seq)

(defvar lgtm-test--seed nil "The seed the checks were generated from.")
(defvar lgtm-test--passed 0 "Number of checks that passed.")
(defvar lgtm-test--failed 0 "Number of checks that failed.")
(defvar lgtm-test--counts nil "Alist of property name to (PASSED . FAILED).")

(defvar lgtm-test--structs (make-hash-table :test #'eq)
  "Struct type symbol to the list of its slot descriptions.")
(defvar lgtm-test--inds (make-hash-table :test #'eq)
  "Inductive type symbol to an alist of constructor tag to data descriptions.")

(defun lgtm-test--register-struct (name slots)
  "Record that the struct NAME has slots described by SLOTS."
  (puthash name slots lgtm-test--structs))

(defun lgtm-test--register-ind (name ctors)
  "Record that the inductive NAME has the constructors CTORS."
  (puthash name ctors lgtm-test--inds))

(defun lgtm-test--hash-table (pairs)
  "An `equal' hash table holding PAIRS, put in the order given."
  (let ((table (make-hash-table :test #'equal)))
    (dolist (p pairs table)
      (puthash (car p) (cdr p) table))))

(defun lgtm-test--entries (table)
  "The bindings of TABLE as (K . V) in iteration order."
  (let ((res nil))
    (maphash (lambda (k v) (push (cons k v) res)) table)
    (nreverse res)))

(defun lgtm-test--eq-elts (descs a b start)
  "Whether A and B agree from index START on, element I described by DESCS."
  (let ((i start) (ok t))
    (while (and ok descs)
      (setq ok (lgtm-test--eq (car descs) (aref a i) (aref b i)))
      (setq descs (cdr descs) i (1+ i)))
    ok))

(defun lgtm-test--plain-vector-p (x)
  "Whether X is a vector that is not a record."
  (and (vectorp x) (not (recordp x))))

(defun lgtm-test--eq (desc a b)
  "Whether A and B are the same value of the type DESC describes."
  (pcase desc
    ((or 'bool 'int 'string 'opaque) (equal a b))
    ('fn t)
    (`(option ,boxed ,d)
     (cond ((null a) (null b))
           ((null b) nil)
           (boxed (and (consp a) (null (cdr a)) (consp b) (null (cdr b))
                       (lgtm-test--eq d (car a) (car b))))
           (t (lgtm-test--eq d a b))))
    (`(list ,d)
     (and (proper-list-p a) (proper-list-p b) (= (length a) (length b))
          (cl-every (lambda (x y) (lgtm-test--eq d x y)) a b)))
    (`(array ,d)
     (and (lgtm-test--plain-vector-p a) (lgtm-test--plain-vector-p b) (= (length a) (length b))
          (cl-every (lambda (x y) (lgtm-test--eq d x y)) a b)))
    (`(tuple . ,ds)
     (and (lgtm-test--plain-vector-p a) (lgtm-test--plain-vector-p b)
          (= (length a) (length ds)) (= (length b) (length ds))
          (lgtm-test--eq-elts ds a b 0)))
    (`(hashmap ,kd ,vd)
     (and (hash-table-p a) (hash-table-p b)
          (eq (hash-table-test a) 'equal) (eq (hash-table-test b) 'equal)
          (= (hash-table-count a) (hash-table-count b))
          (cl-every (lambda (p q) (and (lgtm-test--eq kd (car p) (car q))
                                       (lgtm-test--eq vd (cdr p) (cdr q))))
                    (lgtm-test--entries a) (lgtm-test--entries b))))
    (`(except ,ed ,od)
     (and (lgtm-test--plain-vector-p a) (lgtm-test--plain-vector-p b)
          (= (length a) 2) (= (length b) 2) (eq (aref a 0) (aref b 0))
          (pcase (aref a 0)
            ('lgtm-except-ok (lgtm-test--eq od (aref a 1) (aref b 1)))
            ('lgtm-except-error (lgtm-test--eq ed (aref a 1) (aref b 1))))))
    (`(struct ,name)
     (let ((slots (gethash name lgtm-test--structs)))
       (and (recordp a) (recordp b) (eq (type-of a) name) (eq (type-of b) name)
            (= (length a) (1+ (length slots))) (= (length b) (1+ (length slots)))
            (lgtm-test--eq-elts slots a b 1))))
    (`(ind ,name)
     (let ((ctors (gethash name lgtm-test--inds)))
       (cond ((and (symbolp a) a)
              (and (eq a b) (assq a ctors) (null (cdr (assq a ctors)))))
             ((lgtm-test--plain-vector-p a)
              (let ((ds (cdr (assq (aref a 0) ctors))))
                (and ds (lgtm-test--plain-vector-p b)
                     (= (length a) (1+ (length ds))) (= (length b) (1+ (length ds)))
                     (eq (aref a 0) (aref b 0))
                     (lgtm-test--eq-elts ds a b 1)))))))
    (_ (error "Unknown type description %S" desc))))

(defun lgtm-test--format (value)
  "Render VALUE for a failure report."
  (let ((print-length 100) (print-level 12))
    (format "%S" value)))

(defun lgtm-test--record (property ok)
  "Count a check of PROPERTY that passed when OK is non-nil."
  (let ((cell (or (assoc property lgtm-test--counts)
                  (car (push (list property 0 0) lgtm-test--counts)))))
    (if ok
        (progn (setq lgtm-test--passed (1+ lgtm-test--passed))
               (setcar (cdr cell) (1+ (cadr cell))))
      (setq lgtm-test--failed (1+ lgtm-test--failed))
      (setcar (cddr cell) (1+ (caddr cell))))))

(defun lgtm-test--report (kind property case name inputs &rest lines)
  "Print a KIND (FAIL or ERROR) report for CASE of NAME in PROPERTY.
INPUTS is the Lean rendering of the arguments; LINES follow."
  (princ (format "%s [seed %s] %s case %d: %s\n  inputs:   %s\n"
                 kind lgtm-test--seed property case name inputs))
  (dolist (l lines) (princ (concat "  " l "\n"))))

(defun lgtm-test--check (property case name inputs expected-thunk actual-thunk eq)
  "Check that ACTUAL-THUNK returns what EXPECTED-THUNK does, under EQ.
PROPERTY, CASE, NAME and INPUTS identify the check in reports."
  (condition-case err
      (let* ((expected (funcall expected-thunk))
             (actual (funcall actual-thunk)))
        (if (funcall eq expected actual)
            (lgtm-test--record property t)
          (lgtm-test--record property nil)
          (lgtm-test--report "FAIL" property case name inputs
                             (concat "expected: " (lgtm-test--format expected))
                             (concat "actual:   " (lgtm-test--format actual)))))
    (error
     (lgtm-test--record property nil)
     (lgtm-test--report "ERROR" property case name inputs
                        (concat "expected a value; signalled: " (lgtm-test--format err))))))

(defun lgtm-test--check-unreachable (property case name inputs actual-thunk)
  "Check that ACTUAL-THUNK signals `lgtm-unreachable'.
PROPERTY, CASE, NAME and INPUTS identify the check in reports."
  (condition-case err
      (let ((actual (funcall actual-thunk)))
        (lgtm-test--record property nil)
        (lgtm-test--report "FAIL" property case name inputs
                           "expected: a signal of lgtm-unreachable"
                           (concat "actual:   " (lgtm-test--format actual))))
    (lgtm-unreachable (ignore err) (lgtm-test--record property t))
    (error
     (lgtm-test--record property nil)
     (lgtm-test--report "ERROR" property case name inputs
                        "expected: a signal of lgtm-unreachable"
                        (concat "signalled: " (lgtm-test--format err))))))

(defun lgtm-test--check-locals (locals)
  "Fail once for each symbol in LOCALS that `special-variable-p' holds of.
A `let' of such a symbol would bind it dynamically."
  (dolist (x locals)
    (let ((special (special-variable-p x)))
      (lgtm-test--record "locals" (not special))
      (when special
        (lgtm-test--report "FAIL" "locals" 0 (symbol-name x) "-"
                           "an extracted local is a special variable")))))

(defun lgtm-test--finish ()
  "Report the totals and exit, non-zero if any check failed."
  (dolist (c (reverse lgtm-test--counts))
    (princ (format "  %-20s %5d passed, %d failed\n" (car c) (cadr c) (caddr c))))
  (princ (format "%d passed, %d failed\n" lgtm-test--passed lgtm-test--failed))
  (kill-emacs (if (> lgtm-test--failed 0) 1 0)))

(provide 'harness)
;;; harness.el ends here
