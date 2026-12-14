;;;; Prelude: runtime support for the extracted model

(define-error 'lgtm-unreachable "lgtm: unreachable code reached")

;;; Hash tables
;;
;; Hash tables are never mutated once built.  The order `maphash' visits
;; them in is the order their keys were last put, which is what makes
;; `lgtm--hash-map-to-list' agree with the model.  No table ever sees
;; `remhash', so that order is never disturbed.

(defconst lgtm--hash-map-absent (make-symbol "lgtm--hash-map-absent")
  "Sentinel for keys a hash table does not bind.
Uninterned, so it cannot be `eq' to any value stored in a table.")

(defun lgtm--hash-map-insert (m key value)
  "Return a copy of the hash table M with KEY bound to VALUE.
The binding for KEY comes last in the copy's order: when M already binds
KEY, the copy is rebuilt without that binding before KEY is put."
  (if (eq (gethash key m lgtm--hash-map-absent) lgtm--hash-map-absent)
      (let ((res (copy-hash-table m)))
        (puthash key value res)
        res)
    (let ((res (make-hash-table :test (hash-table-test m)
                                :size (hash-table-count m))))
      (maphash (lambda (k v)
                 (unless (funcall (hash-table-test m) k key)
                   (puthash k v res)))
               m)
      (puthash key value res)
      res)))

(defun lgtm--hash-map-get (m key)
  "Return the value the hash table M binds KEY to, or nil.
Only used where a bound value is never nil."
  (gethash key m))

(defun lgtm--hash-map-get-boxed (m key)
  "Return (list V) where the hash table M binds KEY to V, or nil."
  (let ((v (gethash key m lgtm--hash-map-absent)))
    (if (eq v lgtm--hash-map-absent) nil (list v))))

(defun lgtm--hash-map-map (m func)
  "Return a copy of the hash table M with each value replaced.
The value bound to each key K is replaced by what FUNC returns when called
with K and that value.  The copy keeps M's order."
  (let ((res (copy-hash-table m)))
    (maphash (lambda (k v) (puthash k (funcall func k v) res)) m)
    res))

(defun lgtm--hash-map-to-list (m)
  "Return the bindings of the hash table M as a list of vectors [K V].
The most recently put binding comes first."
  (let ((res nil))
    (maphash (lambda (k v) (setq res (cons (vector k v) res))) m)
    res))

;;; Lists

(defun lgtm--list-index (lst i)
  "Return (list X) where X is the element of LST at index I, or nil.
A negative I, or one past the end of LST, gives nil."
  (if (or (< i 0) (>= i (length lst)))
      nil
    (list (nth i lst))))

(defun lgtm--array-index (arr i)
  "Return (list X) where X is the element of the vector ARR at index I, or nil.
A negative I, or one past the end of ARR, gives nil."
  (if (or (< i 0) (>= i (length arr)))
      nil
    (list (aref arr i))))

(defun lgtm--list-find-idx (lst p)
  "Return the index of the first element of LST satisfying P, or nil.
P is not called on the elements after that one."
  (let ((idx 0)
        (found nil))
    (while (and lst (not found))
      (if (funcall p (car lst))
          (setq found t)
        (setq idx (1+ idx))
        (setq lst (cdr lst))))
    (if found idx nil)))

;;; Paths

(defun lgtm--file-path-file-name (s)
  "Return the final component of the POSIX path S, or nil.
That is the part of S after its last \"/\" (all of S if it has none), and
nil when that part is \"\", \".\" or \"..\".  Only \"/\" separates, on every
platform, and no file name handler is consulted, unlike
`file-name-nondirectory'."
  (let ((i (length s)))
    (while (and (> i 0) (/= (aref s (1- i)) ?/))
      (setq i (1- i)))
    (let ((name (substring s i)))
      (if (member name '("" "." "..")) nil name))))

;;; Sorting
;;
;; An exact port of Lean's `List.mergeSort': the list is split after its
;; first (N+1)/2 elements, and a merge takes from the left list whenever LE
;; holds of the two heads.  With a comparator that is not a total preorder
;; the result depends on the algorithm, so `sort' would not do.

(defun lgtm--merge (xs ys le)
  "Merge the lists XS and YS, taking from XS when LE holds of the two heads."
  (let ((acc nil))
    (while (and xs ys)
      (if (funcall le (car xs) (car ys))
          (progn (setq acc (cons (car xs) acc))
                 (setq xs (cdr xs)))
        (setq acc (cons (car ys) acc))
        (setq ys (cdr ys))))
    (nconc (nreverse acc) (or xs ys))))

(defun lgtm--merge-sort (lst le)
  "Sort LST stably with the comparison LE, as Lean's `List.mergeSort' does.
LST is not modified."
  (if (null (cdr lst))
      (copy-sequence lst)
    (let ((k (/ (1+ (length lst)) 2)))
      (lgtm--merge (lgtm--merge-sort (seq-take lst k) le)
                   (lgtm--merge-sort (nthcdr k lst) le)
                   le))))

(defun lgtm--sort-on (lst key cmp)
  "Sort LST stably by the keys KEY gives its elements.
Keys are compared with CMP, a three-way comparator."
  (let ((pairs (mapcar (lambda (x) (cons x (funcall key x))) lst)))
    (mapcar #'car
            (lgtm--merge-sort pairs
                              (lambda (p q)
                                (<= (funcall cmp (cdr p) (cdr q)) 0))))))

(defun lgtm--sort-by (lst le)
  "Sort LST stably with LE, which says whether its first argument goes first."
  (lgtm--merge-sort lst le))

(defun lgtm--sort-by-checked (lst le)
  "Sort LST stably with LE, after calling LE on every pair of its elements.
The model's semantics evaluates every pair, so a comparison reaching
`unreachable' signals even on a pair the sort itself would not ask about."
  (dolist (a lst)
    (dolist (b lst)
      (funcall le a b)))
  (lgtm--sort-by lst le))

;;; Comparisons
;;
;; Three-way comparators returning -1, 0 or 1, mirroring `Value.cmp?'.

(defun lgtm--cmp-int (a b)
  "Compare the integers A and B."
  (cond ((< a b) -1) ((= a b) 0) (t 1)))

(defun lgtm--cmp-string (a b)
  "Compare the strings A and B."
  (cond ((string< a b) -1) ((string= a b) 0) (t 1)))

(defun lgtm--cmp-option (boxed cmp a b)
  "Compare the options A and B, an empty one first.
Held values are compared with CMP.  BOXED says whether a held value V is
represented as (list V) rather than as V."
  (cond ((null a) (if (null b) 0 -1))
        ((null b) 1)
        (boxed (funcall cmp (car a) (car b)))
        (t (funcall cmp a b))))

(defun lgtm--cmp-list (cmp a b)
  "Compare the lists A and B lexicographically, elements with CMP."
  (let ((res 0))
    (while (and (= res 0) (or a b))
      (cond ((null a) (setq res -1))
            ((null b) (setq res 1))
            (t (setq res (funcall cmp (car a) (car b)))
               (setq a (cdr a))
               (setq b (cdr b)))))
    res))

(defun lgtm--cmp-tuple (cmps a b)
  "Compare the vectors A and B lexicographically.
CMPS holds the comparator for each position."
  (let ((res 0)
        (i 0))
    (while (and (= res 0) cmps)
      (setq res (funcall (car cmps) (aref a i) (aref b i)))
      (setq cmps (cdr cmps))
      (setq i (1+ i)))
    res))
