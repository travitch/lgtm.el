;; test-ediff-panes.el -*- lexical-binding: t; -*-
;;
;; Tests that the ediff pane lgtm hides for added/deleted files stays hidden
;; when using ediff commands that would normally re-create it.
;;
;; Batch Emacs never redisplays, so `window-start' is unreliable after
;; scrolling.  Vertical scrolling is therefore checked by recording the calls
;; to `scroll-up'/`scroll-down' rather than by inspecting window positions.

(require 'ert)
(require 'cl-lib)
(require 'ediff)
(require 'lgtm)

;;; Code:

(defun test-ediff-panes--run (modification-type body)
  "Run BODY in the control buffer of an ediff session for MODIFICATION-TYPE.

The base buffer (A) is empty for added files and the current buffer (B) is
empty for deleted files, mirroring what lgtm shows.  BODY is called with the
non-empty buffer."
  (let* ((added (eq modification-type 'lgtm-modification-type-added))
         (base (generate-new-buffer "test-ediff-base"))
         (current (generate-new-buffer "test-ediff-current"))
         (contents (if added current base))
         (ediff-window-setup-function #'ediff-setup-windows-plain)
         (ediff-split-window-function #'split-window-horizontally)
         (review-buffer (lgtm--make-review-buffer
                         (lgtm--state--create
                          nil
                          (lgtm--modified-file-ref--create nil modification-type nil nil nil nil)
                          nil nil nil)
                         (generate-new-buffer-name " *test-lgtm-review*")))
         (window-config (current-window-configuration))
         control)
    (unwind-protect
        (progn
          (with-current-buffer contents
            (dotimes (i 500)
              (insert (format "line %d %s\n" i (make-string 300 ?x))))
            (goto-char (point-min)))
          (cl-letf (((symbol-function #'ediff-set-keys) #'ignore))
            (ediff-buffers base current))
          (setq control (seq-find (lambda (b)
                                    (with-current-buffer b
                                      (and (derived-mode-p 'ediff-mode)
                                           (eq ediff-buffer-A base))))
                                  (buffer-list)))
          (should control)
          ;; This mirrors the setup in `lgtm--initialize-ediff-view'.
          (setf (lgtm--ui-state-control-buffer
                 (lgtm--review-ui (buffer-local-value 'lgtm--review review-buffer)))
                control)
          (lgtm--adopt-buffer review-buffer control)
          (with-current-buffer control
            (lgtm-ediff-mode)
            (add-hook 'ediff-after-setup-windows-hook #'lgtm--hide-empty-ediff-pane nil t)
            (lgtm--hide-empty-ediff-pane)
            (funcall body contents)))
      (when (buffer-live-p control)
        (with-current-buffer control
          (let ((ediff-keep-variants t))
            (ediff-really-quit nil))))
      (mapc (lambda (b) (when (buffer-live-p b) (kill-buffer b)))
            (list base current control review-buffer))
      (set-window-configuration window-config))))

(defun test-ediff-panes--hidden-window ()
  "Return the ediff window variable value that should be hidden.
This must be called with the ediff control buffer current."
  (if (eq (lgtm--modified-file-ref-modification-type
           (lgtm--state-active-reviewed-file
            (lgtm--review-state (lgtm--current-review))))
          'lgtm-modification-type-added)
      ediff-window-A
    ediff-window-B))

(defun test-ediff-panes--visible-window ()
  "Return the ediff window variable value that should remain visible."
  (if (window-live-p ediff-window-A) ediff-window-A ediff-window-B))

(defun test-ediff-panes--vertical-scroll (key arg)
  "Invoke the lgtm vertical scroll for KEY with ARG, returning recorded calls.

Each call is (FUNCTION WINDOW AMOUNT)."
  (let ((calls nil))
    (cl-letf (((symbol-function #'scroll-up)
               (lambda (&optional n) (push (list 'scroll-up (selected-window) n) calls)))
              ((symbol-function #'scroll-down)
               (lambda (&optional n) (push (list 'scroll-down (selected-window) n) calls))))
      (let ((last-command-event key))
        (lgtm-ediff-scroll-vertically arg)))
    (nreverse calls)))

(defun test-ediff-panes--check-vertical-scrolling ()
  "Check vertical scrolling in a one-pane ediff session."
  (let* ((window (test-ediff-panes--visible-window))
         (default (- (/ (window-height window) 2) 1 next-screen-context-lines)))
    (should (equal (test-ediff-panes--vertical-scroll ?v nil)
                   (list (list 'scroll-up window default))))
    (should (equal (test-ediff-panes--vertical-scroll ?\C-v nil)
                   (list (list 'scroll-up window default))))
    (should (equal (test-ediff-panes--vertical-scroll ?V nil)
                   (list (list 'scroll-down window default))))
    (should (equal (test-ediff-panes--vertical-scroll ?\M-v nil)
                   (list (list 'scroll-down window default))))
    (should (equal (test-ediff-panes--vertical-scroll ?v 7)
                   (list (list 'scroll-up window 7))))
    (should (equal (test-ediff-panes--vertical-scroll ?v '-)
                   (list (list 'scroll-up window (/ default 2)))))
    (should-not (window-live-p (test-ediff-panes--hidden-window)))))

(defun test-ediff-panes--check-horizontal-scrolling ()
  "Check horizontal scrolling in a one-pane ediff session."
  (let* ((window (test-ediff-panes--visible-window))
         (default (- (/ (window-width window) 2) 3)))
    (should (= (window-hscroll window) 0))
    (let ((last-command-event ?<))
      (lgtm-ediff-scroll-horizontally))
    (should (= (window-hscroll window) default))
    (let ((last-command-event ?>))
      (lgtm-ediff-scroll-horizontally 5))
    (should (= (window-hscroll window) (- default 5)))
    (should-not (window-live-p (test-ediff-panes--hidden-window)))))

(defun test-ediff-panes--check-all (contents)
  "Run all one-pane checks for a session whose non-empty buffer is CONTENTS."
  (should-not (window-live-p (test-ediff-panes--hidden-window)))
  (should (eq (window-buffer (test-ediff-panes--visible-window)) contents))
  (test-ediff-panes--check-vertical-scrolling)
  (test-ediff-panes--check-horizontal-scrolling)
  ;; `ediff-recenter' rebuilds the window layout; the hook must re-hide the pane.
  (let ((this-command 'ediff-recenter))
    (ediff-recenter))
  (should-not (window-live-p (test-ediff-panes--hidden-window)))
  (should (eq (window-buffer (test-ediff-panes--visible-window)) contents)))

(ert-deftest test-ediff-added-file-pane-stays-hidden ()
  (test-ediff-panes--run 'lgtm-modification-type-added #'test-ediff-panes--check-all))

(ert-deftest test-ediff-deleted-file-pane-stays-hidden ()
  (test-ediff-panes--run 'lgtm-modification-type-deleted #'test-ediff-panes--check-all))

(ert-deftest test-ediff-modified-file-scroll-uses-ediff ()
  "With both panes visible, scrolling defers to the ediff commands."
  (test-ediff-panes--run
   'lgtm-modification-type-modified
   (lambda (_contents)
     (should (window-live-p ediff-window-A))
     (should (window-live-p ediff-window-B))
     (let ((calls nil))
       (cl-letf (((symbol-function #'ediff-scroll-vertically)
                  (lambda (&optional arg) (push (list 'vertical arg) calls)))
                 ((symbol-function #'ediff-scroll-horizontally)
                  (lambda (&optional arg) (push (list 'horizontal arg) calls))))
         (let ((last-command-event ?v))
           (lgtm-ediff-scroll-vertically 3))
         (let ((last-command-event ?<))
           (lgtm-ediff-scroll-horizontally nil)))
       (should (equal (nreverse calls) '((vertical 3) (horizontal nil))))))))

(ert-deftest test-ediff-control-window-uses-ui-state ()
  "The control window comes from the review's UI state, not the window list.

Another buffer that looks like an ediff control buffer is shown and
selected, so scanning `window-list' from the selected window would find it
first."
  (test-ediff-panes--run
   'lgtm-modification-type-modified
   (lambda (_contents)
     (let* ((control (current-buffer))
            (ui-state (lgtm--review-ui (lgtm--current-review)))
            (decoy (generate-new-buffer " *test-other-ediff-control*")))
       (unwind-protect
           (progn
             (with-current-buffer decoy
               (setq-local ediff-control-buffer decoy))
             (let ((decoy-window (split-window ediff-window-A)))
               (set-window-buffer decoy-window decoy)
               (with-selected-window decoy-window
                 (should (eq (window-buffer (lgtm--ediff-control-window ui-state)) control))
                 (with-current-buffer (lgtm--review-root control)
                   (lgtm-jump-to-ediff-control-pane))
                 (should (eq (window-buffer (selected-window)) control)))))
         (kill-buffer decoy))))))

(ert-deftest test-ediff-control-window-without-control-buffer ()
  "Without a live control buffer there is no control window to jump to."
  (should-not (lgtm--ediff-control-window (make-lgtm--ui-state)))
  (let ((dead (generate-new-buffer " *test-dead-control*")))
    (kill-buffer dead)
    (should-not (lgtm--ediff-control-window (make-lgtm--ui-state :control-buffer dead))))
  (let ((review-buffer (lgtm--make-review-buffer
                        nil (generate-new-buffer-name " *test-lgtm-review*"))))
    (unwind-protect
        (with-current-buffer review-buffer
          (should-error (lgtm-jump-to-ediff-control-pane) :type 'user-error))
      (kill-buffer review-buffer))))

(provide 'test-ediff-panes)

;;; test-ediff-panes.el ends here
