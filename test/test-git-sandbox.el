;; test-git-sandbox.el -*- lexical-binding: t; -*-
;;
;; Tests for running git, in a sandbox and without one.  Those that need a
;; sandbox are skipped if none works on this machine.

(require 'ert)
(require 'cl-lib)
(require 'lgtm-core)
(require 'lgtm-git)

;;; Code:

(defun test-git-sandbox--git (dir &rest args)
  "Run git with ARGS in DIR, without a sandbox."
  (let ((default-directory dir))
    (unless (zerop (apply #'call-process "git" nil nil nil
                          "-c" "user.name=lgtm-test" "-c" "user.email=lgtm-test@example.com"
                          "-c" "commit.gpgsign=false" "-c" "init.defaultBranch=main"
                          args))
      (error "Command failed: git %S" args))))

(defun test-git-sandbox--write (dir name contents)
  "Write CONTENTS to the file NAME in DIR."
  (let ((coding-system-for-write 'utf-8-unix))
    (write-region contents nil (expand-file-name name dir) nil 'silent)))

(defmacro test-git-sandbox--with-repo (repo &rest body)
  "Bind REPO to a new repository with two commits, and run BODY in it."
  (declare (indent 1))
  `(let* ((,repo (file-name-as-directory
                  (file-truename (make-temp-file "lgtm-test-repo" t))))
          (default-directory ,repo))
     (unwind-protect
         (progn
           (test-git-sandbox--git ,repo "init" "-q")
           (test-git-sandbox--write ,repo "a.txt" "one\n")
           (test-git-sandbox--write ,repo "old name.txt" "1\n2\n3\n4\n5\n")
           (test-git-sandbox--write ,repo "gone.txt" "gone\n")
           (test-git-sandbox--git ,repo "add" ".")
           (test-git-sandbox--git ,repo "commit" "-q" "-m" "one")
           (test-git-sandbox--write ,repo "a.txt" "één\n")
           (test-git-sandbox--write ,repo "é b.txt" "new\n")
           (test-git-sandbox--git ,repo "mv" "old name.txt" "new name.txt")
           (test-git-sandbox--git ,repo "rm" "-q" "gone.txt")
           (test-git-sandbox--git ,repo "add" ".")
           (test-git-sandbox--git ,repo "commit" "-q" "-m" "two")
           ,@body)
       (delete-directory ,repo t))))

(defvar test-git-sandbox--works 'unknown
  "Whether there is a sandbox that works.")

(defun test-git-sandbox--works-p ()
  "Return non-nil if there is a sandbox that works."
  (when (eq test-git-sandbox--works 'unknown)
    (setq test-git-sandbox--works
          (ignore-errors
            (and (not (eq 'none (quicksand-current-backend)))
                 (eql 0 (car (quicksand-run-sync
                              'lgtm-git-checkout
                              (list (executable-find "true")))))))))
  test-git-sandbox--works)

(defun test-git-sandbox--summary (repo)
  "Return the changes of the last commit of REPO, sorted by name."
  (sort (mapcar (lambda (file)
                  (list (lgtm--modified-file-ref-modification-type file)
                        (lgtm--modified-file-ref-base-file-name file)
                        (lgtm--modified-file-ref-current-file-name file)
                        (and (lgtm--modified-file-ref-base-file-hash file) t)
                        (and (lgtm--modified-file-ref-current-file-hash file) t)))
                (lgtm--compute-repository-modified-files
                 (make-lgtm-repository
                  :base-revision (lgtm--git-revision--create "HEAD~1")
                  :path repo :name "repo" :commits nil)))
        :key #'cadr))

(defconst test-git-sandbox--expected
  '((lgtm-modification-type-modified "a.txt" "a.txt" t t)
    (lgtm-modification-type-deleted "gone.txt" "gone.txt" t nil)
    (lgtm-modification-type-renamed "old name.txt" "new name.txt" t t)
    (lgtm-modification-type-added "é b.txt" "é b.txt" nil t)))

;;; Parsing

(ert-deftest test-git-raw-diff-parsing ()
  (let ((a (make-string 40 ?a)) (b (make-string 40 ?b)) (zero (make-string 40 ?0)))
    (should-not (lgtm--parse-git-raw-diff ""))
    (should (equal (lgtm--parse-git-raw-diff
                    (concat ":100644 100644 " a " " b " M\0x y\nz\0"
                            ":000000 100644 " zero " " b " A\0:new\0"
                            ":100644 100644 " a " " b " R090\0from\0to\0"))
                   `((lgtm-modification-type-modified ,a ,b "x y\nz" "x y\nz")
                     (lgtm-modification-type-added nil ,b ":new" ":new")
                     (lgtm-modification-type-renamed ,a ,b "from" "to"))))
    (should-error (lgtm--parse-git-raw-diff "M\0x\0"))))

;;; Running git

(ert-deftest test-git-unconfined ()
  (let ((lgtm-sandbox-mode nil))
    (test-git-sandbox--with-repo repo
      (should (equal (test-git-sandbox--summary repo) test-git-sandbox--expected))
      (should (equal (lgtm--git-file-contents "HEAD" "a.txt") "één\n"))
      (should (equal (lgtm--git '("hash-object" "--stdin") :input "x")
                     (lgtm--git '("hash-object" "--stdin") :input "x")))
      (should-error (lgtm--git '("show" "nonsense"))))))

(ert-deftest test-git-sandboxed ()
  (skip-unless (test-git-sandbox--works-p))
  (test-git-sandbox--with-repo repo
    (should (equal (test-git-sandbox--summary repo) test-git-sandbox--expected))
    (should (equal (lgtm--git-file-contents "HEAD" "a.txt") "één\n"))
    (should-error (lgtm--git '("show" "nonsense")))
    (dolist (file (lgtm--compute-repository-modified-files
                   (make-lgtm-repository
                    :base-revision (lgtm--git-revision--create "HEAD~1")
                    :path repo :name "repo" :commits nil)))
      (should (stringp (lgtm--format-modified-file-diff file))))))

(ert-deftest test-git-sandboxed-worktree ()
  (skip-unless (test-git-sandbox--works-p))
  (test-git-sandbox--with-repo repo
    (let ((worktree (make-temp-file "lgtm-test-worktree" t)))
      (unwind-protect
          (progn
            (test-git-sandbox--git repo "worktree" "add" "-q" "--detach" worktree "HEAD~1")
            (let ((default-directory worktree))
              (should (equal (lgtm--git-file-contents "HEAD" "a.txt") "one\n"))))
        (delete-directory worktree t)))))

(ert-deftest test-git-sandbox-is-not-set-by-files ()
  (let ((quicksand-backend 'bwrap))
    (with-temp-buffer
      (setq-local lgtm-sandbox-mode nil)
      (should (lgtm-git--sandboxed-p)))
    (should (risky-local-variable-p 'lgtm-sandbox-mode))))

(ert-deftest test-git-does-not-fall-back ()
  "If the sandbox does not work, git does not run, and the error says why."
  (test-git-sandbox--with-repo repo
    (cl-letf (((symbol-function 'quicksand-run-sync)
               (lambda (&rest _) (error "No bwrap here"))))
      (let ((quicksand-backend 'bwrap))
        (should (string-match-p
                 "No bwrap here.*lgtm-sandbox-mode"
                 (error-message-string (should-error (lgtm--git '("log"))))))))))

(ert-deftest test-git-sandbox-confines ()
  "What git starts cannot see the home directory, use the network or write."
  (skip-unless (test-git-sandbox--works-p))
  (test-git-sandbox--with-repo repo
    (cl-flet ((sh (script &rest keys)
                (apply #'lgtm--git (list "-c" (concat "alias.x=!" script) "x") keys)))
      ;; There are no subprocesses at all when reading.
      (should-error (sh "true"))
      (should (equal "no\n" (sh (format "test -e %s/.gitconfig -o -e %s/.ssh && echo yes || echo no"
                                        (expand-file-name "~") (expand-file-name "~"))
                                :profile 'lgtm-git-checkout :write t)))
      ;; Only the loopback interface.
      (when (eq system-type 'gnu/linux)
        (should (equal "1\n" (sh "grep -c : /proc/net/dev"
                                 :profile 'lgtm-git-checkout :write t))))
      ;; It may be able to write to a private directory of that name.
      (ignore-errors
        (sh (format "touch %s" (expand-file-name "../lgtm-escaped" repo))
            :profile 'lgtm-git-checkout :write t))
      (should-not (file-exists-p (expand-file-name "../lgtm-escaped" repo))))))

;;; Hostile repositories

(ert-deftest test-git-hostile-config ()
  "Commands in the configuration of a repository do not run."
  (dolist (sandboxed '(nil t))
    (when (or (not sandboxed) (test-git-sandbox--works-p))
      (let ((lgtm-sandbox-mode sandboxed))
        (test-git-sandbox--with-repo repo
          (let ((command (format "touch %spwned; false" repo)))
            (test-git-sandbox--git repo "config" "core.fsmonitor" command)
            (test-git-sandbox--git repo "config" "diff.external" command)
            (test-git-sandbox--git repo "config" "diff.x.textconv" command)
            (test-git-sandbox--write repo ".git/info/attributes" "*.txt diff=x\n"))
          (dolist (file (lgtm--compute-repository-modified-files
                         (make-lgtm-repository
                          :base-revision (lgtm--git-revision--create "HEAD~1")
                          :path repo :name "repo" :commits nil)))
            (lgtm--format-modified-file-diff file))
          (lgtm--git-file-contents "HEAD" "a.txt")
          (should-not (file-exists-p (expand-file-name "pwned" repo))))))))

(ert-deftest test-git-clean ()
  "Cleaning a clone removes what makes git run commands."
  (skip-unless (test-git-sandbox--works-p))
  (test-git-sandbox--with-repo repo
    (let ((victim (make-temp-file "lgtm-victim" nil nil "mine")))
      (unwind-protect
          (progn
            (test-git-sandbox--git repo "config" "core.fsmonitor"
                                   (format "touch %spwned; false" repo))
            (make-directory (expand-file-name ".git/hooks" repo) t)
            (test-git-sandbox--write repo ".git/hooks/post-checkout" "#!/bin/sh\n")
            (make-symbolic-link victim (expand-file-name ".git/config.worktree" repo))
            (lgtm-git--clean (directory-file-name repo) "https://example.com/a/b")
            (test-git-sandbox--git repo "status")
            (should-not (file-exists-p (expand-file-name "pwned" repo)))
            (should-not (file-exists-p (expand-file-name ".git/hooks" repo)))
            (should-not (file-symlink-p (expand-file-name ".git/config.worktree" repo)))
            (should (equal "mine" (with-temp-buffer (insert-file-contents victim)
                                                    (buffer-string))))
            ;; A repository in the repository.
            (make-directory (expand-file-name "sub/.git" repo) t)
            (should-error (lgtm-git--clean (directory-file-name repo)
                                           "https://example.com/a/b")))
        (delete-file victim)))))

;;; Credentials

(ert-deftest test-git-credential-config ()
  (let* ((config (make-temp-file "lgtm-gitconfig"))
         (process-environment
          (append (list (concat "GIT_CONFIG_GLOBAL=" config) "GIT_CONFIG_NOSYSTEM=1")
                  process-environment)))
    (unwind-protect
        (progn
          (should-not (lgtm-git--credential-config "https://example.com/a/b"))
          (write-region "[credential]\n\thelper = \"!f() { echo username=u; echo password=p=1; }; f\"\n"
                        nil config nil 'silent)
          (should (equal (lgtm-git--credential-config "https://example.com/a/b")
                         `(("http.https://example.com/.extraHeader"
                            . ,(concat "Authorization: Basic "
                                       (base64-encode-string "u:p=1")))))))
      (delete-file config))))

(ert-deftest test-git-clone-uses-credential-only-if-needed ()
  (let ((dir (make-temp-file "lgtm-clone" t))
        (quicksand-backend 'bwrap)
        (private nil) (calls nil))
    (unwind-protect
        (cl-letf (((symbol-function 'lgtm-git--credential-config)
                   (lambda (_) '(("secret" . "s"))))
                  ((symbol-function 'lgtm-git--clean) #'ignore)
                  ((symbol-function 'lgtm--git)
                   (cl-function
                    (lambda (args &key config &allow-other-keys)
                      (push (cons (car args) (and (assoc "secret" config) t)) calls)
                      (when (and private (equal "clone" (car args)) (not config))
                        (error "fatal: could not read Username for 'https://x'"))
                      ""))))
          (lgtm-git-clone "https://example.com/a/b" dir "pull/1/head" "base")
          (should (equal (reverse calls) '(("clone") ("fetch") ("grep") ("switch"))))
          (setq private t calls nil)
          (lgtm-git-clone "https://example.com/a/b" dir "pull/1/head" "base")
          ;; Checking out does not need it without Git LFS.
          (should (equal (reverse calls)
                         '(("clone") ("clone" . t) ("fetch" . t) ("grep") ("switch"))))
          (should-error (lgtm-git-clone "--upload-pack=x" dir "r" "b"))
          (should-error (lgtm-git-clone "https://u@example.com/a" dir "r" "b")))
      (delete-directory dir t))))

;;; Git LFS

(ert-deftest test-git-lfs-contents ()
  "Pointers are replaced by what they stand for, if that is genuine."
  (let ((lgtm-sandbox-mode (and (test-git-sandbox--works-p) t))
        (hash (secure-hash 'sha256 "contents\n")))
    (test-git-sandbox--with-repo repo
      (should-not (lgtm-git--lfs-p "HEAD"))
      (let* ((pointer (format "version https://git-lfs.github.com/spec/v1\noid sha256:%s\nsize 9\n" hash))
             (dir (format ".git/lfs/objects/%s/%s/" (substring hash 0 2) (substring hash 2 4)))
             (object (concat dir hash)))
        (test-git-sandbox--write repo "big.bin" pointer)
        (make-directory (expand-file-name "sub" repo))
        (test-git-sandbox--write repo "sub/.gitattributes" "*.bin filter=lfs\n")
        ;; Whatever the user's filters are.
        (test-git-sandbox--git repo "-c" "filter.lfs.process=" "-c" "filter.lfs.clean=cat"
                               "-c" "filter.lfs.required=false" "add" ".")
        (test-git-sandbox--git repo "commit" "-q" "-m" "three")
        (should (lgtm-git--lfs-p "HEAD"))
        (should (equal pointer (lgtm--git-file-contents "HEAD" "big.bin")))
        (make-directory (expand-file-name dir repo) t)
        (test-git-sandbox--write repo object "contents\n")
        (should (equal "contents\n" (lgtm--git-file-contents "HEAD" "big.bin")))
        (test-git-sandbox--write repo object "forged\n")
        (should (equal pointer (lgtm--git-file-contents "HEAD" "big.bin")))))))

;;; The relay

(defmacro test-git-sandbox--with-server (port received &rest body)
  "Run BODY with a server on PORT of this machine.
It greets with \"hello\", and adds what it gets to the string RECEIVED."
  (declare (indent 2))
  `(let* ((,received "")
          (server (make-network-process
                   :name "test server" :server t :family 'ipv4 :host "127.0.0.1"
                   :service t :coding 'binary :noquery t
                   :filter (lambda (_ string)
                             (setq ,received (concat ,received string)))
                   :sentinel (lambda (client event)
                               (when (string-prefix-p "open" event)
                                 (process-send-string client "hello")))))
          (,port (process-contact server :service))
          (process-environment
           (append '("https_proxy" "HTTPS_PROXY" "all_proxy" "ALL_PROXY"
                     "no_proxy" "NO_PROXY")
                   process-environment)))
     (unwind-protect (progn ,@body)
       (delete-process server))))

(defun test-git-sandbox--talk (relay string &optional more)
  "Send STRING to RELAY, and MORE once connected; return the answer.
This waits until the connection ends, or the server's greeting came."
  (let* ((answer "")
         (client (make-network-process
                  :name "test client" :family 'local
                  :service (lgtm-relay-socket relay) :coding 'binary :noquery t
                  :filter (lambda (_ string) (setq answer (concat answer string)))
                  :sentinel #'ignore))
         (end (+ 5 (float-time))))
    (process-send-string client string)
    (while (and (process-live-p client) (< (float-time) end)
                (not (string-suffix-p "hello" answer)))
      (accept-process-output nil 0.02))
    (when (and more (process-live-p client))
      (process-send-string client more)
      (accept-process-output nil 0.1)
      (accept-process-output nil 0.1))
    (delete-process client)
    answer))

(defun test-git-sandbox--connect (name)
  "Return the request to connect to NAME."
  (format "CONNECT %s HTTP/1.1\r\nHost: x\r\n\r\n" name))

(ert-deftest test-git-relay ()
  "The relay connects to its hosts, and refuses all else."
  (test-git-sandbox--with-server port received
    (let* ((name (format "localhost:%d" port))
           (relay (lgtm-relay-start (list name) (quicksand-session-directory))))
      (unwind-protect
          (progn
            (should (equal "HTTP/1.1 200 Connection established\r\n\r\nhello"
                           (test-git-sandbox--talk
                            relay (test-git-sandbox--connect (upcase name)) "data")))
            (should (equal "data" received))
            (should-not (lgtm-relay-problems relay))
            (setq received "")
            (dolist (request (list (test-git-sandbox--connect "example.com:443")
                                   (test-git-sandbox--connect "localhost:1")
                                   (test-git-sandbox--connect (format "127.0.0.1:%d" port))
                                   (test-git-sandbox--connect (format "x\n%s" name))
                                   (test-git-sandbox--connect (concat name " HTTP/1.1\r\nX: "))
                                   (format "GET http://%s/ HTTP/1.1\r\n\r\n" name)
                                   ;; More than a request.
                                   (concat (test-git-sandbox--connect name) "x")))
              (let ((answer (test-git-sandbox--talk relay request)))
                (if (string-search "X: " request)
                    ;; Only the first line counts, and that is allowed.
                    (should (string-prefix-p "HTTP/1.1 200 " answer))
                  (should (string-prefix-p "HTTP/1.1 40" answer)))))
            (should (equal "" (test-git-sandbox--talk relay (make-string 20000 ?x))))
            (should (equal "" received))
            (should (member "the sandbox refused a connection to \"example.com:443\""
                            (lgtm-relay-problems relay))))
        (lgtm-relay-stop relay))
      (should-not (file-exists-p (lgtm-relay-directory relay))))))

(ert-deftest test-git-relay-failure ()
  "The relay says so if there is no such host, or nothing listens there."
  (test-git-sandbox--with-server port _received
    (delete-process server)
    (dolist (name (list (format "localhost:%d" port) "nonexistent.invalid:443"))
      (let ((relay (lgtm-relay-start (list name) (quicksand-session-directory))))
        (unwind-protect
            (progn
              (should (string-prefix-p "HTTP/1.1 502 "
                                       (test-git-sandbox--talk
                                        relay (test-git-sandbox--connect name))))
              (should (string-search name (car (lgtm-relay-problems relay)))))
          (lgtm-relay-stop relay))))))

(ert-deftest test-git-relay-by-proxy ()
  "The relay uses the user's proxy, which the client cannot talk to itself."
  (dolist (agrees '(t nil))
    (test-git-sandbox--with-server port received
      (set-process-sentinel server #'ignore)
      (set-process-filter
       server (lambda (client string)
                (setq received (concat received string))
                (when (string-suffix-p "\r\n\r\n" received)
                  (process-send-string
                   client (if agrees "HTTP/1.1 200 OK\r\nX: y\r\n\r\nhello"
                            "HTTP/1.1 407 No\r\nX: y\r\n\r\n")))))
      (let ((relay (lgtm-relay-start '("host.invalid:443") (quicksand-session-directory)))
            (process-environment
             (cons (format "https_proxy=http://u:p%%40@localhost:%d" port)
                   process-environment)))
        (unwind-protect
            (let ((answer (test-git-sandbox--talk
                           relay (test-git-sandbox--connect "host.invalid:443") "more")))
              (should (string-prefix-p
                       (concat "CONNECT host.invalid:443 HTTP/1.1\r\nHost: host.invalid:443\r\n"
                               "Proxy-Authorization: Basic "
                               (base64-encode-string "u:p@") "\r\n\r\n")
                       received))
              (should (eq agrees (string-suffix-p "more" received)))
              (should (string-prefix-p (if agrees "HTTP/1.1 200 " "HTTP/1.1 502 ")
                                       answer))
              (should (eq agrees (string-suffix-p "hello" answer))))
          (lgtm-relay-stop relay))))))

(ert-deftest test-git-relay-proxy-exceptions ()
  (let ((process-environment
         (append '("https_proxy=proxy.example:3128" "no_proxy=a.example, .b.example"
                   "HTTPS_PROXY" "all_proxy" "ALL_PROXY")
                 process-environment)))
    (should (equal '("proxy.example" 3128 nil) (lgtm-relay--proxy "github.com")))
    (should (lgtm-relay--proxy "xa.example"))
    (should-not (lgtm-relay--proxy "a.example"))
    (should-not (lgtm-relay--proxy "x.b.example"))
    (setenv "https_proxy" "socks5://proxy.example")
    (should-error (lgtm-relay--proxy "github.com"))))

(ert-deftest test-git-hosts ()
  (let ((lgtm-git-lfs-hosts '("files.example")))
    (should (equal '("github.com:443") (lgtm-git--hosts "https://github.com/a/b")))
    (should (equal '("x.example:8443" "files.example:443")
                   (lgtm-git--hosts "https://x.example:8443/a/b" t)))
    (should-error (lgtm-git--hosts "http://github.com/a/b"))))

(ert-deftest test-git-sandbox-relayed ()
  "Git in the sandbox reaches the hosts it is given, and no others."
  (skip-unless (test-git-sandbox--works-p))
  (test-git-sandbox--with-repo repo
    (test-git-sandbox--with-server port received
      (let ((hosts (list (format "localhost:%d" port))))
        (cl-flet ((git (&rest args)
                    (lgtm--git args :profile 'lgtm-git-network :write t
                               :hosts hosts :input "input")))
          ;; Input, output and exit status are git's.
          (should (equal "input" (git "-c" "alias.x=!cat" "x")))
          (should (string-search "(7)" (error-message-string
                                        (should-error (git "-c" "alias.x=!exit 7" "x")))))
          ;; The server is not one for TLS, but git's first message arrives.
          (should-error (git "ls-remote" (format "https://localhost:%d/" port)))
          (should (string-prefix-p "\x16\x03" received))
          (setq received "")
          (should (string-search
                   "refused a connection to \"example.com:443\""
                   (error-message-string
                    (should-error (git "ls-remote" "https://example.com/")))))
          ;; Going around the relay.
          (when (eq system-type 'gnu/linux)
            (should-error (git "-c" (format "alias.x=!https_proxy= git ls-remote https://localhost:%d/" port)
                               "x"))
            (should (equal "" received))))
        ;; The profile is of no use without hosts.
        (should-error (lgtm--git '("version") :profile 'lgtm-git-network :write t))))))

(provide 'test-git-sandbox)

;;; test-git-sandbox.el ends here
