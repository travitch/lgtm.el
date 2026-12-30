;;; lgtm-git.el --- Run git in a sandbox for lgtm -*- lexical-binding: t; -*-

;; Copyright (C) 2026 Tristan Ravitch

;; Author: Tristan Ravitch <tristan@ravit.ch>
;; Maintainer: Tristan Ravitch <tristan@ravit.ch>
;; URL: https://github.com/travitch/lgtm.el
;; Keywords: convenience tools, git, code review

;; This file is not part of GNU Emacs.

;; This program is free software; you can redistribute it and/or modify
;; it under the terms of the GNU General Public License as published by
;; the Free Software Foundation, either version 3 of the License, or
;; (at your option) any later version.

;; This program is distributed in the hope that it will be useful,
;; but WITHOUT ANY WARRANTY; without even the implied warranty of
;; MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
;; GNU General Public License for more details.

;; You should have received a copy of the GNU General Public License
;; along with this program.  If not, see <https://www.gnu.org/licenses/>.

;;; Commentary:

;; Changesets are untrusted data, and git processes a lot of it.  So lgtm
;; runs git confined by quicksand, unless `lgtm-sandbox-mode' is off.
;; There are three profiles:
;;
;; - `lgtm-git-read' reads the git directory of a repository, and nothing
;;   else: no working tree, no home directory, no network, no
;;   subprocesses.
;; - `lgtm-git-checkout' also writes to the one directory it is given, and
;;   can start subprocesses.
;; - `lgtm-git-network' can also connect to the host of the repository, by
;;   a relay in Emacs (see lgtm-relay.el), and to nothing else.  It is used
;;   to clone and fetch, and to check out files if they are in Git LFS;
;;   only then, `lgtm-git-lfs-hosts' can be reached, too.
;;
;; None of them sees the user's git configuration.  What is needed from it
;; is passed in: `lgtm-git-clone' asks the user's credential helper, which
;; runs outside of the sandbox, for the one credential that is needed.
;;
;; Other parts of Emacs, such as VC, run git in the clone without a
;; sandbox.  So that a git that was taken over cannot leave commands for
;; them, `lgtm-git--clean' replaces the configuration of a new clone.

;;; Code:

(require 'cl-lib)
(require 'seq)
(require 'subr-x)
(require 'quicksand-run)
(require 'lgtm-relay)

;;; Customizable

;;;###autoload
(define-minor-mode lgtm-sandbox-mode
  "Global minor mode to run the git commands of lgtm in a sandbox.

This is on by default.  Without it, git runs with your own configuration
and all of your permissions, on repositories that others control.

It applies to the git commands that lgtm runs from now on.  See
`quicksand-backend' for how they are confined, and
\\[quicksand-describe-profile] for what the profiles `lgtm-git-read',
`lgtm-git-checkout' and `lgtm-git-network' allow."
  :global t
  :init-value t
  :group 'lgtm)

;; A changeset can have a .dir-locals.el.
(put 'lgtm-sandbox-mode 'risky-local-variable t)

(defcustom lgtm-git-network-timeout 600
  "Seconds that cloning, fetching or checking out may take in the sandbox."
  :type 'natnum
  :group 'lgtm)

(defcustom lgtm-git-max-output-size (* 128 1024 1024)
  "Size in bytes of the largest output of git accepted from the sandbox."
  :type 'natnum
  :group 'lgtm)

(defcustom lgtm-git-lfs-hosts '("github-cloud.githubusercontent.com")
  "Hosts that files in Git LFS are downloaded from, a list of names.
In the sandbox, git can only connect to the host of the repository, and
to these if the repository uses Git LFS.  By default, these are GitHub's."
  :type '(repeat string)
  :risky t
  :group 'lgtm)

;;; Profiles

(defconst lgtm-git--max-config 10
  "The number of settings that can be passed to git.
See `lgtm-git--config-environment'.")

(quicksand-define-profile 'lgtm-git-read
  :base 'minimal
  ;; Programs of Homebrew have their libraries, and even the dynamic
  ;; loader, there.
  :read '(libraries program "/home/linuxbrew/.linuxbrew" "/opt/homebrew")
  :environment '("LANG=C.UTF-8"
                 "GIT_CONFIG_GLOBAL=/dev/null"
                 "GIT_CONFIG_NOSYSTEM=1"
                 "GIT_ATTR_NOSYSTEM=1"
                 "GIT_OPTIONAL_LOCKS=0"
                 "GIT_NO_LAZY_FETCH=1"
                 "GIT_TERMINAL_PROMPT=0")
  ;; Git opens /dev/null for reading and writing when it starts.  This
  ;; allows O_RDWR, but not creating or truncating files; all that is
  ;; mounted is read-only anyway.
  :bwrap '(:allow ((openat (2 no-bits #o3101))))
  ;; Not enforced on macOS.
  :accept '(hidden-files jit))

(quicksand-define-profile 'lgtm-git-checkout
  :base 'general
  :capabilities '(subprocesses)
  :read '(system program (program "git-lfs") "/opt/homebrew")
  :tmp t
  :environment `("LANG=C.UTF-8"
                 "PATH"
                 "HOME=/tmp"
                 "GIT_CONFIG_GLOBAL=/dev/null"
                 "GIT_CONFIG_NOSYSTEM=1"
                 "GIT_ATTR_NOSYSTEM=1"
                 "GIT_TERMINAL_PROMPT=0"
                 ;; What `lgtm-git--clean' writes is for this format.
                 "GIT_DEFAULT_REF_FORMAT=files"
                 "GIT_CONFIG_COUNT"
                 ,@(cl-loop for i below lgtm-git--max-config
                            collect (format "GIT_CONFIG_KEY_%d" i)
                            collect (format "GIT_CONFIG_VALUE_%d" i)))
  :accept '(hidden-files jit))

(quicksand-define-profile 'lgtm-git-network
  :inherit 'lgtm-git-checkout
  :network 'relay
  ;; Emacs is for the forwarder; see `lgtm-relay-command'.
  :read '(emacs (program "git")
          (env "SSL_CERT_FILE" nil) (env "SSL_CERT_DIR" nil)
          (env "GIT_SSL_CAINFO" nil))
  :environment '("SSL_CERT_FILE" "SSL_CERT_DIR" "GIT_SSL_CAINFO")
  ;; The loopback interface.  With bubblewrap, the sandbox has one of its
  ;; own.  On macOS, it is that of the machine.
  :seatbelt '(:rules ("(allow network-bind network-inbound (local ip \"localhost:*\"))"
                      "(allow network-outbound (remote ip \"localhost:*\"))")))

;;; Running git

(defun lgtm-git--sandboxed-p ()
  "Return non-nil if git is to run in a sandbox in `default-directory'.
There is none for remote directories."
  ;; Not a buffer-local value, which files could set.
  (and (default-value 'lgtm-sandbox-mode)
       (not (file-remote-p default-directory))
       (not (eq 'none (quicksand-current-backend)))))

(defun lgtm-git--config-environment (config)
  "Return `process-environment' with the git settings CONFIG.
CONFIG is an alist of names and values.  They are not passed as
arguments, which all users of the machine can see."
  (cl-assert (<= (length config) lgtm-git--max-config))
  (append (list (format "GIT_CONFIG_COUNT=%d" (length config)))
          (cl-loop for (key . value) in config
                   for i from 0
                   collect (format "GIT_CONFIG_KEY_%d=%s" i key)
                   collect (format "GIT_CONFIG_VALUE_%d=%s" i value))
          process-environment))

(defun lgtm-git--git-directories (directory)
  "Return the git directories of the repository that DIRECTORY is in.
The value is a list: the git directory, and the one with the data it
shares with others, if it is that of a linked worktree."
  (let* ((root (or (locate-dominating-file directory ".git")
                   (error "Not in a git repository: %s" directory)))
         (git (expand-file-name ".git" root)))
    (cl-flet ((contents (file)
                (with-temp-buffer
                  (insert-file-contents file)
                  (string-trim-right (buffer-string) "[\r\n]+"))))
      (unless (file-directory-p git)
        (let ((link (contents git)))
          (unless (string-prefix-p "gitdir: " link)
            (error "Not a git directory: %s" git))
          (setq git (expand-file-name (string-remove-prefix "gitdir: " link)
                                      root))))
      (setq git (file-truename git))
      (let ((common (expand-file-name "commondir" git)))
        (cons git
              (and (file-exists-p common)
                   (list (file-truename
                          (expand-file-name (contents common) git)))))))))

(defun lgtm-git--sandbox-error (message)
  "Signal an error: git could not run in the sandbox because of MESSAGE."
  (error "Cannot run git in a sandbox: %s.  To run it without one, use M-x lgtm-sandbox-mode"
         (string-trim message)))

(defun lgtm-git--run-sandboxed (profile args write config input hosts)
  "Run git with ARGS by the sandbox profile PROFILE.
WRITE, CONFIG, INPUT and HOSTS are as for `lgtm--git'.  Return a list of
the exit status, the output and the error output."
  (let* ((directory (directory-file-name (file-truename default-directory)))
         (git (or (executable-find "git") (error "Program `git' not found")))
         (git-directories (unless write (lgtm-git--git-directories directory)))
         (command (if write
                      (cons git args)
                    `(,git ,(concat "--git-dir=" (car git-directories)) ,@args)))
         ;; For the connections of the relay.
         (read-process-output-max (max read-process-output-max
                                       lgtm-relay--read-size))
         (relay nil))
    (unwind-protect
        (pcase-let
            ((`(,status ,output ,errors)
              (condition-case err
                  (let ((process-environment (lgtm-git--config-environment config)))
                    (when hosts
                      (setq relay (lgtm-relay-start hosts (quicksand-session-directory))))
                    (quicksand-run-sync
                     profile (if relay (lgtm-relay-command relay command) command)
                     :input input
                     :socket (and relay (lgtm-relay-socket relay))
                     :read (append (and relay (list (lgtm-relay--library)))
                                   git-directories)
                     :write (and write (list directory))
                     :directory (if write directory (car git-directories))
                     :max-size lgtm-git-max-output-size
                     ;; Checking out files can take long, too.
                     :timeout (if write lgtm-git-network-timeout 60)))
                (error (lgtm-git--sandbox-error (error-message-string err))))))
          (when (string-prefix-p "bwrap: " errors)
            (lgtm-git--sandbox-error errors))
          (list status
                (decode-coding-string
                 output (or (car default-process-coding-system) 'utf-8))
                (string-join
                 (cons (if (memq status '(size time))
                           (quicksand-run-describe "git" status errors)
                         (string-trim-right errors))
                       ;; Git does not say why it could not connect.
                       (and relay (reverse (lgtm-relay-problems relay))))
                 "\n")))
      (when relay (lgtm-relay-stop relay)))))

(defun lgtm-git--run-unconfined (args input)
  "Run git with ARGS and INPUT, a string or nil, without a sandbox.
Return a list of the exit status, the output and the error output."
  (let ((stderr-file (make-nearby-temp-file "lgtm-stderr"))
        (input-file (and input (make-nearby-temp-file "lgtm-stdin"))))
    (unwind-protect
        (with-temp-buffer
          (when input-file
            (write-region input nil input-file nil 'silent))
          (let ((status (apply #'process-file "git"
                               (and input-file (file-local-name input-file))
                               (list t stderr-file) nil args)))
            (list status (buffer-string)
                  (with-temp-buffer
                    (insert-file-contents stderr-file)
                    (buffer-string)))))
      (delete-file stderr-file)
      (when input-file (delete-file input-file)))))

(cl-defun lgtm--git (args &key (profile 'lgtm-git-read) write config input
                          hosts (statuses '(0)))
  "Run git with ARGS in `default-directory' and return its standard output.

ARGS are not subject to shell word splitting, quoting or expansion.
Arguments that come from outside lgtm (e.g., revisions or file names
from a changeset) can still be parsed as options if they start with a
dash; callers must guard against that with \"--end-of-options\".

Signal an error containing the standard error of git if its exit status
is not in STATUSES.

If `lgtm-sandbox-mode' is on, git is confined by the sandbox profile
PROFILE.  Unless WRITE is non-nil, it sees the git directory of the
repository, but not the working tree.  If WRITE is non-nil,
`default-directory' can be read and written; PROFILE must allow writing
then.  CONFIG is an alist of settings that git needs in the sandbox, as
it does not see the user's configuration; it is not used without one.

HOSTS is a list of strings \"HOST:PORT\", the only ones that git can
connect to in the sandbox.  PROFILE must be `lgtm-git-network' then.

INPUT is a string for the standard input of git, or nil."
  (pcase-let ((`(,status ,output ,errors)
               (if (lgtm-git--sandboxed-p)
                   (lgtm-git--run-sandboxed profile args write config input hosts)
                 (lgtm-git--run-unconfined args input))))
    (unless (memq status statuses)
      (error "Command `git %s' failed (%s): %s"
             (string-join args " ") status (string-trim errors)))
    output))

(defun lgtm--git-user-config (name)
  "Return the setting NAME of the user's git configuration, or nil.
This runs outside of the sandbox, as it is the user's own file, and
outside of any repository, so that none can change the answer."
  (let ((default-directory "/"))
    (pcase (lgtm-git--run-unconfined (list "config" "--get" name) nil)
      (`(0 ,output ,_) (string-trim output)))))

;;; Hosts

(defun lgtm-git--hosts (url &optional lfs)
  "Return the hosts to connect to for the repository at URL.
With LFS non-nil, include those that files in Git LFS come from."
  (unless (string-match "\\`https://\\([^/:@]+\\)\\(?::\\([0-9]+\\)\\)?/" url)
    (error "Unsupported URL to clone: %s" url))
  (cons (format "%s:%s" (match-string 1 url) (or (match-string 2 url) "443"))
        (and lfs (mapcar (lambda (host) (concat host ":443"))
                         lgtm-git-lfs-hosts))))

;;; Credentials

(defun lgtm-git--host-url (url)
  "Return the part of the https URL up to and including the host, or nil."
  (and (string-match "\\`https://[^/@]+/" url)
       (match-string 0 url)))

(defun lgtm-git--credential-config (url)
  "Return settings with the user's credential for the host of URL, or nil.

This asks the user's credential helpers, by \"git credential fill\".
They run outside of the sandbox and of any repository.  Only the answer
is for the sandbox: a header that git sends to that host only."
  (when-let* ((host-url (lgtm-git--host-url url))
              (default-directory "/")
              ;; Only helpers are to answer.
              (process-environment (append '("GIT_TERMINAL_PROMPT=0" "GIT_ASKPASS=")
                                           process-environment))
              (result (lgtm-git--run-unconfined '("credential" "fill")
                                                (format "url=%s\n\n" url)))
              ((eql 0 (car result))))
    (cl-flet ((field (name)
                (and (string-match (format "^%s=\\(.*\\)$" name) (nth 1 result))
                     (match-string 1 (nth 1 result)))))
      (when-let* ((username (field "username"))
                  (password (field "password")))
        `((,(format "http.%s.extraHeader" host-url)
           . ,(concat "Authorization: Basic "
                      (base64-encode-string
                       (encode-coding-string (concat username ":" password) 'utf-8)
                       t))))))))

(defun lgtm-git--authentication-error-p (err)
  "Return non-nil if ERR says that git needs a credential."
  (string-match-p "could not read Username\\|terminal prompts disabled\\|Authentication failed"
                  (error-message-string err)))

;;; Git LFS

(defun lgtm-git--lfs-p (revision)
  "Return non-nil if REVISION has files in Git LFS."
  (not (string-empty-p
        (lgtm--git (list "grep" "-l" "-e" "filter=lfs" "--end-of-options" revision
                         "--" ":(glob)**/.gitattributes")
                   ;; 1 is for no match.
                   :statuses '(0 1)))))

(defun lgtm-git--lfs-config (url)
  "Return the settings to use Git LFS for the repository at URL."
  `(("filter.lfs.process" . "git-lfs filter-process")
    ("filter.lfs.smudge" . "git-lfs smudge -- %f")
    ("filter.lfs.clean" . "git-lfs clean -- %f")
    ("filter.lfs.required" . "true")
    ;; Otherwise, it takes more than a minute to fail if it cannot connect.
    ("lfs.transfer.maxretrydelay" . "1")
    ;; Otherwise, the .lfsconfig of the repository chooses the server.
    ("lfs.url" . ,(concat (string-remove-suffix ".git" url) ".git/info/lfs"))))

(defun lgtm-git--lfs-pointer (contents)
  "Return the SHA-256 hash in CONTENTS, if it is a pointer of Git LFS."
  (and (< (length contents) 1024)
       (string-prefix-p "version https://git-lfs.github.com/spec/v1\n" contents)
       (string-match "^oid sha256:\\([0-9a-f]\\{64\\}\\)$" contents)
       (match-string 1 contents)))

(defun lgtm-git--fetch-lfs-files (revision files config hosts)
  "Download the contents of FILES at REVISION that are in Git LFS.
CONFIG and HOSTS are as for `lgtm--git'.  `lgtm--git-file-contents'
finds them."
  (dolist (file files)
    (let ((pointer (lgtm--git (list "show" "--end-of-options"
                                    (format "%s:%s" revision file)))))
      (when (lgtm-git--lfs-pointer pointer)
        (condition-case err
            ;; It keeps a copy in the git directory.
            (lgtm--git '("-c" "alias.lgtm-smudge=!git-lfs smudge >/dev/null"
                         "lgtm-smudge")
                       :profile 'lgtm-git-network :write t
                       :config config :hosts hosts :input pointer)
          (error (display-warning
                  'lgtm (format "Showing only the Git LFS pointer of the old version of %s: %s"
                                file (error-message-string err)))))))))

(defun lgtm--git-file-contents (revision file)
  "Return the contents of FILE at REVISION.
If the file is in Git LFS, that is what it stands for, if it was
downloaded."
  (let* ((contents (lgtm--git (list "show" "--end-of-options"
                                    (format "%s:%s" revision file))))
         (hash (lgtm-git--lfs-pointer contents))
         (object (and hash
                      (expand-file-name
                       (format "lfs/objects/%s/%s/%s" (substring hash 0 2)
                               (substring hash 2 4) hash)
                       (car (last (lgtm-git--git-directories default-directory)))))))
    (or (and object
             (file-regular-p object)
             (with-temp-buffer
               (set-buffer-multibyte nil)
               (insert-file-contents-literally object)
               ;; The sandbox could have put anything there, such as a
               ;; link to a file elsewhere.
               (and (equal hash (secure-hash 'sha256 (current-buffer)))
                    (decode-coding-string
                     (buffer-string)
                     (or (car default-process-coding-system) 'utf-8)))))
        contents)))

;;; Cloning

(defun lgtm-git--clean (directory url)
  "Make the new clone of URL in DIRECTORY safe to use without a sandbox.

Git runs commands that the configuration of a repository names, and its
hooks.  If git was taken over when it made the clone, these could be
anything.  So replace the configuration, and delete the hooks."
  (let* ((git (expand-file-name ".git" directory))
         (default-directory (file-name-as-directory directory))
         (settings
          (progn
            (when (or (file-symlink-p git) (not (file-directory-p git)))
              (error "The clone in %s has no proper git directory" directory))
            ;; These depend on the file system.
            (cl-loop for name in '("filemode" "ignorecase" "precomposeunicode"
                                   "symlinks")
                     for value = (string-trim
                                  (lgtm--git (list "config" "--type=bool" "--get"
                                                   (concat "core." name))
                                             :statuses '(0 1)))
                     when (member value '("true" "false"))
                     concat (format "\t%s = %s\n" name value)))))
    ;; Nor may there be other repositories in it.
    (when-let* ((others (delete git (directory-files-recursively
                                     directory "\\`\\.[gG][iI][tT]\\'" t
                                     (lambda (subdirectory)
                                       (not (equal subdirectory git)))))))
      (error "The clone has unexpected git directories: %S" others))
    (dolist (name '("hooks" "config" "config.worktree" "commondir"))
      (let ((file (expand-file-name name git)))
        (cond
         ;; Do not follow links.
         ((file-symlink-p file) (delete-file file))
         ((file-directory-p file) (delete-directory file t))
         ((file-exists-p file) (delete-file file)))))
    (write-region (concat "[core]\n"
                          "\trepositoryformatversion = 0\n"
                          "\tbare = false\n"
                          "\tlogallrefupdates = true\n"
                          settings
                          "[remote \"origin\"]\n"
                          "\turl = " url "\n"
                          "\tfetch = +refs/heads/*:refs/remotes/origin/*\n")
                  nil (expand-file-name "config" git) nil 'silent nil 'excl)))

(defun lgtm-git-clone (url directory ref base-revision)
  "Clone the repository at URL into DIRECTORY, and check out REF.

DIRECTORY must exist and be empty.  URL must be an https URL without
special characters; REF is also the name of the local branch.  If the
repository uses Git LFS, download the files changed since BASE-REVISION
in both versions.

The user's credential for the host of URL is only used if the repository
cannot be accessed without it."
  (unless (string-match-p "\\`https://[[:alnum:]._:/-]+\\'" url)
    (error "Unsupported URL to clone: %s" url))
  (let ((default-directory (file-name-as-directory directory))
        (sandboxed (let ((default-directory directory)) (lgtm-git--sandboxed-p)))
        (hosts (lgtm-git--hosts url))
        (credential nil))
    (cl-flet ((clone ()
                (lgtm--git (list "clone" "--no-checkout" "--end-of-options" url ".")
                           :profile 'lgtm-git-network :write t
                           :config credential :hosts hosts)))
      (message "Cloning %s..." url)
      (condition-case err
          (clone)
        (error
         (unless (and sandboxed
                      (lgtm-git--authentication-error-p err)
                      (setq credential (lgtm-git--credential-config url)))
           (signal (car err) (cdr err)))
         (clone)))
      (lgtm--git (list "fetch" "--end-of-options" "origin" (format "%s:%s" ref ref))
                 :profile 'lgtm-git-network :write t
                 :config credential :hosts hosts)
      (let* ((uses-lfs (lgtm-git--lfs-p ref))
             (lfs (and uses-lfs (executable-find "git-lfs")))
             (lfs-hosts (and lfs (lgtm-git--hosts url t)))
             (config (and lfs (append (lgtm-git--lfs-config url) credential))))
        (when (and uses-lfs (not lfs))
          (message "This repository uses Git LFS, but git-lfs is not installed: showing pointers"))
        (lgtm--git (list "switch" "--end-of-options" ref)
                   :profile (if lfs 'lgtm-git-network 'lgtm-git-checkout)
                   :write t :config config :hosts lfs-hosts)
        (when lfs
          (lgtm-git--fetch-lfs-files
           base-revision
           (split-string
            (lgtm--git (list "diff" "--name-only" "--no-renames" "--diff-filter=MDT" "-z"
                             "--end-of-options" base-revision ref))
            "\0" t)
           config lfs-hosts)))
      (when sandboxed
        (lgtm-git--clean directory url))
      (message "Cloning %s...done" url))))

(provide 'lgtm-git)

;;; lgtm-git.el ends here
