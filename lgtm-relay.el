;;; lgtm-relay.el --- Let a sandboxed program connect to some hosts only -*- lexical-binding: t; -*-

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

;; Git runs without a network of its own when it clones: all it can reach
;; is a Unix socket on which Emacs listens, for that one command.  This is
;; the relay, a small HTTP proxy.  It only knows the method CONNECT, and
;; only connects to the hosts and ports that it was started for, whatever
;; it is asked.
;;
;; It does NOT see what is sent to those hosts, as that is encrypted.
;;
;; Git LFS and older versions of git cannot use a proxy on a Unix socket.
;; So another Emacs runs in the sandbox next to git, the forwarder: it
;; listens on the loopback interface, and passes all it gets to the relay.
;; It is not trusted, and decides nothing.
;;
;;   git, git-lfs --TCP--> forwarder --Unix socket--> relay --TCP--> host
;;   [            in the sandbox            ]
;;
;; The forwarder loads this file, too, in the sandbox.  So this must not
;; require anything that does not come with Emacs.

;;; Code:

(require 'cl-lib)
(require 'subr-x)
(require 'url-parse)
(require 'url-util)

(defconst lgtm-relay--read-size (* 256 1024)
  "The bytes to read at once: `read-process-output-max' while relaying.")

(defconst lgtm-relay--max-header 16384
  "The size of the largest request, or answer of a proxy, accepted.")

(defconst lgtm-relay--max-clients 64
  "The number of connections that there can be at a time.")

;;; Connections

(defun lgtm-relay--close (process)
  "Close the connection PROCESS, and its peer."
  (dolist (process (list process (process-get process :peer)))
    (when process
      (set-process-filter process #'ignore)
      (set-process-sentinel process #'ignore)
      (delete-process process))))

(defun lgtm-relay--pass (from string)
  "Send STRING, which came through the connection FROM, to its peer.
Emacs handles other events while the peer does not take more.  Nothing is
read from FROM meanwhile: more data would pile up, and its end would
close the peer before all of STRING is sent."
  (condition-case nil
      (progn
        (set-process-filter from t)
        (process-send-string (process-get from :peer) string)
        ;; Unless it was closed meanwhile.
        (when (and (eq t (process-filter from)) (process-live-p from))
          (set-process-filter from #'lgtm-relay--pass)))
    (error (lgtm-relay--close from))))

(defun lgtm-relay--join (a b)
  "Pass what comes through each of the connections A and B to the other."
  (process-put a :peer b)
  (process-put b :peer a)
  (dolist (process (list a b))
    (set-process-sentinel process (lambda (process _event)
                                    (unless (process-live-p process)
                                      (lgtm-relay--close process))))
    (set-process-filter process #'lgtm-relay--pass)))

(defun lgtm-relay--header (process string)
  "Add STRING to what PROCESS has sent, and return its header if complete.
The value is a cons of the header and what follows it.  Signal an error
if it is too long."
  (let* ((all (concat (process-get process :pending) string))
         (end (string-search "\r\n\r\n" all)))
    (process-put process :pending all)
    (cond (end (cons (substring all 0 (+ 2 end)) (substring all (+ 4 end))))
          ((> (length all) lgtm-relay--max-header) (error "Header too long")))))

;;; The relay, in the user's Emacs

(cl-defstruct (lgtm-relay
               (:constructor lgtm-relay--make)
               (:copier nil))
  "What lets a program connect to HOSTS, a list of strings \"HOST:PORT\".
PROBLEMS are messages about connections that were refused or failed."
  hosts directory server (clients nil) (problems nil))

(defun lgtm-relay-socket (relay)
  "Return the file name of the socket of RELAY."
  (expand-file-name "s" (lgtm-relay-directory relay)))

(defun lgtm-relay-start (hosts directory)
  "Return a new relay to HOSTS, a list of strings \"HOST:PORT\".
Its socket is in a new directory in DIRECTORY, whose name must be short.
Stop it with `lgtm-relay-stop'."
  (let* ((temporary-file-directory (file-name-as-directory directory))
         (relay (lgtm-relay--make :hosts (mapcar #'downcase hosts)
                                  :directory (make-temp-file "r" t))))
    (condition-case err
        (setf (lgtm-relay-server relay)
              (make-network-process
               :name "lgtm-relay" :server 16 :family 'local
               :service (lgtm-relay-socket relay)
               :coding 'binary :noquery t
               :plist (list :relay relay)
               :filter #'lgtm-relay--client-filter
               :sentinel #'lgtm-relay--client-sentinel))
      (error (lgtm-relay-stop relay)
             (signal (car err) (cdr err))))
    relay))

(defun lgtm-relay-stop (relay)
  "End RELAY, its connections included."
  (when (lgtm-relay-server relay)
    (delete-process (lgtm-relay-server relay)))
  (mapc #'lgtm-relay--close (lgtm-relay-clients relay))
  (ignore-errors (delete-directory (lgtm-relay-directory relay) t)))

(defun lgtm-relay--client-sentinel (client _event)
  "Note that CLIENT connected, or close it if it ended."
  (let ((relay (process-get client :relay)))
    (cond
     ((eq client (lgtm-relay-server relay)))
     ((not (process-live-p client)) (lgtm-relay--close client))
     (t
      (set-process-query-on-exit-flag client nil)
      (setf (lgtm-relay-clients relay)
            (cons client (cl-delete-if-not #'process-live-p
                                           (lgtm-relay-clients relay))))
      (when (> (length (lgtm-relay-clients relay)) lgtm-relay--max-clients)
        (lgtm-relay--close client))))))

(defun lgtm-relay--fail (client status problem)
  "Answer CLIENT with STATUS, a string, close it, and note PROBLEM."
  (cl-pushnew problem (lgtm-relay-problems (process-get client :relay))
              :test #'equal)
  (ignore-errors
    (process-send-string
     client (format "HTTP/1.1 %s\r\nContent-Length: 0\r\nConnection: close\r\n\r\n"
                    status)))
  (lgtm-relay--close client))

(defun lgtm-relay--client-filter (client string)
  "Handle STRING, a part of the request of CLIENT."
  (condition-case nil
      (pcase (lgtm-relay--header client string)
        (`(,header . ,rest)
         (let ((case-fold-search nil))
           (cond
            ;; It must wait for the answer before it sends more.
            ((not (and (string-empty-p rest)
                       (string-match "\\`CONNECT \\([[:ascii:]]*?\\):\\([0-9]\\{1,5\\}\\) HTTP/1\\.[01]\r\n"
                                     header)))
             (lgtm-relay--fail client "405 Method Not Allowed"
                               "the sandbox refused a request that is not for an encrypted connection"))
            (t
             (let* ((host (downcase (match-string 1 header)))
                    (port (string-to-number (match-string 2 header)))
                    (name (format "%s:%d" host port)))
               (if (member name (lgtm-relay-hosts (process-get client :relay)))
                   (lgtm-relay--connect client host port)
                 (lgtm-relay--fail client "403 Forbidden"
                                   ;; It could have anything in it.
                                   (format "the sandbox refused a connection to %S"
                                           (truncate-string-to-width name 100))))))))))
    (error (lgtm-relay--close client))))

(defun lgtm-relay--proxy (host)
  "Return the user's proxy for HTTPS connections to HOST, or nil.
The value is a list: its host, its port, and the credential to send it,
or nil.  It is in the environment, as for curl."
  (let ((proxy (cl-some (lambda (name)
                          (let ((value (getenv name)))
                            (and value (not (string-empty-p value)) value)))
                        '("https_proxy" "HTTPS_PROXY" "all_proxy" "ALL_PROXY")))
        (exceptions (split-string (or (getenv "no_proxy") (getenv "NO_PROXY") "")
                                  "[, ]+" t)))
    (when (and proxy
               (not (cl-some
                     (lambda (exception)
                       (let ((name (downcase (string-remove-prefix "." exception))))
                         (or (equal name "*") (equal name host)
                             (string-suffix-p (concat "." name) host))))
                     exceptions)))
      (let ((url (url-generic-parse-url
                  (if (string-search "://" proxy) proxy (concat "http://" proxy)))))
        (unless (equal "http" (url-type url))
          (error "Proxies of the type %s are not supported" (url-type url)))
        (list (url-host url)
              ;; What curl uses if there is none.
              (or (url-portspec url) 1080)
              (and (url-user url)
                   (base64-encode-string
                    (concat (url-unhex-string (url-user url)) ":"
                            (url-unhex-string (or (url-password url) "")))
                    t)))))))

(defun lgtm-relay--connect (client host port)
  "Connect CLIENT to HOST and PORT, by the user's proxy if there is one."
  (let ((name (format "%s:%d" host port)))
    ;; Read nothing more until there is a connection.
    (set-process-filter client t)
    (condition-case err
        (pcase-let* ((proxy (lgtm-relay--proxy host))
                     (`(,to-host ,to-port ,credential)
                      (or proxy (list host port)))
                     (request
                      (when proxy
                        (concat "CONNECT " name " HTTP/1.1\r\nHost: " name "\r\n"
                                (and credential
                                     (concat "Proxy-Authorization: Basic "
                                             credential "\r\n"))
                                "\r\n")))
                     (server (make-network-process
                              :name "lgtm-relay connection"
                              :host to-host :service to-port :nowait t
                              :coding 'binary :noquery t
                              :plist (list :peer client :name name :request request)
                              :filter #'lgtm-relay--proxy-filter
                              :sentinel #'lgtm-relay--server-sentinel)))
          (process-put client :peer server)
          (lgtm-relay--watch server))
      (error (lgtm-relay--fail client "502 Bad Gateway"
                               (format "cannot connect to %s: %s" name
                                       (error-message-string err)))))))

(defun lgtm-relay--watch (server)
  "Handle that the host of the connection SERVER has no address.
Emacs then sets the status of the connection, but runs no sentinel."
  (when (eq #'lgtm-relay--server-sentinel (process-sentinel server))
    (if (process-live-p server)
        (when (eq 'connect (process-status server))
          (run-at-time 0.1 nil #'lgtm-relay--watch server))
      (lgtm-relay--server-sentinel server "no such host"))))

(defun lgtm-relay--server-sentinel (server event)
  "Handle EVENT, that the connection SERVER was made, or failed."
  (let ((client (process-get server :peer)))
    (cond
     ((string-prefix-p "open" event)
      (condition-case nil
          (if-let* ((request (process-get server :request)))
              (process-send-string server request)
            (lgtm-relay--established client server ""))
        (error (lgtm-relay--close client))))
     ((not (process-live-p server))
      (lgtm-relay--fail client "502 Bad Gateway"
                        (format "cannot connect to %s: %s"
                                (process-get server :name) (string-trim event)))))))

(defun lgtm-relay--proxy-filter (server string)
  "Handle STRING, a part of the answer of the user's proxy, SERVER."
  (let ((client (process-get server :peer)))
    (condition-case nil
        (pcase (lgtm-relay--header server string)
          (`(,header . ,rest)
           ;; Unless it agreed, the client would talk to the proxy itself,
           ;; and could ask it for other hosts.
           (if (string-match-p "\\`HTTP/1\\.[01] 2[0-9][0-9][ \r]" header)
               (lgtm-relay--established client server rest)
             (lgtm-relay--fail client "502 Bad Gateway"
                               (format "the proxy does not connect to %s: %s"
                                       (process-get server :name)
                                       (car (split-string header "\r\n")))))))
      (error (lgtm-relay--close client)))))

(defun lgtm-relay--established (client server string)
  "Tell CLIENT that it is connected to SERVER, which has sent STRING."
  (process-send-string client (concat "HTTP/1.1 200 Connection established\r\n\r\n"
                                      string))
  (lgtm-relay--join client server))

;;; The forwarder, in the sandbox

(defun lgtm-relay-forward (socket)
  "Pass connections to a port of the loopback interface on to SOCKET.
Print the port and the process ID.  Return when SOCKET is deleted."
  (setq read-process-output-max lgtm-relay--read-size)
  (let ((server (make-network-process
                 :name "forwarder" :server 16 :family 'ipv4
                 :host "127.0.0.1" :service t :coding 'binary :noquery t
                 :sentinel
                 (lambda (client event)
                   (when (string-prefix-p "open" event)
                     (condition-case nil
                         (lgtm-relay--join
                          client
                          (make-network-process
                           :name "relay" :family 'local :service socket
                           :coding 'binary :noquery t))
                       (error (delete-process client))))))))
    (princ (format "%d %d\n" (process-contact server :service) (emacs-pid)))
    (flush-standard-output)
    (while (file-exists-p socket)
      (accept-process-output nil 1))))

(defun lgtm-relay--library ()
  "Return the name of this file."
  (file-truename (or (locate-library "lgtm-relay")
                     (error "Cannot find lgtm-relay.el"))))

(defun lgtm-relay-command (relay command)
  "Return the command that runs COMMAND in the sandbox with RELAY as proxy.
It has the same input, output and exit status.  The sandbox must have the
socket of RELAY, the file `lgtm-relay--library', and Emacs."
  (let ((forwarder
         (list (file-truename (expand-file-name invocation-name invocation-directory))
               "-Q" "--batch"
               "--eval" "(setq native-comp-jit-compilation nil)"
               "-l" (lgtm-relay--library)
               "--eval" (prin1-to-string
                         `(lgtm-relay-forward ,(lgtm-relay-socket relay))))))
    `(,(or (executable-find "sh") (error "Program `sh' not found"))
      "-c"
      ,(concat "exec 3<&0; "
               (mapconcat #'shell-quote-argument forwarder " ")
               " </dev/null 3<&- | {
  read -r port pid || { echo 'The forwarder of the sandbox did not start' >&2; exit 127; }
  https_proxy=http://127.0.0.1:$port \"$@\" <&3 3<&-
  status=$?
  kill -KILL \"$pid\"
  exit $status
}")
      "sh" ,@command)))

(provide 'lgtm-relay)

;;; lgtm-relay.el ends here
