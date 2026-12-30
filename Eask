;; -*- mode: eask; lexical-binding: t -*-

(package "lgtm"
         "1.0.0"
         "Code review UI for Emacs")

(website-url "ravit.ch")
(keywords "git" "code-review")

(files "lgtm.el"
       "lgtm-git.el"
       "lgtm-relay.el"
       "lgtm-core.el"
       "lgtm-core-lean.el"
       "lgtm-github.el")

(script "test" "echo \"Error: no test specified\" && exit 1")

(source "gnu")
(source "melpa")

(depends-on "emacs" "30.1")
(depends-on "ghub")
(depends-on "magit-section")
(depends-on "posframe")
;; Not in an archive yet: built from its GitHub repository.
(depends-on "quicksand" :repo "travitch/quicksand.el" :fetcher 'github)

