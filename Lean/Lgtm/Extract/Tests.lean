module

import LgtmDeepLean.Extract
meta import LgtmDeepLean.Extract

/-! # Tests for the extraction infrastructure -/

open Extract

/-! ## `kebab` -/

#guard kebab "CommentThreads.asAlist" == "comment-threads-as-alist"
#guard kebab "URLParser" == "url-parser"
#guard kebab "getURL" == "get-url"
#guard kebab "utf8Length" == "utf8-length"
#guard kebab "parseURL2" == "parse-url2"
#guard kebab "already-kebab" == "already-kebab"
#guard kebab "snake_case" == "snake-case"
#guard kebab "_unused" == "_unused"
#guard kebab "x" == "x"

/-! ## Global and derived names -/

#guard globalName true "cancelCommentCreation" == "lgtm-cancel-comment-creation"
#guard globalName false "State" == "lgtm--state"
#guard structCtorName (globalName false "State") == "lgtm--state--create"
#guard structKeywordCtorName (globalName false "State") == "make-lgtm--state"
#guard structAccessorName (globalName false "State") "commentBeingEdited" ==
  "lgtm--state-comment-being-edited"
#guard ctorTagName (globalName false "Side") "Left" == "lgtm--side-left"

/-! ## Locals -/

#guard localName "newContent" == "new-content"
#guard localName "t" == "*t"
#guard localName "nil" == "*nil"
#guard localName "lgtmFoo" == "*lgtm-foo"
#guard localName "_x" == "*_x"
#guard tempName 3 == "lgtm--t3"

/-! ## Injectivity -/

#guard (checkInjective "globals" [("fooBar", "foo-bar"), ("baz", "baz")]).isOk
-- The same IR name twice is not a collision.
#guard (checkInjective "globals" [("a", "a"), ("a", "a")]).isOk
#guard match checkInjective "globals"
    [("x", "x"), ("fooBar", "foo-bar"), ("foo_bar", "foo-bar"), ("foo.bar", "foo-bar")] with
  | .error m => m == "globals: `fooBar` and `foo_bar` both map to the elisp name `foo-bar`"
  | .ok _ => false

/-! ## Rendering -/

#guard escapeLispString "a\"b\\c\nd" == "a\\\"b\\\\c\nd"
#guard (SExpr.string "say \"hi\"").render == "\"say \\\"hi\\\"\""
#guard (SExpr.raw "(foo)\n(bar)").render == "(foo)\n(bar)"
#guard (SExpr.comment "one\n\ntwo").render == ";; one\n;;\n;; two"
#guard (SExpr.list [.atom "f", .number (-1), .string "s"]).render == "(f -1 \"s\")"
#guard renderFile [.comment "head", .raw "(a)\n", .list [.atom "b"]] ==
  ";; head\n\n(a)\n\n(b)\n"
#guard renderFile [] == "\n"

/-! ## Representation -/

#guard Ty.optionBoxed .bool
#guard Ty.optionBoxed (.list .int)
#guard Ty.optionBoxed (.option .int)
#guard !Ty.optionBoxed .int
#guard !Ty.optionBoxed (.hashmap .string .int)
#guard !Ty.optionBoxed (.struct "S")
#guard !({} : ExtractOptions).unreachableAsError

/-! ## Expressions -/

private def td : TypeDecls :=
  { is := [("Color", { name := "Color", constructors := [("Red", []), ("Rgb", [.int, .int, .int])] }),
      ("Tri", { name := "Tri", constructors := [("A", []), ("B", [.int]), ("C", [])] })]
    ss := [("Pt", { name := "Pt", fields := [("x", .int), ("y", .int)] })] }

/-- `e` translated under `ctx`, every entry of which is a local, or the error. -/
private def ex (ctx : Context) (e : Expression) (opts : ExtractOptions := {}) : String :=
  match ExtractM.run' (extractExpr opts td ctx { locals := ctx.map (·.1) } e) with
  | .ok s => s.render
  | .error m => "error: " ++ m

private def exErr (ctx : Context) (e : Expression) : String :=
  ex ctx e { unreachableAsError := true }

-- Option boxing: unboxed where the value cannot be nil, boxed otherwise.
#guard ex [] (.optionSome (.intLit 1)) == "1"
#guard ex [] (.optionSome (.boolLit true)) == "(list t)"
#guard ex [("o", .option .int)] (.optionMatch (.varRef "o") (.intLit 0) "v" (.varRef "v")) ==
  "(if o\n    (let ((v o))\n      v)\n    0)"
#guard ex [("o", .option (.list .int))] (.optionMatch (.varRef "o") (.lnil .int) "v" (.varRef "v")) ==
  "(if o\n    (let ((v (car o)))\n      v)\n    nil)"
#guard ex [("l", .list (.list .int))] (.prim (.builtin .listIndex) [] [.varRef "l", .intLit 0]) ==
  "(lgtm--list-index l 0)"
#guard ex [("l", .list .int)] (.prim (.builtin .listIndex) [] [.varRef "l", .intLit 0]) ==
  "(car (lgtm--list-index l 0))"
#guard ex [("a", .array .int)] (.prim (.builtin .arrayIndex) [] [.varRef "a", .intLit 0]) ==
  "(car (lgtm--array-index a 0))"
#guard ex [("a", .array (.list .int))] (.prim (.builtin .arrayIndex) [] [.varRef "a", .intLit 0]) ==
  "(lgtm--array-index a 0)"
#guard ex [("a", .array .int)] (.prim (.builtin .arrayToList) [] [.varRef "a"]) == "(append a nil)"
#guard ex [("s", .string)] (.prim (.builtin .filePathFileName) []
    [.varRef "s"]) == "(lgtm--file-path-file-name s)"
#guard ex [("l", .list .int)] (.prim (.builtin .arrayFromList) [] [.varRef "l"]) == "(vconcat l)"

-- `Eval` evaluates the list before the function; `mapcar` the other way round.
#guard ex [("mk", .fn [] (.fn [.int] .int))]
    (.prim (.builtin .listMap) [] [.lcons (.intLit 1) (.lnil .int), .app (.varRef "mk") []]) ==
  "(let* ((lgtm--t0 (cons 1 nil))\n       (lgtm--t1 (funcall mk)))\n  (mapcar lgtm--t1 lgtm--t0))"
-- With an atomic operand there is nothing to reorder.
#guard ex [("l", .list .int), ("mk", .fn [] (.fn [.int] .int))]
    (.prim (.builtin .listMap) [] [.varRef "l", .app (.varRef "mk") []]) ==
  "(mapcar (funcall mk) l)"
-- Fields are evaluated in the written order and passed in declaration order.
#guard ex [("f", .fn [] .int)]
    (.structNew "Pt" [("y", .app (.varRef "f") []), ("x", .app (.varRef "f") [])]) ==
  "(let* ((lgtm--t0 (funcall f))\n       (lgtm--t1 (funcall f)))\n  (lgtm--pt--create lgtm--t1 lgtm--t0))"
#guard ex [("p", .struct "Pt")] (.structUpdate (.varRef "p") [("y", .intLit 3)]) ==
  "(lgtm--pt--create (lgtm--pt-x p) 3)"
-- A local the translation drops is still used, so the byte-compiler does not warn.
#guard ex [("p", .struct "Pt"), ("a", .int), ("b", .int)]
    (.structUpdate (.varRef "p") [("x", .varRef "a"), ("y", .varRef "b")]) ==
  "(progn (ignore p) (lgtm--pt--create a b))"
#guard ex [("p", .struct "Pt"), ("a", .int), ("b", .int)]
    (.structUpdate (.varRef "p") [("y", .varRef "a"), ("y", .varRef "b")]) ==
  "(progn (ignore b) (lgtm--pt--create (lgtm--pt-x p) a))"

-- A match; unused binders are `_`-prefixed.
#guard ex [("c", .ind "Color")]
    (.indMatch (.varRef "c") [("Red", [], .intLit 0), ("Rgb", ["r", "g", "b"], .varRef "g")]) ==
  "(pcase c\n  ('lgtm--color-red\n   0)\n  (`[lgtm--color-rgb ,_r ,g ,_b]\n   g))"
#guard ex [("a", .list .int), ("b", .list .int)] (.lt (.varRef "a") (.varRef "b")) ==
  "(< (lgtm--cmp-list #'lgtm--cmp-int a b) 0)"
#guard exErr [] (.unreachable .int "never") == "(signal 'lgtm-unreachable (list \"never\"))"
-- Error mode runs the comparison on every pair first, as `Eval.listSortBy_intro` does.
#guard ex [("l", .list .int), ("f", .fn [.int, .int] .bool)] (.prim (.builtin .listSortBy) []
    [.varRef "l", .varRef "f"]) ==
  "(lgtm--sort-by l f)"
#guard (ExtractM.run' (extractExpr { unreachableAsError := true } td
    [("l", .list .int), ("f", .fn [.int, .int] .bool)] { locals := ["l", "f"] }
    (.prim (.builtin .listSortBy) [] [.varRef "l", .varRef "f"]))).toOption.map (·.render) ==
  some "(lgtm--sort-by-checked l f)"
#guard ex [("l", .list .int), ("a", .string), ("f", .fn [.string, .int] .string)]
    (.prim (.builtin .listFoldl) [] [.varRef "l", .varRef "a", .varRef "f"]) ==
  "(seq-reduce f l a)"
-- Non-atomic operands are bound first, so the list is still evaluated before the step.
#guard ex [("l", .list .int), ("g", .fn [] (.fn [.int, .int] .int))]
    (.prim (.builtin .listFoldl) []
        [.prim (.builtin .listReverse) [] [.varRef "l"], .intLit 0, .app (.varRef "g") []]) ==
  "(let* ((lgtm--t0 (reverse l))\n       (lgtm--t1 (funcall g)))\n  (seq-reduce lgtm--t1 lgtm--t0 0))"
#guard ex [] (.varRef "nope") == "error: no variable named 'nope' is in scope"

/-! ## Call graph -/

private def fd (name : String) (body : Expression) : FuncDecl :=
  { docstring := "", name, parameters := [], body, resultType := .int }

private def call (g : String) : Expression := .app (.varRef g) []

-- `b` and `c` are mutually recursive; `a` calls them; `d` stands alone.
private def topoProg : Program where
  funcDecls := [fd "a" (call "b"), fd "b" (call "c"), fd "c" (call "b"), fd "d" (.intLit 1)]

#guard topoOrder topoProg == [["b", "c"], ["a"], ["d"]]
#guard callers topoProg == [("a", []), ("b", ["a", "c"]), ("c", ["b"]), ("d", [])]
-- A parameter shadows the global of the same name.
#guard callees ["a", "b"] ["b"] (.app (.varRef "b") [call "a"]) == ["a"]

/-! ## Programs -/

private def defuns (opts : ExtractOptions) (p : Program) : Option (List String) :=
  (extractProgram opts [] p).toOption.map (·.filterMap fun
    | .block (.atom "defun" :: .atom n :: _) _ _ => some n
    | _ => none)

#guard defuns { allRoots := true } topoProg == some ["lgtm--b", "lgtm--c", "lgtm--a", "lgtm--d"]
-- Only what the public functions reach is extracted.
#guard reachableFrom topoProg ["c"] == ["b", "c"]
#guard defuns {} topoProg == some []
#guard defuns { unreachableAsError := true } { topoProg with funcDecls := topoProg.funcDecls.map fun d =>
    { d with isPublic := d.name == "a" } } == some ["lgtm--b", "lgtm--c", "lgtm-a"]
-- An exported function is a root that keeps its internal name.
#guard extractionRoots { topoProg with funcDecls := topoProg.funcDecls.map fun d =>
    { d with isPublic := d.name == "a", isExported := d.name == "d" } } == ["a", "d"]
#guard defuns {} { topoProg with funcDecls := topoProg.funcDecls.map fun d =>
    { d with isExported := d.name == "c" } } == some ["lgtm--b", "lgtm--c"]
#guard match extractProgram { allRoots := true } []
    { funcDecls := [fd "fooBar" (.intLit 1), fd "foo_bar" (.intLit 2)] } with
  | .ok _ => false
  | .error m => m == "globals: `fooBar` and `foo_bar` both map to the elisp name `lgtm--foo-bar`"
-- A global colliding with the prelude.
#guard match extractProgram { allRoots := true } [] { funcDecls := [fd "listIndex" (.intLit 1)] } with
  | .ok _ => false
  | .error m => m == "functions: `prelude function lgtm--list-index` and `function listIndex` both \
      map to the elisp name `lgtm--list-index`"

/-! ## Docstrings -/

#guard (formatDocstring "x" [("newContent", "NEW-CONTENT")]
    "Set the `newContent` of a comment's `body`. Don't quote 'this' or `\\x`.\n\n\
    A second paragraph that goes on and on and on and on and on and on and on and on and on and on.\
    \n\n- item one\n- item two\n\n```\nlet x := 'y'\n```").toOption ==
  some "Set the NEW-CONTENT of a comment's `body'.\nDon't quote \\='this' or `\\=\\x'.\n\n\
    A second paragraph that goes on and on and on and on and on and on and on and on\n\
    and on and on.\n\n- item one\n- item two\n\n  let x := \\='y\\='"
-- An empty docstring gets the fallback, and every sentence ends in a period.
#guard (formatDocstring "Extracted." [] "").toOption == some "Extracted."
#guard (formatDocstring "x" [] "Does a thing").toOption == some "Does a thing."
-- Elisp-style quotes are kept and globals are named by their elisp names.
#guard (formatDocstring "x" [] "Calls `helperFn` on `x'." [] [("helperFn", "lgtm--helper-fn")]).toOption ==
  some "Calls `lgtm--helper-fn' on `x'."
-- A verbatim line too long to fit is an error.
#guard (formatDocstring "x" [] ("```\n" ++ String.ofList (List.replicate 90 'a') ++ "\n```")).toBool == false

/-! ## Dropping `unreachable` branches -/

private def unr (t : Ty := .int) : Expression := .unreachable t "never"

-- Error mode keeps the branch and signals.
#guard exErr [("o", .option .int)] (.optionMatch (.varRef "o") (unr) "v" (.varRef "v")) ==
  "(if o\n    (let ((v o))\n      v)\n    (signal 'lgtm-unreachable (list \"never\")))"
-- Option: the value is unwrapped without a test, unboxed or boxed.
#guard ex [("o", .option .int)] (.optionMatch (.varRef "o") (unr) "v" (.plus (.varRef "v") (.intLit 1))) ==
  "(let* ((v o))\n  (+ v 1))"
#guard ex [("o", .option (.list .int))] (.optionMatch (.varRef "o") (unr (.list .int)) "v" (.varRef "v")) ==
  "(let* ((v (car o)))\n  v)"
-- The scrutinee is evaluated even when nothing reads it.
#guard ex [("f", .fn [] (.option .int))]
    (.optionMatch (.app (.varRef "f") []) (unr) "_v" (.intLit 0)) ==
  "(let* ((_v (funcall f)))\n  0)"
#guard ex [("f", .fn [] (.option .int))] (.optionMatch (.app (.varRef "f") []) (.intLit 0) "v" (unr)) ==
  "(progn (funcall f)\n  0)"
-- A local scrutinee that is dropped is kept as used.
#guard ex [("o", .option .int)] (.optionMatch (.varRef "o") (.intLit 0) "v" (unr)) ==
  "(progn (ignore o)\n  0)"
-- List: head and tail without a test; the head may shadow the scrutinee.
#guard ex [("xs", .list .int)]
    (.listMatch (.varRef "xs") (unr) "xs" "rest" (.plus (.varRef "xs") (.prim (.builtin .listLength) [] [.varRef "rest"]))) ==
  "(let ((xs (car xs))\n      (rest (cdr xs)))\n  (+ xs (length rest)))"
#guard ex [("f", .fn [] (.list .int))] (.listMatch (.app (.varRef "f") []) (unr) "h" "t" (.varRef "h")) ==
  "(let* ((lgtm--t0 (funcall f))\n       (h (car lgtm--t0)))\n  h)"
#guard ex [("f", .fn [] (.list .int))] (.listMatch (.app (.varRef "f") []) (.intLit 0) "h" "t" (unr)) ==
  "(progn (funcall f)\n  0)"
-- Except: the payload of the remaining side.
#guard ex [("e", .except .string .int)] (.exceptMatch (.varRef "e") "m" (unr) "v" (.varRef "v")) ==
  "(let* ((v (aref e 1)))\n  v)"
#guard ex [("e", .except .string .int)]
    (.exceptMatch (.varRef "e") "m" (.prim (.builtin .stringLength) [] [.varRef "m"]) "v" (unr)) ==
  "(let* ((m (aref e 1)))\n  (length m))"
-- Inductive: one alternative left is destructured without a test, more stay a `pcase`.
#guard ex [("c", .ind "Color")]
    (.indMatch (.varRef "c") [("Red", [], unr), ("Rgb", ["r", "g", "b"], .varRef "g")]) ==
  "(let ((g (aref c 2)))\n  g)"
#guard ex [("c", .ind "Color")]
    (.indMatch (.varRef "c") [("Red", [], .intLit 0), ("Rgb", ["r", "g", "b"], unr)]) ==
  "(progn (ignore c)\n  0)"
#guard ex [("x", .ind "Tri")]
    (.indMatch (.varRef "x") [("A", [], .intLit 0), ("B", ["n"], unr), ("C", [], .intLit 2)]) ==
  "(pcase x\n  ('lgtm--tri-a\n   0)\n  ('lgtm--tri-c\n   2))"
-- `if`: the condition is still evaluated.
#guard ex [("p", .fn [] .bool)] (.ite (.app (.varRef "p") []) (unr) (.intLit 1)) ==
  "(progn (funcall p)\n  1)"
#guard ex [("b", .bool)] (.ite (.varRef "b") (.intLit 1) (unr)) == "(progn (ignore b)\n  1)"
#guard ex [] (.ite (.boolLit true) (.intLit 1) (unr)) == "1"
-- Every branch unreachable, or an `unreachable` that is not a branch, is an error.
#guard ex [("b", .bool)] (.ite (.varRef "b") (unr) (unr)) ==
  "error: both branches of an `if` are `unreachable`"
#guard ex [("c", .ind "Color")] (.indMatch (.varRef "c") [("Red", [], unr), ("Rgb", ["r", "g", "b"], unr)]) ==
  "error: every alternative of a match is `unreachable`"
#guard ex [] (.plus (.intLit 1) (unr)) ==
  "error: `unreachable` (\"never\") is not a branch of a match or `if`, so it cannot be dropped"

/-! ## Guarantee checks -/

private def opt : Ty := .option .int

/-- A function of one `option int` that unwraps it, `unreachable` on `none`. -/
private def unwrapper (name : String) (isPublic : Bool := false) : FuncDecl :=
  { docstring := "Unwrap.", name, isPublic, parameters := [("o", opt)], resultType := .int,
    body := .optionMatch (.varRef "o") (unr) "v" (.varRef "v") }

private def caller (name : String) (callee : String) (isPublic : Bool := false) : FuncDecl :=
  { docstring := "Call.", name, isPublic, parameters := [("o", opt)], resultType := .int,
    body := .app (.varRef callee) [.varRef "o"] }

private def FuncDecl.setPublic (d : FuncDecl) : FuncDecl := { d with isPublic := true }

private def thm (n : String) (hyps : List String := []) : GuaranteeThm := { name := n, hypotheses := hyps }

private def guarded (f : String) (hyps : List String := []) : String × GuaranteeInfo :=
  (f, { progress := [thm s!"{f}.progress" hyps], result := [thm s!"{f}.progress" hyps] })

private def checkErr (g : Guarantees) (p : Program) (opts : ExtractOptions := {}) : String :=
  match extractProgram opts g p with
  | .ok _ => "ok"
  | .error m => m

-- A public function needs both theorems.
#guard checkErr [] { funcDecls := [caller "api" "api" true] } ==
  "the guarantee checks failed:\n  public function 'api' needs both a progress \
    theorem (@[lgtm_progress]) and a result theorem (@[lgtm_result])"
#guard checkErr [("api", { progress := [thm "p"] })] { funcDecls := [{ unwrapper "api" true with }] } ==
  "the guarantee checks failed:\n  public function 'api' needs both a progress \
    theorem (@[lgtm_progress]) and a result theorem (@[lgtm_result])\n  'api' contains \
    `unreachable` but is not covered: it has no result theorem (@[lgtm_result]) and it is public"
-- Guarded, and covered through a guarded caller.
#guard checkErr [guarded "api"] { funcDecls := [unwrapper "helper", caller "api" "helper" true] } == "ok"
#guard checkErr [guarded "helper"] { funcDecls := [unwrapper "helper"] } == "ok"
-- Unreachable from the public functions: not extracted, so not checked.
#guard checkErr [] { funcDecls := [unwrapper "helper"] } == "ok"
#guard checkErr [guarded "api"] { funcDecls := [unwrapper "helper", caller "api" "helper" true,
    caller "other" "helper"] } == "ok"
-- As a root it must be guarded.
#guard checkErr [] { funcDecls := [unwrapper "helper"] } { allRoots := true } ==
  "the guarantee checks failed:\n  'helper' contains `unreachable` but is not \
    covered: it has no progress or result theorem and it is an extraction root"
-- So must an exported one, which needs nothing more.
#guard checkErr [] { funcDecls := [{ unwrapper "helper" with isExported := true }] } ==
  "the guarantee checks failed:\n  'helper' contains `unreachable` but is not \
    covered: it has no progress or result theorem and it is an extraction root"
#guard checkErr [] { funcDecls := [{ caller "helper" "helper" with isExported := true }] } == "ok"
-- Called by something not covered.
#guard checkErr [guarded "api"] { funcDecls := [unwrapper "helper", caller "api" "helper" true,
    caller "other" "helper", caller "api2" "other" true] } ==
  "the guarantee checks failed:\n  public function 'api2' needs both a progress \
    theorem (@[lgtm_progress]) and a result theorem (@[lgtm_result])\n  'helper' contains \
    `unreachable` but is not covered: it has no progress or result theorem and not every caller is \
    covered: 'other'"
-- Calls within a recursive group are not entries: the group is covered by its covered callers.
private def loop (name callee : String) : FuncDecl :=
  { unwrapper name with
    body := .optionMatch (.varRef "o") (unr) "v" (.app (.varRef callee) [.varRef "o"]) }
#guard checkErr [guarded "api"] { funcDecls := [loop "loop" "loop", caller "api" "loop" true] } == "ok"
#guard checkErr [guarded "api"]
    { funcDecls := [loop "a" "b", loop "b" "a", caller "api" "a" true] } == "ok"
-- Entered through a guarded member that is public.
#guard checkErr [guarded "a"] { funcDecls := [loop "a" "b" |>.setPublic, loop "b" "a"] } == "ok"
-- A group cannot justify itself (the least fixpoint): with no theorems, a reachable one is rejected.
#guard checkErr [] { funcDecls := [loop "loop" "loop" |>.setPublic] } ==
  "the guarantee checks failed:\n  public function 'loop' needs both a progress \
    theorem (@[lgtm_progress]) and a result theorem (@[lgtm_result])\n  'loop' contains \
    `unreachable` but is not covered: it has no progress or result theorem and it is public"
#guard checkErr [] { funcDecls := [loop "a" "b" |>.setPublic, loop "b" "a"] } ==
  "the guarantee checks failed:\n  public function 'a' needs both a progress \
    theorem (@[lgtm_progress]) and a result theorem (@[lgtm_result])\n  'a' contains \
    `unreachable` but is not covered: it has no progress or result theorem and it is public\n  \
    'b' contains `unreachable` but is not covered: it has no progress or result theorem and not \
    every entry to its recursive group ('a', 'b') is covered: 'a'"
#guard checkErr [] { funcDecls := [loop "a" "b", loop "b" "a"] } { allRoots := true } ==
  "the guarantee checks failed:\n  'a' contains `unreachable` but is not \
    covered: it has no progress or result theorem and it is an extraction root\n  'b' contains \
    `unreachable` but is not covered: it has no progress or result theorem and it is an \
    extraction root"
-- An `unreachable` that is not a branch.
#guard checkErr [guarded "f"] { funcDecls := [{ unwrapper "f" true with body := .plus (.intLit 1) (unr) }] } ==
  "the guarantee checks failed:\n  in 'f': `unreachable` (\"never\") is not a \
    branch of a match or `if`, so it cannot be dropped"
-- A closure holding an `unreachable` may outlive the call: returned, or given to a callback.
private def closure : Expression :=
  .lam [("x", opt)] (.optionMatch (.varRef "x") (unr) "v" (.varRef "v"))
#guard checkErr [guarded "f"] { funcDecls := [{ unwrapper "f" true with
    resultType := .fn [opt] .int, body := closure }] } ==
  "the guarantee checks failed:\n  in 'f': an `unreachable` under a `fun` may be \
    reached after the call returns, since the result type (option int) -> int can hold a function"
#guard checkErr [guarded "f"] { funcDecls := [{ unwrapper "f" true with
    parameters := [("cb", .fn [.fn [opt] .int] .int)], body := .app (.varRef "cb") [closure] }] } ==
  "the guarantee checks failed:\n  in 'f': an `unreachable` under a `fun` may be \
    reached after the call returns, since a value of type (option int) -> int is passed to a callback"
-- Used where it is made, it is covered.
#guard checkErr [guarded "f"] { funcDecls := [{ unwrapper "f" true with
    body := .app closure [.varRef "o"] }] } == "ok"
-- Error mode needs no theorems.
#guard (extractProgram { unreachableAsError := true } [] { funcDecls := [unwrapper "api" true] }).isOk
-- A public function returning a `State` needs a well-formedness theorem.
private def stateDecl : StructDecl := { name := "State", fields := [] }
private def stateFn (resultType : Ty) (body : Expression) : FuncDecl :=
  { docstring := "Keep.", name := "keep", isPublic := true,
    parameters := [("s", .struct "State")], resultType, body }
#guard checkErr [guarded "keep"]
    { structDecls := [stateDecl], funcDecls := [stateFn (.struct "State") (.varRef "s")] } ==
  "the guarantee checks failed:\n  public function 'keep' returns a State, so it needs a theorem \
    that the State is well formed (@[lgtm_well_formed])"
#guard checkErr [guarded "keep"]
    { structDecls := [stateDecl],
      funcDecls := [stateFn (.except .string (.tuple [.struct "State", .int]))
        (.exceptOk .string (.tupleNew [.varRef "s", .intLit 0]))] } ==
  "the guarantee checks failed:\n  public function 'keep' returns a State, so it needs a theorem \
    that the State is well formed (@[lgtm_well_formed])"
#guard checkErr [("keep", { progress := [thm "p"], result := [thm "p"], wellFormed := [thm "w"] })]
    { structDecls := [stateDecl], funcDecls := [stateFn (.struct "State") (.varRef "s")] } == "ok"
-- Not needed for a result with no `State` in it.
#guard checkErr [guarded "keep"]
    { structDecls := [stateDecl], funcDecls := [stateFn .int (.intLit 0)] } == "ok"

/-! ## The guarantee paragraph -/

private def docOf (opts : ExtractOptions) (g : Guarantees) (p : Program) : Option String :=
  match extractProgram opts g p with
  | .ok forms => forms.findSome? fun
      | .block (.atom "defun" :: _) _ (.string d :: _) => some d
      | _ => none
  | .error _ => none

#guard docOf {} [guarded "api" ["o ≠ none", "Value.HasType td o (Ty.option Ty.int)"]]
    { funcDecls := [unwrapper "api" true] } ==
  some "Unwrap.\n\nGuarantee: the theorem `api.progress' proves that it does not get stuck and\n\
    returns a value, assuming:\n\n- O ≠ none\n- Value.HasType td O (Ty.option Ty.int)\n\n\
    There, td and gs are the model's types and functions, and any other variable\n\
    that is not a parameter stands for some value. Outside these preconditions the\n\
    behaviour is unspecified: `unreachable' branches were dropped."
#guard docOf { unreachableAsError := true } [guarded "api"] { funcDecls := [unwrapper "api" true] } ==
  some "Unwrap.\n\nGuarantee: the theorem `api.progress' proves that it does not get stuck and\n\
    returns a value, for every argument."
#guard docOf { unreachableAsError := true } [guarded "api" ["o ≠ none"]]
    { funcDecls := [unwrapper "api" true] } ==
  some "Unwrap.\n\nGuarantee: the theorem `api.progress' proves that it does not get stuck and\n\
    returns a value, assuming:\n\n- O ≠ none\n\n\
    There, td and gs are the model's types and functions, and any other variable\n\
    that is not a parameter stands for some value. Outside them an `unreachable'\n\
    branch may signal `lgtm-unreachable'."
