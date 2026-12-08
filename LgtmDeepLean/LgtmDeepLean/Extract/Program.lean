module

public import LgtmDeepLean.Lang.TypeCheck
public import LgtmDeepLean.Extract.CallGraph
public import LgtmDeepLean.Extract.Coverage
public import LgtmDeepLean.Extract.Docstring
public import LgtmDeepLean.Extract.Expr

/-! # Declarations and the extracted file -/

@[expose] public section

namespace Extract

/-- The runtime support every extracted file starts with. -/
def prelude : String := include_str "prelude.el"

/-- The names the prelude defines with a top-level form starting `opener` (e.g. `"(defun "`). -/
def preludeNames (opener : String) : List String :=
  (prelude.splitOn "\n").filterMap fun l =>
    if l.startsWith opener then some ((l.drop opener.length).takeWhile (· != ' ')).toString
    else none

def fileName : String := "lgtm-core-lean.el"
def featureName : String := "lgtm-core-lean"

def _root_.StructDecl.elispName (sd : StructDecl) : String := globalName sd.isPublic sd.name
def _root_.InductiveDecl.elispName (d : InductiveDecl) : String := globalName d.isPublic d.name
def _root_.FuncDecl.elispName (d : FuncDecl) : String := globalName d.isPublic d.name

/-- Every function the file defines, each with what defines it, for the injectivity check. -/
def functionNamespace (p : Program) : List (String × String) :=
  (preludeNames "(defun ").map (fun n => (s!"prelude function {n}", n)) ++
  p.structDecls.flatMap (fun sd =>
    let el := sd.elispName
    [(s!"constructor of struct {sd.name}", structCtorName el),
     (s!"keyword constructor of struct {sd.name}", structKeywordCtorName el),
     (s!"predicate of struct {sd.name}", el ++ "-p")] ++
    sd.fields.map fun (f, _) => (s!"accessor of {sd.name}.{f}", structAccessorName el f)) ++
  p.funcDecls.map fun d => (s!"function {d.name}", d.elispName)

/-- Every variable the file defines. -/
def variableNamespace (p : Program) : List (String × String) :=
  (preludeNames "(defconst ").map (fun n => (s!"prelude constant {n}", n)) ++
  p.structDecls.map (fun sd => (s!"tag list of struct {sd.name}", s!"cl-struct-{sd.elispName}-tags")) ++
  p.inductiveDecls.map fun d => (s!"constructor list of inductive {d.name}", d.elispName ++ "-constructors")

/-- Every symbol the file uses as a tag or a type name. -/
def symbolNamespace (p : Program) : List (String × String) :=
  (preludeNames "(define-error '").map (fun n => (s!"prelude error {n}", n)) ++
  [("except tag ok", "lgtm-except-ok"), ("except tag error", "lgtm-except-error")] ++
  p.structDecls.map (fun sd => (s!"struct {sd.name}", sd.elispName)) ++
  p.inductiveDecls.flatMap fun d =>
    d.constructors.map fun (c, _) => (s!"constructor {d.name}.{c}", ctorTagName d.elispName c)

def structForm (sd : StructDecl) : SExpr :=
  let el := sd.elispName
  let fields := sd.fields.map fun (f, _) => kebab f
  .block [.atom "cl-defstruct",
      .list [.atom el, .list [.atom ":constructor", .atom (structCtorName el), .list (fields.map .atom)],
        .list [.atom ":constructor", .atom (structKeywordCtorName el)],
        .list [.atom ":copier", .atom "nil"]]] 2
    (.string s!"Extracted from the LGTM model structure `{sd.name}'." ::
      fields.map fun f => .list [.atom f, .atom "nil", .atom ":read-only", .atom "t"])

def inductiveForms (d : InductiveDecl) : List SExpr :=
  let el := d.elispName
  let ctorLine (c : String) (ts : List Ty) : String :=
    let tag := ctorTagName el c
    if ts.isEmpty then s!"  {tag}" else s!"  [{tag} {String.intercalate " " (ts.map (s!"<{·}>"))}]"
  [.comment (String.intercalate "\n"
      (s!"Inductive {d.name}:" :: d.constructors.map fun (c, ts) => ctorLine c ts)),
   .block [.atom "defconst", .atom (el ++ "-constructors"),
      .raw ("'" ++ (SExpr.list (d.constructors.map fun (c, _) => .atom (ctorTagName el c))).render)] 2
    [.string s!"Constructor tags of the LGTM model inductive `{d.name}'."]]

/-- The guarantee paragraph of `d`'s docstring, if it is guarded. -/
def guaranteeParagraph (opts : ExtractOptions) (g : Guarantees) (d : FuncDecl) : Option String :=
  let i := g.info d.name
  if i.guarded then
    let thms (ts : List GuaranteeThm) := ts.map fun t => (t.name, t.hypotheses)
    some (guaranteeNote (thms i.progress) (thms i.result) (!opts.unreachableAsError))
  else none

/-- The `defun` for `d`. -/
def funcForm (opts : ExtractOptions) (g : Guarantees) (td : TypeDecls) (gs : Globals)
    (scope : Scope) (d : FuncDecl) : Except String SExpr := do
  let xs := d.parameters.map (·.1)
  checkInjective s!"locals of '{d.name}'"
    ((xs ++ d.body.binders).map fun x => (x, localName x))
  ExtractM.run' do
    let names ← binderNames xs d.body
    let body ← try extractExpr opts td (d.parameters ++ Globals.types gs) (scope.bind xs) d.body
      catch m => throw s!"in '{d.name}': {m}"
    let doc ← liftExcept ((funcDocstring d names scope.globals (guaranteeParagraph opts g d)).mapError
      fun m => s!"in '{d.name}': {m}")
    return .block [.atom "defun", .atom d.elispName, .list (names.map .atom)] 2 [.string doc, body]

/-- The forms of the extracted file for `p`.

Fails on a program that does not type check, on two names with the same elisp name, on a
docstring that cannot be laid out and, in the default mode, which drops `unreachable` branches, on
a violation of the guarantee checks (`checkGuarantees`).  Error mode skips those
checks: it translates `unreachable` as a signal.

Only the functions reachable from the roots (`extractionRoots`, or all with `allRoots`) are
extracted and checked; every type is. -/
def extractProgram (opts : ExtractOptions) (g : Guarantees) (p : Program) :
    Except String (List SExpr) := do
  p.check
  let roots := if opts.allRoots then p.funcDecls.map (·.name) else extractionRoots p
  let p := p.restrictTo (reachableFrom p roots)
  checkInjective "globals" (p.funcDecls.map fun d => (d.name, d.elispName))
  checkInjective "structs" (p.structDecls.map fun d => (d.name, d.elispName))
  checkInjective "inductives" (p.inductiveDecls.map fun d => (d.name, d.elispName))
  for sd in p.structDecls do
    checkInjective s!"fields of struct '{sd.name}'" (sd.fields.map fun (f, _) => (f, kebab f))
  for d in p.inductiveDecls do
    checkInjective s!"constructors of inductive '{d.name}'"
      (d.constructors.map fun (c, _) => (c, kebab c))
  -- Elisp keeps functions, variables and symbols used as data apart, so names may repeat across
  -- them (e.g. the accessor of `Comment.ref` and the struct `CommentRef`).
  checkInjective "functions" (functionNamespace p)
  checkInjective "variables" (variableNamespace p)
  checkInjective "symbols" (symbolNamespace p)
  if !opts.unreachableAsError && opts.checkGuarantees then checkGuarantees p g roots
  let td := p.typeDecls
  let gs := p.globals
  let scope : Scope := { globals := p.funcDecls.map fun d => (d.name, d.elispName) }
  let funcs ← (topoOrder p).flatten.mapM fun n =>
    match p.funcDecls.find? (·.name == n) with
    | some d => funcForm opts g td gs scope d
    | none => throw s!"no function named '{n}'"
  return [
    .raw s!";;; {fileName} --- Extracted LGTM core  -*- lexical-binding: t; -*-",
    .comment "Generated by `lake exe extract` from the LGTM model.  Do not edit.",
    .raw ";;; Code:",
    .list [.atom "require", quoted "cl-lib"],
    .list [.atom "require", quoted "seq"],
    .raw prelude] ++
    p.structDecls.map structForm ++
    p.inductiveDecls.flatMap inductiveForms ++
    funcs ++
    [.list [.atom "provide", quoted featureName],
     .raw s!";;; {fileName} ends here"]

/-- Extract `p` and write the file to `path`. -/
def writeExtraction (opts : ExtractOptions) (g : Guarantees) (p : Program) (path : System.FilePath) :
    IO Unit := do
  match extractProgram opts g p with
  | .ok forms => IO.FS.writeFile path (renderFile forms)
  | .error m => throw (IO.userError s!"extraction failed: {m}")

end Extract

end
