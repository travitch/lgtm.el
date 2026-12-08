import LgtmDeepLean.Model.Program
import LgtmDeepLean.Extract
import LgtmDeepLean.Extract.ModelGuarantees
import LgtmDeepLean.Extract.Test.Eq
import LgtmDeepLean.Extract.Test.Templates

/-! # `lake test`: property tests of the extracted elisp

Extracts, in error mode (`unreachableAsError`), the per-form test program and the model (with
every function a root, `allRoots`, so internal functions are tested too), and checks both under
`emacs -Q --batch` against `Program.interpCall`:
* per-form templates (`Extract/Test/Templates.lean`);
* hashmap order: random puts and re-puts, then `toList`;
* every model function on random arguments: a value must be returned (under `eqAt`), an
  `unreachable` must be signalled as `lgtm-unreachable`, and stuck or out-of-fuel cases are
  discarded and counted;
* the model extracted in the default mode, which drops `unreachable` branches, on the same
  arguments, keeping only the cases with a value.

The default-mode checks run on an all-roots extraction with the guarantee checks off, so that branch
dropping is tested on every function.  `lake exe extract`'s default-mode extraction (public roots)
must pass the guarantee checks (`checkGuarantees`) and is byte-compiled; if it fails them, that is
reported and the run fails.

Each extraction is byte-compiled with `byte-compile-error-on-warn` and its compiled form is what is
tested; every local it binds is checked not to be `special-variable-p`.

Environment: `LGTM_TEST_SEED` (default 20261127), `LGTM_TEST_CASES` (cases per function, default
50) and `EMACS` (default `emacs`).  Files are left in `.lake/build/elisp-test/`. -/

open Extract Extract.Test

def fuel : Nat := 10000

def defaultSeed : Nat := 20261127
def defaultCases : Nat := 50

/-- Polymorphic templates are instantiated this many times, at independent random types. -/
def instances : Nat := 4

def testDir : System.FilePath := ".lake" / "build" / "elisp-test"
def harnessSource : System.FilePath := "LgtmDeepLean" / "Extract" / "Test" / "harness.el"
def preludeSource : System.FilePath := "LgtmDeepLean" / "Extract" / "prelude.el"

/-! ## Locals bound by an extraction -/

def sexprElems : SExpr → List SExpr
  | .list xs => xs
  | .block h _ b => h ++ b
  | _ => []

/-- The names a backquoted `pcase` vector pattern binds (`` `[tag ,a ,b] ``). -/
def patternNames (a : String) : List String :=
  if a.startsWith "`[" then
    ((a.splitOn " ").filter (·.startsWith ",")).map fun w =>
      ((w.drop 1).toString.takeWhile (· != ']')).toString
  else []

/-- Every symbol a `let`, `let*`, `lambda`, `defun` or `pcase` pattern in `s` binds. -/
partial def collectLocals (s : SExpr) : List String :=
  let atoms (x : SExpr) := (sexprElems x).filterMap fun | .atom a => some a | _ => none
  let binds (x : SExpr) := (sexprElems x).filterMap fun | .list (.atom a :: _) => some a | _ => none
  let es := sexprElems s
  let here := match es with
    | .atom "let" :: bs :: _ | .atom "let*" :: bs :: _ => binds bs
    | .atom "lambda" :: ps :: _ => atoms ps
    | .atom "defun" :: _ :: ps :: _ => atoms ps
    | _ => []
  let pat := match s with
    | .atom a => patternNames a
    | _ => []
  here ++ pat ++ es.flatMap collectLocals

/-! ## Checks -/

def thunk (e : SExpr) : SExpr := .list [.atom "lambda", .list [], e]

/-- Outcome counts for one function. -/
structure Tally where
  name : String
  values : Nat := 0
  unreachables : Nat := 0
  discarded : Nat := 0

/-- The check of a call of `elName` on `args`, or `none` for a discarded outcome. -/
def checkFor (td : TypeDecls) (property : String) (case : Nat) (irName elName : String)
    (ps : List Ty) (rt : Ty) (args : List Value) : Outcome → Except String (Option SExpr)
  | .value v => do
    let call ← callForm
    return some (.list [.atom "lgtm-test--check", .string property, .number case, .string irName,
      inputs, thunk (← v.toElisp td false rt), thunk call, ← eqAt td rt])
  | .unreachable _ => do
    return some (.list [.atom "lgtm-test--check-unreachable", .string property, .number case,
      .string irName, inputs, thunk (← callForm)])
  | _ => .ok none
where
  inputs : SExpr := .string (", ".intercalate (args.map Value.show))
  callForm : Except String SExpr := do
    if ps.length != args.length then throw s!"{irName}: wrong number of arguments"
    return .list (.atom elName :: (← (ps.zip args).mapM fun (t, a) => a.toElisp td true t))

/-- `cases` checks of the function `d` of `p`, with arguments from `args`.  With `valuesOnly`, only
the cases with a value are checked. -/
def checksFor (p : Program) (property : String) (cases : Nat) (d : FuncDecl)
    (args : Gen (List Value)) (valuesOnly : Bool := false) : Gen (List SExpr × Tally) := do
  let td := p.typeDecls
  let n := if d.parameters.isEmpty then 1 else cases
  let mut out := #[]
  let mut tally : Tally := { name := d.name }
  for c in [0:n] do
    let as ← args
    let o := p.interpCall fuel d.name as
    let o := if valuesOnly && !(o matches .value _) then .stuck else o
    match o with
    | .value _ => tally := { tally with values := tally.values + 1 }
    | .unreachable _ => tally := { tally with unreachables := tally.unreachables + 1 }
    | _ => tally := { tally with discarded := tally.discarded + 1 }
    let chk ← Gen.liftE ((checkFor td property c d.name (globalName d.isPublic d.name)
      (d.parameters.map (·.2)) d.resultType as o).mapError fun m => s!"{d.name} case {c}: {m}")
    if let some chk := chk then out := out.push chk
  return (out.toList, tally)

/-- How model arguments are drawn: few distinct strings, so refs and server ids collide and lookups
find what they look for. -/
def modelCfg : ValCfg := { strings := ["", "c0", "c1", "s0"], maxLen := 2, depth := 3 }

/-- Types whose values are shared between a case's arguments, so that refs, ids, files and threads
in one argument are found in another. -/
def modelPooled : List Ty :=
  [.struct "CommentRef", .struct "ServerId", .struct "ModifiedFileRef", .struct "CommentThread"]

def refId? : Option Value → Option String
  | some (.struct _ [("id", .string s)]) => some s
  | _ => none

/-- Keep only the children of each `CommentThread` whose ids come after its own (and after its key,
in a map): threads are then acyclic, so `CommentThread.linearize` ends (a cycle would only be
discarded as out of fuel, after an exponential number of steps). -/
partial def acyclicThreads (key : Option String := none) : Value → Value
  | .struct "CommentThread" fvs =>
    let own := refId? (fvs.lookup "value")
    .struct "CommentThread" (fvs.map fun (f, w) =>
      match f, w with
      | "children", .list cs => (f, .list (cs.filter fun c => match refId? (some c) with
        | some s => [own, key].all fun o => o.all (· < s)
        | none => true))
      | _, _ => (f, acyclicThreads none w))
  | .hashmap kvs => .hashmap (kvs.map fun (k, w) => (acyclicThreads none k, acyclicThreads (refId? (some k)) w))
  | .struct n fvs => .struct n (fvs.map fun (f, w) => (f, acyclicThreads none w))
  | .list vs => .list (vs.map (acyclicThreads none))
  | .tuple vs => .tuple (vs.map (acyclicThreads none))
  | .option (some v) => .option (some (acyclicThreads none v))
  | .except (.ok v) => .except (.ok (acyclicThreads none v))
  | .except (.error v) => .except (.error (acyclicThreads none v))
  | .ind n c vs => .ind n c (vs.map (acyclicThreads none))
  | v => v

def modelArgs (d : FuncDecl) : Gen (List Value) := do
  let as ← genArgsPooled modelProgram.typeDecls modelCfg modelPooled (d.parameters.map (·.2))
  return as.map (acyclicThreads none)

def checksFile (name : String) (seed : Nat) (td : TypeDecls) (locals : List String)
    (checks : List SExpr) : Except String String := do
  let reg ← typeRegistry td
  let header :=
    s!";;; {name} --- Generated by ExtractTest.lean.  -*- lexical-binding: t; coding: utf-8 -*-\n"
  let forms : List SExpr :=
    [.list [.atom "setq", .atom "lgtm-test--seed", .number seed]] ++ reg ++
    [.list [.atom "lgtm-test--check-locals", .list [.atom "quote", .list (locals.map .atom)]]] ++
    checks ++ [.list [.atom "lgtm-test--finish"]]
  return header ++ String.join (forms.map fun f => f.render ++ "\n")

/-! ## Emacs -/

def runEmacs (emacs : String) (args : List String) : IO IO.Process.Output := do
  try IO.Process.output { cmd := emacs, args := args.toArray }
  catch _ => pure { exitCode := 127, stdout := "", stderr := "" }

def byteCompile (emacs : String) (file : System.FilePath) : IO Bool := do
  let path ← IO.FS.realPath file
  let r ← runEmacs emacs ["-Q", "--batch", "--eval",
    s!"(progn (setq byte-compile-error-on-warn t) \
       (unless (byte-compile-file \"{escapeLispString path.toString}\") (kill-emacs 1)))"]
  if r.exitCode != 0 then
    IO.print r.stdout
    IO.eprint r.stderr
    IO.eprintln s!"{file} did not byte-compile cleanly."
    return false
  IO.println s!"Byte-compiled {file} with no warnings."
  return true

def runChecks (emacs : String) (code checks : System.FilePath) : IO Bool := do
  IO.println s!"Running {checks} against {code}c .."
  let r ← runEmacs emacs ["-Q", "--batch", "-l", (← IO.FS.realPath (testDir / "harness.el")).toString,
    "-l", (← IO.FS.realPath code).toString ++ "c", "-l", (← IO.FS.realPath checks).toString]
  IO.print r.stdout
  IO.eprint r.stderr
  return r.exitCode == 0

def envNat (var : String) (default : Nat) : IO Nat := do
  match ← IO.getEnv var with
  | some s => match s.trimAscii.toString.toNat? with
    | some n => return n
    | none => throw (IO.userError s!"{var} must be a natural number, not '{s}'")
  | none => return default

def ofExcept {α : Type} (what : String) : Except String α → IO α
  | .ok a => pure a
  | .error m => throw (IO.userError s!"{what}: {m}")

def main : IO UInt32 := do
  let seed ← envNat "LGTM_TEST_SEED" defaultSeed
  let cases ← envNat "LGTM_TEST_CASES" defaultCases
  IO.println s!"LGTM_TEST_SEED={seed} LGTM_TEST_CASES={cases}"
  -- Lake does not track `include_str`, so an edited prelude may not have been rebuilt in.
  if (← IO.FS.readFile preludeSource) != Extract.prelude then
    IO.eprintln s!"the embedded prelude is older than {preludeSource}; remove \
      .lake/build/lib/lean/LgtmDeepLean/Extract/Program.trace and rebuild"
    return 1
  IO.FS.createDirAll testDir
  IO.FS.writeFile (testDir / "harness.el") (← IO.FS.readFile harnessSource)
  let opts : ExtractOptions := { unreachableAsError := true }

  -- The per-form test program, including the hashmap-order functions.
  let (prog, templates) ← ofExcept "building the templates" (Gen.run seed (buildTemplates instances))
  let progForms ← ofExcept "extracting the test program" (extractProgram opts [] prog)
  let formsFile := testDir / "lgtm-test-forms.el"
  IO.FS.writeFile formsFile (renderFile progForms)
  let (formChecks, formTallies) ← ofExcept "generating the per-form checks" <| Gen.run (seed + 1) do
    let rs ← templates.mapM fun t => checksFor prog t.property cases t.decl t.args
    return (rs.flatMap (·.1), rs.map (·.2))

  -- The model, in error mode.
  -- Every function is a root, so internal ones are tested too.
  let modelForms ← ofExcept "extracting the model"
    (extractProgram { opts with allRoots := true } modelGuarantees modelProgram)
  let modelFile := testDir / "lgtm-core-lean.el"
  IO.FS.writeFile modelFile (renderFile modelForms)
  let mtd := modelProgram.typeDecls
  let (modelChecks, modelTallies) ← ofExcept "generating the model checks" <| Gen.run (seed + 2) do
    let rs ← modelProgram.funcDecls.mapM fun d =>
      checksFor modelProgram "model" cases d (modelArgs d)
    return (rs.flatMap (·.1), rs.map (·.2))

  -- The model in the default mode, on the same arguments (same seed), values only.
  -- `lake exe extract`'s extraction is only byte-compiled; the one tested has every function as a
  -- root and no guarantee checks (most functions are neither public nor reachable from one).
  let defaultDir := testDir / "default"
  IO.FS.createDirAll defaultDir
  let extractFile := defaultDir / "lgtm-core-lean.el"
  let defaultError ← match extractProgram {} modelGuarantees modelProgram with
    | .ok forms => do IO.FS.writeFile extractFile (renderFile forms); pure none
    | .error m => do
      if ← extractFile.pathExists then IO.FS.removeFile extractFile
      pure (some m)
  let defaultForms ← ofExcept "extracting the model in the default mode with every function a root"
    (extractProgram { allRoots := true, checkGuarantees := false } modelGuarantees modelProgram)
  let defaultAllDir := testDir / "default-all"
  IO.FS.createDirAll defaultAllDir
  let defaultFile := defaultAllDir / "lgtm-core-lean.el"
  IO.FS.writeFile defaultFile (renderFile defaultForms)
  let (defaultChecks, _) ← ofExcept "generating the default-mode model checks" <|
    Gen.run (seed + 2) do
      let rs ← modelProgram.funcDecls.mapM fun d =>
        checksFor modelProgram "model-default" cases d (modelArgs d) (valuesOnly := true)
      return (rs.flatMap (·.1), rs.map (·.2))

  let dedup (xs : List String) : List String := xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []
  let formsChecksFile := testDir / "checks-forms.el"
  let modelChecksFile := testDir / "checks-model.el"
  let defaultChecksFile := defaultAllDir / "checks-model-default.el"
  IO.FS.writeFile formsChecksFile (← ofExcept "rendering the per-form checks"
    (checksFile "checks-forms.el" seed prog.typeDecls (dedup (progForms.flatMap collectLocals)) formChecks))
  IO.FS.writeFile modelChecksFile (← ofExcept "rendering the model checks"
    (checksFile "checks-model.el" seed mtd (dedup (modelForms.flatMap collectLocals)) modelChecks))
  IO.FS.writeFile defaultChecksFile (← ofExcept "rendering the default-mode model checks"
    (checksFile "checks-model-default.el" seed mtd (dedup (defaultForms.flatMap collectLocals))
      defaultChecks))

  -- Lean-side outcome summary.  A stuck template means a generator bug.
  let mut failed := false
  let stuckTemplates := formTallies.filter (·.discarded > 0)
  for t in stuckTemplates do
    IO.eprintln s!"template {t.name}: {t.discarded} case(s) stuck or out of fuel"
  unless stuckTemplates.isEmpty do failed := true
  let sumBy (f : Tally → Nat) (ts : List Tally) := ts.foldl (· + f ·) 0
  IO.println s!"per-form/hashmap-order: {templates.length} functions, {formChecks.length} checks \
    ({sumBy (·.values) formTallies} values, {sumBy (·.unreachables) formTallies} unreachable)"
  IO.println s!"model: {modelChecks.length} checks; per function (values / unreachable / discarded):"
  for t in modelTallies do
    let total := t.values + t.unreachables + t.discarded
    IO.println s!"  {t.name}: {t.values} / {t.unreachables} / {t.discarded} \
      (discard rate {if total == 0 then 0 else t.discarded * 100 / total}%)"
  IO.println s!"model, default mode: {defaultChecks.length} checks (the value cases above)"
  if let some m := defaultError then
    IO.eprintln s!"FAIL: the default-mode extraction of the model does not pass the guarantee \
      checks, so `lake exe extract` fails.  The default-mode checks still run.\n{m}"

  let emacs := (← IO.getEnv "EMACS").getD "emacs"
  if (← runEmacs emacs ["--version"]).exitCode != 0 then
    IO.eprintln s!"Could not run '{emacs}'.  The elisp tests need emacs on PATH, or the EMACS \
      environment variable naming one."
    return 1
  for f in [formsFile, modelFile, defaultFile] ++ (if defaultError.isNone then [extractFile] else []) do
    unless ← byteCompile emacs f do failed := true
  if failed then
    IO.eprintln s!"Elisp test files left in {testDir} for inspection."
    return 1
  unless ← runChecks emacs formsFile formsChecksFile do failed := true
  unless ← runChecks emacs modelFile modelChecksFile do failed := true
  unless ← runChecks emacs defaultFile defaultChecksFile do failed := true
  if defaultError.isSome then
    IO.eprintln "FAIL: the default-mode extraction of the model does not pass the guarantee \
      checks (see above)."
    failed := true
  if failed then
    IO.eprintln s!"Elisp test files left in {testDir} for inspection."
    return 1
  return 0
