module

import Lgtm.Model.Program
meta import Lgtm.Model.Program
meta import Lean

/-! # The type checker run over the model

Checks that:

1. Every declaration type checks.
2. Declaration names are unique.
3. Every model declaration is included in `modelProgram`. -/

/-! ## Every declaration type checks

Each `lgtm` command already checks its body against the declarations in scope.  This checks the
whole program, catching duplicate names across modules and forward references.

`run_meta` rather than `#guard` so a failure reports the checker's message.  The proof-term version
is `modelProgram.check_eq_ok` in `Lgtm.Model.WellTyped`. -/

run_meta do
  match modelProgram.check with
  | .ok _ => pure ()
  | .error m => Lean.throwError m

/-! ## No two declarations share a name -/

example : modelProgram.NamesUnique := by decide
example : modelProgram.StructNamesUnique := by decide
example : modelProgram.InductiveNamesUnique := by decide

/-! ## Every declaration is one `modelProgram` collects -/

open Lean

/-- Whether `c` was defined in one of the model's modules (`none` for this module). -/
private meta def isModelConst (env : Environment) (c : Name) : Bool :=
  match (env.getModuleIdxFor? c).map fun i => env.header.moduleNames[i.toNat]! with
  | some m => (`Lgtm.Model).isPrefixOf m
  | none => false

/-- Every constant of type `StructDecl`, `InductiveDecl` or `FuncDecl` the model's modules define,
found independently of the per-module lists. -/
private meta def modelIrDecls (env : Environment) : Array Name := Id.run do
  let mut out := #[]
  for i in [0:env.header.moduleNames.size] do
    if (`Lgtm.Model).isPrefixOf env.header.moduleNames[i]! then
      out := out ++ env.header.moduleData[i]!.constNames.filter fun c =>
        match env.find? c with
        | some ci => [``StructDecl, ``InductiveDecl, ``FuncDecl].any ci.type.isConstOf
        | none => false
  return out

/-- The model constants reachable from `root`'s definition.  Expansion stops at constants outside the
model's modules. -/
private meta partial def mentionedUnder (env : Environment) (seen : NameSet) (root : Name) :
    NameSet :=
  if seen.contains root || !isModelConst env root then seen
  else
    let seen := seen.insert root
    match (env.find? root).bind ConstantInfo.value? with
    | some v => v.getUsedConstants.foldl (init := seen) (mentionedUnder env)
    | none => seen

/-- The IR declarations of the model that `root` does not reach. -/
private meta def unlistedUnder (root : Name) : CoreM (Array Name) := do
  let env ← getEnv
  let listed := mentionedUnder env {} root
  return (modelIrDecls env).filter fun c => !listed.contains c

run_meta do
  let missing ← unlistedUnder ``modelProgram
  unless missing.isEmpty do
    Lean.throwError m!"the model declares {missing.size} declaration(s) that `modelProgram` does \
      not collect, so nothing type checks them: {missing}.\n\nAdd each to the list for its kind in \
      the module that declares it, and the module's lists to `modelProgram` — see the \
      \"Adding a module\" section of `Lgtm.Model.Program`."

/-! The check is not vacuous: run from one list instead of `modelProgram`, it reports the other
lists' declarations. -/

run_meta do
  if (← unlistedUnder ``Model.Basic.structDecls).isEmpty then
    Lean.throwError "the completeness check above reports nothing even run over one list of \
      declarations, so it would report nothing over a `modelProgram` missing a whole module"
