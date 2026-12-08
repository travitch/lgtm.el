import Lean

/-!
Checks that no declaration in the `LgtmDeepLean` library depends on `sorry` or on any axiom
beyond the standard ones.  Run with `lake exe checkaxioms`.
-/

open Lean

def allowedAxioms : NameSet :=
  NameSet.empty |>.insert ``propext |>.insert ``Classical.choice |>.insert ``Quot.sound

/-- Axioms reachable from `n`, memoized across calls in `cache`. -/
partial def axiomsOf (env : Environment) (n : Name) : StateM (NameMap NameSet) NameSet := do
  if let some s := (← get).find? n then return s
  -- Guard against cycles (e.g. mutual definitions).
  modify (·.insert n {})
  let s ← match env.find? n with
    | none => pure {}
    | some (.axiomInfo _) => pure (NameSet.empty.insert n)
    | some ci => do
      let mut consts := ci.type.getUsedConstants
      if let some v := ci.value? (allowOpaque := true) then
        consts := consts ++ v.getUsedConstants
      if let .inductInfo i := ci then consts := consts ++ i.ctors.toArray
      let mut acc : NameSet := {}
      for c in consts do
        for a in ← axiomsOf env c do acc := acc.insert a
      pure acc
  modify (·.insert n s)
  return s

def main (args : List String) : IO UInt32 := do
  let root := (args.head?.getD "LgtmDeepLean").toName
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := root }] {}
  let isOurs (n : Name) : Bool :=
    match env.getModuleIdxFor? n with
    | some idx => `LgtmDeepLean |>.isPrefixOf env.header.moduleNames[idx.toNat]!
    | none => false
  let decls := env.constants.toList.filterMap fun (n, _) =>
    if isOurs n then some n else none
  let mut cache : NameMap NameSet := {}
  let mut bad : Array (Name × Array Name) := #[]
  for n in decls do
    let (axs, cache') := (axiomsOf env n).run cache
    cache := cache'
    let offending := axs.toArray.filter (!allowedAxioms.contains ·)
    if !offending.isEmpty then bad := bad.push (n, offending)
  if bad.isEmpty then
    IO.println s!"checkaxioms: {decls.length} declarations checked, all use only standard axioms"
    return 0
  for (n, axs) in bad.qsort (·.1.toString < ·.1.toString) do
    IO.eprintln s!"{n}: {axs.toList}"
  IO.eprintln s!"checkaxioms: {bad.size} declarations depend on sorry or non-standard axioms"
  return 1
