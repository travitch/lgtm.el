module

public import Lgtm.Lang.IR
public import Lgtm.Lang.TypeCheck
public import Lean

/-! # The declarations in scope

Every declaration the `lgtm` commands have made so far, accumulated as they are elaborated, so each
command can check its own declaration in place rather than waiting for `Program.check`.

## What is in scope [tag:lgtm_scope_prefix]

Imported modules' entries in import order, then the current module's in command order.  Lookups use
`List.lookup` (first match wins) and entries are only appended, so a lookup that succeeded never
changes.  The table a declaration is checked against is thus a prefix of the one `modelProgram`
presents, hence:

* a declaration that type checks here also type checks under `Program.check`;
* a declaration mentioning something declared *after* it fails here but would pass there.  That is
  why `Lgtm.Model.Tests` still checks the whole program, and why `@[lgtm, forward]` exists (for
  mutual recursion).

Name resolution is not covered by the prefix argument: it checks things `Program.check` never looks
at (e.g. whether a struct field's type names a declared type), so this pass is the only check of
those.

## Why an environment extension

A persistent extension is loaded by ordinary `import`, with no bookkeeping.  It also answers whether
`Foo.bar` is an IR name (vs. a field read) without consulting Lean names. -/

open Lean

public inductive IrDecl where
  | st (d : StructDecl)
  | ind (d : InductiveDecl)
  | fn (d : FuncDecl)

/-- A declaration with its IR name and the Lean constant its command generated.  `leanName` is the
goto-definition target for mentions in DSL bodies (see `addIrNameInfo`). -/
public structure LgtmEntry where
  irName : String
  leanName : Name
  decl : IrDecl

/-- `entries` is the state; the other fields are caches derived from it.  All are in declaration
order. -/
public structure LgtmScope where
  entries : List LgtmEntry := []
  structs : Structs := []
  inductives : Inductives := []
  globals : Globals := []
  deriving Inhabited

/-- Appends, so earlier lookups are unaffected [ref:lgtm_scope_prefix]. -/
public def LgtmScope.addEntry (s : LgtmScope) (e : LgtmEntry) : LgtmScope :=
  let s := { s with entries := s.entries ++ [e] }
  match e.decl with
  | .st d => { s with structs := s.structs ++ [(e.irName, d)] }
  | .ind d => { s with inductives := s.inductives ++ [(e.irName, d)] }
  | .fn d => { s with globals := s.globals ++ [(e.irName, d)] }

public def LgtmScope.typeDecls (s : LgtmScope) : TypeDecls where
  ss := s.structs
  is := s.inductives

public def LgtmScope.find? (s : LgtmScope) (irName : String) : Option LgtmEntry :=
  s.entries.find? fun e => e.irName == irName

/-- Every IR name in scope, for typo suggestions. -/
public def LgtmScope.names (s : LgtmScope) : List String :=
  s.entries.map LgtmEntry.irName

public initialize lgtmScopeExt : SimplePersistentEnvExtension LgtmEntry LgtmScope ←
  registerSimplePersistentEnvExtension {
    addEntryFn := LgtmScope.addEntry
    addImportedFn := mkStateFromImportedEntries LgtmScope.addEntry {}
  }

public def getLgtmScope [Monad m] [MonadEnv m] : m LgtmScope := do
  return lgtmScopeExt.getState (← getEnv)

/-- Visible to later commands and to importing modules. -/
public def addLgtmEntry [Monad m] [MonadEnv m] (e : LgtmEntry) : m Unit :=
  modifyEnv fun env => lgtmScopeExt.addEntry env e

/-! ## Suggesting the name that was meant -/

/-- Levenshtein distance between `a` and `b`, or `limit + 1` when the lengths alone rule out
`≤ limit`. -/
public def editDistance (a b : String) (limit : Nat) : Nat :=
  let as := a.toList.toArray
  let bs := b.toList.toArray
  if as.size + limit < bs.size || bs.size + limit < as.size then limit + 1 else
  let row : Array Nat := (Array.range (bs.size + 1))
  Id.run do
    let mut prev := row
    for i in [1 : as.size + 1] do
      let mut cur : Array Nat := #[i]
      for j in [1 : bs.size + 1] do
        let sub := prev[j - 1]! + (if as[i - 1]! == bs[j - 1]! then 0 else 1)
        let del := prev[j]! + 1
        let ins := cur[j - 1]! + 1
        cur := cur.push (min sub (min del ins))
      prev := cur
    return prev[bs.size]!

/-- The closest candidate within a quarter of `name`'s length (clamped to 1..6) edits.  The upper
range allows for renames in long names: `sortThreads` vs `sortThreadLists` is 4 edits. -/
public def closestName? (name : String) (candidates : List String) : Option String :=
  let limit := max 1 (min 6 (name.length / 4))
  let scored := candidates.filterMap fun c =>
    let d := editDistance name c limit
    if d ≤ limit then some (d, c) else none
  match scored with
  | [] => none
  | p :: ps => some (ps.foldl (fun best q => if q.1 < best.1 then q else best) p).2

/-- Appends "did you mean ...?" when `closestName?` finds one. -/
public def withSuggestion (name : String) (candidates : List String) (message : String) : String :=
  match closestName? name candidates with
  | some c => s!"{message}; did you mean '{c}'?"
  | none => message
