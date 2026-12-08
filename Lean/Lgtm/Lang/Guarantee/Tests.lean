module

public import LgtmDeepLean.Lang.Guarantee
public import LgtmDeepLean.Lang.Progress
public import LgtmDeepLean.Model.Basic.WellFormed
meta import LgtmDeepLean.Lang.Syntax
meta import LgtmDeepLean.Lang.Guarantee

/-! # Tests for `@[lgtm_progress]`, `@[lgtm_result]` and `@[lgtm_well_formed]` -/

open Lean

public section

@[lgtm] def gtPair (a : int) (b : int) : int := a + b

/-- What the attributes recorded for `gtPair`, as `(role, theorem, hypotheses)`. -/
meta def gtPairEntries : CoreM (List (String × Name × List String)) := do
  return (← getGuaranteeEntries).filterMap fun e =>
    if e.irName == "gtPair" then
      some (match e.role with | .progress => "progress" | .result => "result" | .wellFormed => "wellFormed",
        e.theoremName, e.hypotheses)
    else none

-- Both roles on one theorem; the hypotheses are its `Prop` binders.
@[lgtm_progress, lgtm_result]
theorem gtPair.both {td : TypeDecls} {gs : Globals} {a b : Value} (_ha : a = .int 1) (hf : False) :
    ¬Stuck td (gtPair.callEnv gs [a, b]) gtPair.body ∧ ∃ v, gtPair.Apply td gs [a, b] v :=
  hf.elim

-- A result under further conjuncts and at a value other than the bound variable.
@[lgtm_result]
theorem gtPair.result {td : TypeDecls} {gs : Globals} {a b : Value} (hf : False) :
    True ∧ ∃ n, gtPair.Apply td gs [a, b] (.int n) ∧ n = n :=
  hf.elim

/-- info: [("progress", `gtPair.both, ["a = Value.int 1", "False"]),
 ("result", `gtPair.both, ["a = Value.int 1", "False"]),
 ("result", `gtPair.result, ["False"])] -/
#guard_msgs in
run_meta do
  let es : List (String × Name × List String) ← gtPairEntries
  logInfo m!"{repr es}"

/-- error: the conclusion of 'gtPair.noConjunct' has no conjunct of the form `¬Stuck td (FuncDecl.callEnv F gs args) (FuncDecl.body F)` -/
#guard_msgs in
@[lgtm_progress]
theorem gtPair.noConjunct {td : TypeDecls} {gs : Globals} {a b : Value} (hf : False) :
    ∃ v, gtPair.Apply td gs [a, b] v :=
  hf.elim

/-- error: every argument in 'gtPair.fixedArg' must be a variable the theorem quantifies over, not `Value.int 0` -/
#guard_msgs in
@[lgtm_result]
theorem gtPair.fixedArg {td : TypeDecls} {gs : Globals} {a : Value} (hf : False) :
    ∃ v, gtPair.Apply td gs [a, .int 0] v :=
  hf.elim

/-- error: the arguments in 'gtPair.repeated' must be distinct variables -/
#guard_msgs in
@[lgtm_result]
theorem gtPair.repeated {td : TypeDecls} {gs : Globals} {a : Value} (hf : False) :
    ∃ v, gtPair.Apply td gs [a, a] v :=
  hf.elim

/-- error: 'gtPair' takes 2 argument(s), but 'gtPair.short' gives it 1 -/
#guard_msgs in
@[lgtm_result]
theorem gtPair.short {td : TypeDecls} {gs : Globals} {a : Value} (hf : False) :
    ∃ v, gtPair.Apply td gs [a] v :=
  hf.elim

/-- error: the arguments in 'gtPair.notLiteral' must be a list literal of variables, not `as` -/
#guard_msgs in
@[lgtm_result]
theorem gtPair.notLiteral {td : TypeDecls} {gs : Globals} {as : List Value} (hf : False) :
    ∃ v, gtPair.Apply td gs as v :=
  hf.elim

-- The body read in `¬Stuck` must be the same function's.
@[lgtm] def gtOther (a : int) (b : int) : int := a

/-- error: the conclusion of 'gtPair.otherBody' has no conjunct of the form `¬Stuck td (FuncDecl.callEnv F gs args) (FuncDecl.body F)` -/
#guard_msgs in
@[lgtm_progress]
theorem gtPair.otherBody {td : TypeDecls} {gs : Globals} {a b : Value} (hf : False) :
    ¬Stuck td (gtPair.callEnv gs [a, b]) gtOther.body :=
  hf.elim

-- A `FuncDecl` no `lgtm` command declared.
def gtPlain : FuncDecl :=
  { docstring := "", name := "gtPlain", parameters := [], body := .intLit 0, resultType := .int }

/-- error: 'gtPlain' is not a function an `@[lgtm] def` declared -/
#guard_msgs in
@[lgtm_result]
theorem gtPlain.result {td : TypeDecls} {gs : Globals} (hf : False) :
    ∃ v, gtPlain.Apply td gs [] v :=
  hf.elim

/-- error: a guarantee must be a theorem, but 'gtPair.notThm' is not one -/
#guard_msgs in
@[lgtm_result]
def gtPair.notThm : Nat := 0

/-! ## `@[lgtm_well_formed]` -/

@[lgtm] def gtState (s : int) : except string int := ok(s) : string

-- The `Apply` hypothesis is not a precondition; the result may wrap the state.
@[lgtm_well_formed]
theorem gtState.wellFormed {td : TypeDecls} {gs : Globals} {state s : Value}
    (hf : False) (_h : gtState.Apply td gs [state] (.except (.ok s))) :
    True ∧ State.WellFormed td s :=
  hf.elim

/-- info: [(GuaranteeRole.wellFormed, `gtState.wellFormed, ["False"])] -/
#guard_msgs in
run_meta do
  let es := (← getGuaranteeEntries).filterMap fun e =>
    if e.irName == "gtState" then some (e.role, e.theoremName, e.hypotheses) else none
  logInfo m!"{repr es}"

/-- error: 'gtState.unrelated' has no hypothesis `FuncDecl.Apply F td gs args r` for a conjunct `State.WellFormed td s` of its conclusion, with `s` a variable occurring in `r` -/
#guard_msgs in
@[lgtm_well_formed]
theorem gtState.unrelated {td : TypeDecls} {gs : Globals} {state s v : Value}
    (hWF : State.WellFormed td s) (_h : gtState.Apply td gs [state] v) :
    State.WellFormed td s :=
  hWF

/-- error: 'gtState.noApply' has no hypothesis `FuncDecl.Apply F td gs args r` for a conjunct `State.WellFormed td s` of its conclusion, with `s` a variable occurring in `r` -/
#guard_msgs in
@[lgtm_well_formed]
theorem gtState.noApply {td : TypeDecls} {s : Value} (hWF : State.WellFormed td s) :
    State.WellFormed td s :=
  hWF

end
