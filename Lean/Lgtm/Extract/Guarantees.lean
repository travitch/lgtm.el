module

public meta import Lean
public meta import LgtmDeepLean.Lang.Guarantee

/-! # Guarantees as extractor input

`lgtm_guarantees%` is the guarantee theorems recorded by `@[lgtm_progress]`, `@[lgtm_result]` and `@[lgtm_well_formed]` in
everything the module using it imports, as a `Guarantees` literal, so `extractProgram` stays pure
and no `.olean` is read at run time.  `modelGuarantees` is in `Extract.ModelGuarantees`. -/

@[expose] public section

namespace Extract

/-- One guarantee theorem: its name and its hypotheses, pretty-printed. -/
structure GuaranteeThm where
  name : String
  hypotheses : List String
  deriving Repr, BEq, Inhabited

/-- The theorems guaranteeing one function. -/
structure GuaranteeInfo where
  progress : List GuaranteeThm := []
  result : List GuaranteeThm := []
  /-- Theorems that a returned state is well formed. -/
  wellFormed : List GuaranteeThm := []
  deriving Repr, BEq, Inhabited

/-- Each guaranteed function's IR name with its theorems. -/
abbrev Guarantees := List (String × GuaranteeInfo)

def Guarantees.info (g : Guarantees) (f : String) : GuaranteeInfo :=
  (g.lookup f).getD {}

/-- Both a progress and a result theorem. -/
def GuaranteeInfo.guarded (i : GuaranteeInfo) : Bool :=
  !i.progress.isEmpty && !i.result.isEmpty

open Lean Elab Term Meta in
meta def guaranteesExpr (es : List GuaranteeEntry) : MetaM Expr := do
  let names := es.foldl (fun acc e => if acc.contains e.irName then acc else acc ++ [e.irName]) []
  let thm (e : GuaranteeEntry) : Expr :=
    mkApp2 (mkConst ``GuaranteeThm.mk) (toExpr e.theoremName.toString) (toExpr e.hypotheses)
  let thms (n : String) (r : GuaranteeRole) : MetaM Expr :=
    mkListLit (mkConst ``GuaranteeThm) ((es.filter fun e => e.irName == n && e.role == r).map thm)
  let pairs ← names.mapM fun n => do
    let info := mkApp3 (mkConst ``GuaranteeInfo.mk) (← thms n .progress) (← thms n .result)
      (← thms n .wellFormed)
    return mkApp4 (mkConst ``Prod.mk [.zero, .zero]) (mkConst ``String)
      (mkConst ``GuaranteeInfo) (toExpr n) info
  mkListLit (mkApp2 (mkConst ``Prod [.zero, .zero]) (mkConst ``String)
    (mkConst ``GuaranteeInfo)) pairs

/-- The guarantees recorded in everything imported. -/
syntax (name := lgtmGuarantees) "lgtm_guarantees%" : term

open Lean Elab Term in
@[term_elab lgtmGuarantees] meta def elabLgtmGuarantees : TermElab := fun _ _ => do
  guaranteesExpr (← getGuaranteeEntries)

end Extract

end
