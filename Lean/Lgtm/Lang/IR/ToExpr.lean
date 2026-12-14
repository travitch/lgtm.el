module

public import Lgtm.Lang.IR
public import Lean

/-! # The IR as Lean terms

`ToExpr` instances for the IR.  `Lgtm.Lang.Syntax` elaborates surface syntax into IR values (so it
can check them) and uses these to emit the resulting Lean declarations.

`Lean` is imported publicly because the syntax module imports this `meta`. -/

deriving instance Lean.ToExpr for Ty
deriving instance Lean.ToExpr for StructDecl
deriving instance Lean.ToExpr for InductiveDecl
deriving instance Lean.ToExpr for Builtin
deriving instance Lean.ToExpr for PrimRef
deriving instance Lean.ToExpr for Expression
deriving instance Lean.ToExpr for FuncDecl
