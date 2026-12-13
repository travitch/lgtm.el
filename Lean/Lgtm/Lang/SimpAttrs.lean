module

public import Lean.Meta.Tactic.Simp.Attr
meta import Lean.Meta.Tactic.Simp.RegisterCommand

/-! # Simp sets

Named `simp` sets.  `register_simp_attr` must be in its own module: the set only exists once the
declaring module is imported. -/

/-- Rewrites for `Env.lookup` through environments built by `FuncDecl.callEnv` and `Env.extend`.
Discharges lookup side conditions by rewriting rather than unfolding into `List.lookup`'s
`if`-chains, so symbolic arguments do not cause case splits. -/
register_simp_attr lgtm_env
