module

public import Lgtm.Lang.Eval
public import Lgtm.Lang.Eval.Unique

/-! # Going wrong

In big-step semantics, "well-typed terms have a value" is false for reasons unrelated to typing:
bodies may diverge (globals can recurse), and `Expression.unreachable` has no `Eval` rule by design.
So progress is stated as `¬Stuck`, where `Stuck` describes going wrong explicitly.

## Rule recipe [tag:stuck_rule_recipe]

Each `Eval` rule's premises, read left to right, give `Stuck` rules:

* *propagation*: one per subexpression the rule evaluates, saying it is stuck.  A branch is only
  mentioned under the premise that selects it (`iteThen`, `iteElse`).
* *mismatch*: one per value shape the rule matches on, saying the value has another shape
  (`iteNotBool`, via `Value.IsBool` and friends).

Forms that only build a value (`structNew`, `indNew`, `tupleNew`) have propagation rules only;
`lam`, literals, `listNil` and `optionNone` have none.

Deliberate omissions: `unreachable` (reaching it is ruled out by proof, not by typing), and a
`structUpdate` naming a missing field (`FieldValues.update` drops it, giving a wrong answer, not
none).

## Status

`Progress` is stated but not proved.  A proof still needs canonical forms for `Value.HasType`,
`ArgsHaveType` rebuilt from argument types, and totality of the comparisons
(`Value.cmp?_isSome_of_orderable`, `Value.beq?_isSome_of_comparable`).  Primitives are handled by
`Stuck.not_prim_of_infer`. -/

/-- Evaluating `e` under `env` reaches a form no `Eval` rule fires on.  Rules follow
[ref:stuck_rule_recipe]. -/
public inductive Stuck (td : TypeDecls) : Env → Expression → Prop where
  | appFn : Stuck td env f → Stuck td env (.app f args)
  | appFnNotClosure : Eval td env f v → ¬v.IsClosure → Stuck td env (.app f args)
  | appArg {args : List Expression} {arg : Expression} :
    arg ∈ args → Stuck td env arg → Stuck td env (.app f args)
  /-- `ArgsHaveType` fails: covers both arity and type mismatch. -/
  |
  appArgs :
    Eval td env f (.closure cbindings cglobals ps body) →
      args.length = vs.length →
      (∀ p ∈ args.zip vs, Eval td env p.1 p.2) → ¬ArgsHaveType td ps vs → Stuck td env (.app f args)
  |
  appBody :
    Eval td env f (.closure cbindings cglobals ps body) →
      args.length = vs.length →
      (∀ p ∈ args.zip vs, Eval td env p.1 p.2) →
      ArgsHaveType td ps vs →
      Stuck td (Env.extend ⟨cbindings, cglobals⟩ ps vs) body → Stuck td env (.app f args)
  | iteCond : Stuck td env c → Stuck td env (.ite c thn els)
  | iteNotBool : Eval td env c v → ¬v.IsBool → Stuck td env (.ite c thn els)
  | iteThen : Eval td env c (.bool true) → Stuck td env thn → Stuck td env (.ite c thn els)
  | iteElse : Eval td env c (.bool false) → Stuck td env els → Stuck td env (.ite c thn els)
  /-- Short-circuiting: the right operand matters only after a `true` left. -/
  | boolAndLeft : Stuck td env l → Stuck td env (.boolAnd l r)
  | boolAndLeftNotBool : Eval td env l v → ¬v.IsBool → Stuck td env (.boolAnd l r)
  | boolAndRight : Eval td env l (.bool true) → Stuck td env r → Stuck td env (.boolAnd l r)
  |
  boolAndRightNotBool :
    Eval td env l (.bool true) → Eval td env r v → ¬v.IsBool → Stuck td env (.boolAnd l r)
  /-- Short-circuiting: the right operand matters only after a `false` left. -/
  | boolOrLeft : Stuck td env l → Stuck td env (.boolOr l r)
  | boolOrLeftNotBool : Eval td env l v → ¬v.IsBool → Stuck td env (.boolOr l r)
  | boolOrRight : Eval td env l (.bool false) → Stuck td env r → Stuck td env (.boolOr l r)
  |
  boolOrRightNotBool :
    Eval td env l (.bool false) → Eval td env r v → ¬v.IsBool → Stuck td env (.boolOr l r)
  | boolNotOperand : Stuck td env e → Stuck td env (.boolNot e)
  | boolNotNotBool : Eval td env e v → ¬v.IsBool → Stuck td env (.boolNot e)
  /-- `Value.beq?` fails on closures and on values of different types; `Ty.comparable` rules this
out statically [ref:comparable_types]. -/
  | equalsLeft : Stuck td env l → Stuck td env (.equals l r)
  | equalsRight : Stuck td env r → Stuck td env (.equals l r)
  |
  equalsIncomparable :
    Eval td env l v₁ → Eval td env r v₂ → Value.beq? v₁ v₂ = none → Stuck td env (.equals l r)
  /-- `Ty.orderable` rules out the incomparable case statically [ref:orderable_types]. -/
  | ltLeft : Stuck td env l → Stuck td env (.lt l r)
  | ltRight : Stuck td env r → Stuck td env (.lt l r)
  |
  ltIncomparable :
    Eval td env l v₁ → Eval td env r v₂ → Value.lt? v₁ v₂ = none → Stuck td env (.lt l r)
  | leLeft : Stuck td env l → Stuck td env (.le l r)
  | leRight : Stuck td env r → Stuck td env (.le l r)
  |
  leIncomparable :
    Eval td env l v₁ → Eval td env r v₂ → Value.le? v₁ v₂ = none → Stuck td env (.le l r)
  | letBound : Stuck td env e → Stuck td env (.let_ x e body)
  |
  letBody :
    Eval td env e v₁ →
      Stuck td ⟨(x, v₁) :: env.bindings, env.globals⟩ body → Stuck td env (.let_ x e body)
  | varRefUnbound : env.lookup x = none → Stuck td env (.varRef x)
  /-- Fields are not checked against the declaration, so extra fields are ill typed, not stuck. -/
  |
  structNewField {fes : List (FieldName × Expression)} {p : FieldName × Expression} :
    p ∈ fes → Stuck td env p.2 → Stuck td env (.structNew name fes)
  /-- The field is looked up in the value, not the declaration. -/
  | structGetOperand : Stuck td env e → Stuck td env (.structGet e f)
  | structGetNotStruct : Eval td env e v → ¬v.IsStruct → Stuck td env (.structGet e f)
  |
  structGetMissing :
    Eval td env e (.struct name fvs) → fvs.lookup f = none → Stuck td env (.structGet e f)
  /-- No rule for a missing field: `FieldValues.update` drops it. -/
  | structUpdateOperand : Stuck td env e → Stuck td env (.structUpdate e fes)
  | structUpdateNotStruct : Eval td env e v → ¬v.IsStruct → Stuck td env (.structUpdate e fes)
  |
  structUpdateField {fes : List (FieldName × Expression)} {p : FieldName × Expression} :
    p ∈ fes → Stuck td env p.2 → Stuck td env (.structUpdate e fes)
  |
  indNewArg {args : List Expression} {arg : Expression} :
    arg ∈ args → Stuck td env arg → Stuck td env (.indNew name c args)
  /-- `indMatchNoAlt` is non-exhaustiveness.  Alternatives are found by name, not position. -/
  | indMatchScrut : Stuck td env scrut → Stuck td env (.indMatch scrut alts)
  | indMatchNotInd : Eval td env scrut v → ¬v.IsInd → Stuck td env (.indMatch scrut alts)
  |
  indMatchNoAlt :
    Eval td env scrut (.ind name c vs) →
      alts.lookup c = none → Stuck td env (.indMatch scrut alts)
  |
  indMatchBody :
    Eval td env scrut (.ind name c vs) →
      alts.lookup c = some (xs, body) →
      Stuck td ⟨xs.zip vs ++ env.bindings, env.globals⟩ body → Stuck td env (.indMatch scrut alts)
  | plusLeft : Stuck td env e₁ → Stuck td env (.plus e₁ e₂)
  | plusLeftNotInt : Eval td env e₁ v → ¬v.IsInt → Stuck td env (.plus e₁ e₂)
  | plusRight : Stuck td env e₂ → Stuck td env (.plus e₁ e₂)
  | plusRightNotInt : Eval td env e₂ v → ¬v.IsInt → Stuck td env (.plus e₁ e₂)
  | minusLeft : Stuck td env e₁ → Stuck td env (.minus e₁ e₂)
  | minusLeftNotInt : Eval td env e₁ v → ¬v.IsInt → Stuck td env (.minus e₁ e₂)
  | minusRight : Stuck td env e₂ → Stuck td env (.minus e₁ e₂)
  | minusRightNotInt : Eval td env e₂ v → ¬v.IsInt → Stuck td env (.minus e₁ e₂)
  | optionSomeInner : Stuck td env e → Stuck td env (.optionSome e)
  /-- Unlike `indMatch`, no missing-case rule: the form carries both cases.  Same for the except and
list matches. -/
  | optionMatchScrut : Stuck td env scrut → Stuck td env (.optionMatch scrut nbody x sbody)
  |
  optionMatchNotOption :
    Eval td env scrut v → ¬v.IsOption → Stuck td env (.optionMatch scrut nbody x sbody)
  |
  optionMatchNone :
    Eval td env scrut (.option none) →
      Stuck td env nbody → Stuck td env (.optionMatch scrut nbody x sbody)
  |
  optionMatchSome :
    Eval td env scrut (.option (some w)) →
      Stuck td ⟨(x, w) :: env.bindings, env.globals⟩ sbody →
      Stuck td env (.optionMatch scrut nbody x sbody)
  | exceptOkInner : Stuck td env e → Stuck td env (.exceptOk ty e)
  | exceptErrorInner : Stuck td env e → Stuck td env (.exceptError ty e)
  /-- An `error` value is a value, not a failure. -/
  | exceptMatchScrut : Stuck td env scrut → Stuck td env (.exceptMatch scrut x ebody y obody)
  |
  exceptMatchNotExcept :
    Eval td env scrut v → ¬v.IsExcept → Stuck td env (.exceptMatch scrut x ebody y obody)
  |
  exceptMatchError :
    Eval td env scrut (.except (.error w)) →
      Stuck td ⟨(x, w) :: env.bindings, env.globals⟩ ebody →
      Stuck td env (.exceptMatch scrut x ebody y obody)
  |
  exceptMatchOk :
    Eval td env scrut (.except (.ok w)) →
      Stuck td ⟨(y, w) :: env.bindings, env.globals⟩ obody →
      Stuck td env (.exceptMatch scrut x ebody y obody)
  /-- Nothing is required of the head's value. -/
  | listConsHead : Stuck td env e₁ → Stuck td env (.listCons e₁ e₂)
  | listConsTail : Stuck td env e₂ → Stuck td env (.listCons e₁ e₂)
  | listConsTailNotList : Eval td env e₂ v → ¬v.IsList → Stuck td env (.listCons e₁ e₂)
  | listMatchScrut : Stuck td env scrut → Stuck td env (.listMatch scrut nbody hd tl cbody)
  |
  listMatchNotList :
    Eval td env scrut v → ¬v.IsList → Stuck td env (.listMatch scrut nbody hd tl cbody)
  |
  listMatchNil :
    Eval td env scrut (.list []) →
      Stuck td env nbody → Stuck td env (.listMatch scrut nbody hd tl cbody)
  |
  listMatchCons :
    Eval td env scrut (.list (w :: ws)) →
      Stuck td ⟨(hd, w) :: (tl, .list ws) :: env.bindings, env.globals⟩ cbody →
      Stuck td env (.listMatch scrut nbody hd tl cbody)
  |
  tupleNewElem {es : List Expression} {e : Expression} :
    e ∈ es → Stuck td env e → Stuck td env (.tupleNew es)
  /-- The index is static, so `tupleGetIndex` depends only on the value's length. -/
  | tupleGetOperand : Stuck td env e → Stuck td env (.tupleGet e i)
  | tupleGetNotTuple : Eval td env e v → ¬v.IsTuple → Stuck td env (.tupleGet e i)
  | tupleGetIndex : Eval td env e (.tuple vs) → vs[i]? = none → Stuck td env (.tupleGet e i)
  /-- After the operands, the implementation runs along calls that answered (as in `EPrim`) and
then hits `.stuck`, calls a non-closure, calls with ill-fitting arguments, or calls a stuck body. -/
  | primUnresolved : r.spec? = none → Stuck td env (.prim r tys args)
  | primArg {args : List Expression} {arg : Expression} :
    arg ∈ args → Stuck td env arg → Stuck td env (.prim r tys args)
  |
  primStuck :
    r.spec? = some s →
      args.length = vs.length →
      (∀ p ∈ args.zip vs, Eval td env p.1 p.2) →
      (∀ c ∈ tr, ArgsHaveType td c.ps c.args) →
      (∀ c ∈ tr, Eval td (Env.extend ⟨c.cb, c.cg⟩ c.ps c.args) c.body c.res) →
      (s.impl vs).Reaches tr .stuck → Stuck td env (.prim r tys args)
  |
  primCallNotClosure :
    r.spec? = some s →
      args.length = vs.length →
      (∀ p ∈ args.zip vs, Eval td env p.1 p.2) →
      (∀ c ∈ tr, ArgsHaveType td c.ps c.args) →
      (∀ c ∈ tr, Eval td (Env.extend ⟨c.cb, c.cg⟩ c.ps c.args) c.body c.res) →
      (s.impl vs).Reaches tr (.call g xs k) → ¬g.IsClosure → Stuck td env (.prim r tys args)
  |
  primCallArgs :
    r.spec? = some s →
      args.length = vs.length →
      (∀ p ∈ args.zip vs, Eval td env p.1 p.2) →
      (∀ c ∈ tr, ArgsHaveType td c.ps c.args) →
      (∀ c ∈ tr, Eval td (Env.extend ⟨c.cb, c.cg⟩ c.ps c.args) c.body c.res) →
      (s.impl vs).Reaches tr (.call (.closure cb cg ps body) xs k) →
      ¬ArgsHaveType td ps xs → Stuck td env (.prim r tys args)
  |
  primCallBody :
    r.spec? = some s →
      args.length = vs.length →
      (∀ p ∈ args.zip vs, Eval td env p.1 p.2) →
      (∀ c ∈ tr, ArgsHaveType td c.ps c.args) →
      (∀ c ∈ tr, Eval td (Env.extend ⟨c.cb, c.cg⟩ c.ps c.args) c.body c.res) →
      (s.impl vs).Reaches tr (.call (.closure cb cg ps body) xs k) →
      ArgsHaveType td ps xs →
      Stuck td (Env.extend ⟨cb, cg⟩ ps xs) body → Stuck td env (.prim r tys args)

/-- Deliberate: reaching `unreachable` is ruled out by proofs, not by the type checker, so including
it would make progress false. -/
public theorem Stuck.not_unreachable {td : TypeDecls} {env : Env} {t : Ty} {why : String} :
    ¬Stuck td env (.unreachable t why) := by
  rintro h
  cases h

/-- Two runs whose calls all evaluated agree on shared calls (`Eval.unique`). -/
private theorem Stuck.callsAgree {td : TypeDecls} {tr tr' : List CallRec}
    (h : ∀ c ∈ tr, Eval td (Env.extend ⟨c.cb, c.cg⟩ c.ps c.args) c.body c.res)
    (h' : ∀ c ∈ tr', Eval td (Env.extend ⟨c.cb, c.cg⟩ c.ps c.args) c.body c.res) :
    Prog.CallsAgree tr tr' := fun c hc c' hc' hfn hargs => by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := Value.closure.inj hfn
  have := h' c' hc'
  rw [← h₁, ← h₂, ← h₃, ← h₄, ← hargs] at this
  exact Eval.unique (h c hc) this

/-- Having a value excludes being stuck.  Makes `¬Stuck` for a declaration's body a corollary of
`∃ v, d.Apply ... v` (e.g. `CommentThread.linearize.not_stuck_body`).  The converse fails: a body
stopped at an `unreachable` is not stuck.  [tag:not_stuck_of_eval]

Propagation rules are refuted by the induction hypothesis, mismatch rules by `Eval.unique`.  For
`prim`, the failing run agrees with the replayed one on shared calls, so `Prog.Reaches.replays`
continues it past the failure point, which is impossible. -/
public theorem Eval.not_stuck {td : TypeDecls} {env : Env} {e : Expression} {v : Value}
    (h : Eval td env e v) : ¬Stuck td env e := by
  induction h with
  | ELam ps body => rintro hs; cases hs
  | EApp f args hf hlen hargs hat hbody ihf ihargs ihbody =>
    rintro hs
    cases hs with
    | appFn h => exact ihf h
    | appFnNotClosure hev hn => obtain rfl := Eval.unique hf hev; exact hn ⟨_, _, _, _, rfl⟩
    | appArg hmem h =>
      obtain ⟨_, hb⟩ := List.exists_mem_zip_left hlen hmem
      exact ihargs _ hb h
    | appArgs hev hlen' hargs' hnat =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := Value.closure.inj (Eval.unique hf hev)
      obtain rfl := List.eq_of_zip_unique hlen' hlen
        fun p hp q hq hpq => Eval.unique (hargs' p hp) (by rw [hpq]; exact hargs q hq)
      exact hnat hat
    | appBody hev hlen' hargs' _ h =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := Value.closure.inj (Eval.unique hf hev)
      obtain rfl := List.eq_of_zip_unique hlen' hlen
        fun p hp q hq hpq => Eval.unique (hargs' p hp) (by rw [hpq]; exact hargs q hq)
      exact ihbody h
  | EBoolLit b => rintro hs; cases hs
  | EIteTrue c thn els hc hthn ihc ihthn =>
    rintro hs
    cases hs with
    | iteCond h => exact ihc h
    | iteNotBool hev hn => obtain rfl := Eval.unique hc hev; exact hn ⟨_, rfl⟩
    | iteThen _ h => exact ihthn h
    | iteElse hev _ => exact absurd (Eval.unique hc hev) (by simp)
  | EIteFalse c thn els hc hels ihc ihels =>
    rintro hs
    cases hs with
    | iteCond h => exact ihc h
    | iteNotBool hev hn => obtain rfl := Eval.unique hc hev; exact hn ⟨_, rfl⟩
    | iteThen hev _ => exact absurd (Eval.unique hc hev) (by simp)
    | iteElse _ h => exact ihels h
  | EBoolAndFalse l r hl ihl =>
    rintro hs
    cases hs with
    | boolAndLeft h => exact ihl h
    | boolAndLeftNotBool hev hn => obtain rfl := Eval.unique hl hev; exact hn ⟨_, rfl⟩
    | boolAndRight hev _ => exact absurd (Eval.unique hl hev) (by simp)
    | boolAndRightNotBool hev _ _ => exact absurd (Eval.unique hl hev) (by simp)
  | EBoolAndTrue l r hl hr ihl ihr =>
    rintro hs
    cases hs with
    | boolAndLeft h => exact ihl h
    | boolAndLeftNotBool hev hn => obtain rfl := Eval.unique hl hev; exact hn ⟨_, rfl⟩
    | boolAndRight _ h => exact ihr h
    | boolAndRightNotBool _ hev hn => obtain rfl := Eval.unique hr hev; exact hn ⟨_, rfl⟩
  | EBoolOrTrue l r hl ihl =>
    rintro hs
    cases hs with
    | boolOrLeft h => exact ihl h
    | boolOrLeftNotBool hev hn => obtain rfl := Eval.unique hl hev; exact hn ⟨_, rfl⟩
    | boolOrRight hev _ => exact absurd (Eval.unique hl hev) (by simp)
    | boolOrRightNotBool hev _ _ => exact absurd (Eval.unique hl hev) (by simp)
  | EBoolOrFalse l r hl hr ihl ihr =>
    rintro hs
    cases hs with
    | boolOrLeft h => exact ihl h
    | boolOrLeftNotBool hev hn => obtain rfl := Eval.unique hl hev; exact hn ⟨_, rfl⟩
    | boolOrRight _ h => exact ihr h
    | boolOrRightNotBool _ hev hn => obtain rfl := Eval.unique hr hev; exact hn ⟨_, rfl⟩
  | EBoolNot e he ihe =>
    rintro hs
    cases hs with
    | boolNotOperand h => exact ihe h
    | boolNotNotBool hev hn => obtain rfl := Eval.unique he hev; exact hn ⟨_, rfl⟩
  | EEquals l r hl hr hbeq ihl ihr =>
    rintro hs
    cases hs with
    | equalsLeft h => exact ihl h
    | equalsRight h => exact ihr h
    | equalsIncomparable hev₁ hev₂ hnone =>
      obtain rfl := Eval.unique hl hev₁
      obtain rfl := Eval.unique hr hev₂
      simp [hbeq] at hnone
  | ELt l r hl hr hlt ihl ihr =>
    rintro hs
    cases hs with
    | ltLeft h => exact ihl h
    | ltRight h => exact ihr h
    | ltIncomparable hev₁ hev₂ hnone =>
      obtain rfl := Eval.unique hl hev₁
      obtain rfl := Eval.unique hr hev₂
      simp [hlt] at hnone
  | ELe l r hl hr hle ihl ihr =>
    rintro hs
    cases hs with
    | leLeft h => exact ihl h
    | leRight h => exact ihr h
    | leIncomparable hev₁ hev₂ hnone =>
      obtain rfl := Eval.unique hl hev₁
      obtain rfl := Eval.unique hr hev₂
      simp [hle] at hnone
  | ELet x e body he hbody ihe ihbody =>
    rintro hs
    cases hs with
    | letBound h => exact ihe h
    | letBody hev h => obtain rfl := Eval.unique he hev; exact ihbody h
  | EVarRef x hx =>
    rintro hs
    cases hs with
    | varRefUnbound hnone => simp [hx] at hnone
  | EStructNew name fes hnames hev ihev =>
    rintro hs
    cases hs with
    | structNewField hmem h =>
      obtain ⟨_, hb⟩ :=
        List.exists_mem_zip_left (by simpa using congrArg List.length hnames) hmem
      exact ihev _ hb h
  | EStructGet e f he hf ihe =>
    rintro hs
    cases hs with
    | structGetOperand h => exact ihe h
    | structGetNotStruct hev hn => obtain rfl := Eval.unique he hev; exact hn ⟨_, _, rfl⟩
    | structGetMissing hev hnone =>
      obtain ⟨rfl, rfl⟩ := Value.struct.inj (Eval.unique he hev)
      simp [hf] at hnone
  | EStructUpdate e fes he hnames hev ihe ihev =>
    rintro hs
    cases hs with
    | structUpdateOperand h => exact ihe h
    | structUpdateNotStruct hev' hn => obtain rfl := Eval.unique he hev'; exact hn ⟨_, _, rfl⟩
    | structUpdateField hmem h =>
      obtain ⟨_, hb⟩ :=
        List.exists_mem_zip_left (by simpa using congrArg List.length hnames) hmem
      exact ihev _ hb h
  | EIndNew name c args hlen hev ihev =>
    rintro hs
    cases hs with
    | indNewArg hmem h =>
      obtain ⟨_, hb⟩ := List.exists_mem_zip_left hlen hmem
      exact ihev _ hb h
  | EIndMatch scrut alts hscrut hlookup hbody ihscrut ihbody =>
    rintro hs
    cases hs with
    | indMatchScrut h => exact ihscrut h
    | indMatchNotInd hev hn => obtain rfl := Eval.unique hscrut hev; exact hn ⟨_, _, _, rfl⟩
    | indMatchNoAlt hev hnone =>
      obtain ⟨rfl, rfl, rfl⟩ := Value.ind.inj (Eval.unique hscrut hev)
      simp [hlookup] at hnone
    | indMatchBody hev hlookup' h =>
      obtain ⟨rfl, rfl, rfl⟩ := Value.ind.inj (Eval.unique hscrut hev)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hlookup.symm.trans hlookup'))
      exact ihbody h
  | EIntLit i => rintro hs; cases hs
  | EPlus e₁ e₂ h₁ h₂ ih₁ ih₂ =>
    rintro hs
    cases hs with
    | plusLeft h => exact ih₁ h
    | plusLeftNotInt hev hn => obtain rfl := Eval.unique h₁ hev; exact hn ⟨_, rfl⟩
    | plusRight h => exact ih₂ h
    | plusRightNotInt hev hn => obtain rfl := Eval.unique h₂ hev; exact hn ⟨_, rfl⟩
  | EMinus e₁ e₂ h₁ h₂ ih₁ ih₂ =>
    rintro hs
    cases hs with
    | minusLeft h => exact ih₁ h
    | minusLeftNotInt hev hn => obtain rfl := Eval.unique h₁ hev; exact hn ⟨_, rfl⟩
    | minusRight h => exact ih₂ h
    | minusRightNotInt hev hn => obtain rfl := Eval.unique h₂ hev; exact hn ⟨_, rfl⟩
  | EStringLit s => rintro hs; cases hs
  | ENone ty => rintro hs; cases hs
  | ESome e he ihe =>
    rintro hs
    cases hs with
    | optionSomeInner h => exact ihe h
  | EOptionMatchNone scrut nbody x sbody hscrut hnbody ihscrut ihnbody =>
    rintro hs
    cases hs with
    | optionMatchScrut h => exact ihscrut h
    | optionMatchNotOption hev hn => obtain rfl := Eval.unique hscrut hev; exact hn ⟨_, rfl⟩
    | optionMatchNone _ h => exact ihnbody h
    | optionMatchSome hev _ => exact absurd (Eval.unique hscrut hev) (by simp)
  | EOptionMatchSome scrut nbody x sbody hscrut hsbody ihscrut ihsbody =>
    rintro hs
    cases hs with
    | optionMatchScrut h => exact ihscrut h
    | optionMatchNotOption hev hn => obtain rfl := Eval.unique hscrut hev; exact hn ⟨_, rfl⟩
    | optionMatchNone hev _ => exact absurd (Eval.unique hscrut hev) (by simp)
    | optionMatchSome hev h =>
      obtain rfl := Option.some.inj (Value.option.inj (Eval.unique hscrut hev))
      exact ihsbody h
  | EOk ty e he ihe =>
    rintro hs
    cases hs with
    | exceptOkInner h => exact ihe h
  | EError ty e he ihe =>
    rintro hs
    cases hs with
    | exceptErrorInner h => exact ihe h
  | EExceptMatchError scrut x ebody y obody hscrut hebody ihscrut ihebody =>
    rintro hs
    cases hs with
    | exceptMatchScrut h => exact ihscrut h
    | exceptMatchNotExcept hev hn => obtain rfl := Eval.unique hscrut hev; exact hn ⟨_, rfl⟩
    | exceptMatchError hev h =>
      obtain rfl := Except.error.inj (Value.except.inj (Eval.unique hscrut hev))
      exact ihebody h
    | exceptMatchOk hev _ => exact absurd (Eval.unique hscrut hev) (by simp)
  | EExceptMatchOk scrut x ebody y obody hscrut hobody ihscrut ihobody =>
    rintro hs
    cases hs with
    | exceptMatchScrut h => exact ihscrut h
    | exceptMatchNotExcept hev hn => obtain rfl := Eval.unique hscrut hev; exact hn ⟨_, rfl⟩
    | exceptMatchError hev _ => exact absurd (Eval.unique hscrut hev) (by simp)
    | exceptMatchOk hev h =>
      obtain rfl := Except.ok.inj (Value.except.inj (Eval.unique hscrut hev))
      exact ihobody h
  | ENil ty => rintro hs; cases hs
  | ECons e₁ e₂ h₁ h₂ ih₁ ih₂ =>
    rintro hs
    cases hs with
    | listConsHead h => exact ih₁ h
    | listConsTail h => exact ih₂ h
    | listConsTailNotList hev hn => obtain rfl := Eval.unique h₂ hev; exact hn ⟨_, rfl⟩
  | EListMatchNil scrut nbody hd tl cbody hscrut hnbody ihscrut ihnbody =>
    rintro hs
    cases hs with
    | listMatchScrut h => exact ihscrut h
    | listMatchNotList hev hn => obtain rfl := Eval.unique hscrut hev; exact hn ⟨_, rfl⟩
    | listMatchNil _ h => exact ihnbody h
    | listMatchCons hev _ => exact absurd (Eval.unique hscrut hev) (by simp)
  | EListMatchCons scrut nbody hd tl cbody hscrut hcbody ihscrut ihcbody =>
    rintro hs
    cases hs with
    | listMatchScrut h => exact ihscrut h
    | listMatchNotList hev hn => obtain rfl := Eval.unique hscrut hev; exact hn ⟨_, rfl⟩
    | listMatchNil hev _ => exact absurd (Eval.unique hscrut hev) (by simp)
    | listMatchCons hev h =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj (Value.list.inj (Eval.unique hscrut hev))
      exact ihcbody h
  | ETupleNew es hlen hev ihev =>
    rintro hs
    cases hs with
    | tupleNewElem hmem h =>
      obtain ⟨_, hb⟩ := List.exists_mem_zip_left hlen hmem
      exact ihev _ hb h
  | ETupleGet e i he hi ihe =>
    rintro hs
    cases hs with
    | tupleGetOperand h => exact ihe h
    | tupleGetNotTuple hev hn => obtain rfl := Eval.unique he hev; exact hn ⟨_, rfl⟩
    | tupleGetIndex hev hnone =>
      obtain rfl := Value.tuple.inj (Eval.unique he hev)
      simp [hi] at hnone
  | @EPrim s vs env trace v r tys args hs hlen hargs hat hcalls hrep ihargs ihcalls =>
    -- The replay continues past any point a `Stuck` run reaches, so that point is a call this
    -- derivation made, never a dead end or a non-closure call.
    have hrun : ∀ {s' : PrimSpec} {vs' : List Value} {tr : List CallRec} {q : Prog Value},
        r.spec? = some s' → args.length = vs'.length → (∀ p ∈ args.zip vs', Eval td env p.1 p.2) →
        (∀ c ∈ tr, Eval td (Env.extend ⟨c.cb, c.cg⟩ c.ps c.args) c.body c.res) →
        (s'.impl vs').Reaches tr q → ∃ tr', q.Replays tr' v ∧ ∀ c ∈ tr', c ∈ trace := by
      intro s' vs' tr q hs' hlen' hargs' hcalls' hreach
      rw [hs, Option.some.injEq] at hs'
      subst hs'
      obtain rfl := List.eq_of_zip_unique hlen hlen'
        fun p hp q hq hpq => Eval.unique (hargs p hp) (by rw [hpq]; exact hargs' q hq)
      exact hreach.replays hrep (Stuck.callsAgree hcalls' hcalls)
    rintro hst
    cases hst with
    | primUnresolved hn => rw [hs] at hn; cases hn
    | primArg hmem h =>
      obtain ⟨_, hb⟩ := List.exists_mem_zip_left hlen hmem
      exact ihargs _ hb h
    | primStuck hs' hlen' hargs' _ hcalls' hreach =>
      obtain ⟨_, hq, -⟩ := hrun hs' hlen' hargs' hcalls' hreach
      cases hq
    | primCallNotClosure hs' hlen' hargs' _ hcalls' hreach hn =>
      obtain ⟨_, hq, -⟩ := hrun hs' hlen' hargs' hcalls' hreach
      cases hq
      exact hn ⟨_, _, _, _, rfl⟩
    | primCallArgs hs' hlen' hargs' _ hcalls' hreach hn =>
      obtain ⟨_, hq, hsub⟩ := hrun hs' hlen' hargs' hcalls' hreach
      cases hq
      exact hn (hat _ (hsub _ List.mem_cons_self))
    | primCallBody hs' hlen' hargs' _ hcalls' hreach _ h =>
      obtain ⟨_, hq, hsub⟩ := hrun hs' hlen' hargs' hcalls' hreach
      cases hq
      exact ihcalls _ (hsub _ List.mem_cons_self) h

/-! ## Per-form refutation lemmas

One lemma per form, asking only for what refutes that form's rules.  Mismatch rules carry their own
`Eval` premise, so value hypotheses take the form `∀ v, Eval td env e v → P v`
[tag:stuck_lemma_forall_hyps].  With an evaluation
in hand, `Eval.Yields.forall_eval` discharges these; for `varRef` and `lam`, use
`Eval.varRef_inv` and `Eval.lam_inv`. -/

public theorem Stuck.not_varRef {td : TypeDecls} {env : Env} {x : String} {v : Value}
    (h : env.lookup x = some v) : ¬Stuck td env (.varRef x) := by
  rintro hs
  cases hs with
  | varRefUnbound hnone => simp [h] at hnone

public theorem Stuck.not_lam {td : TypeDecls} {env : Env} {ps : List (String × Ty)}
    {body : Expression} : ¬Stuck td env (.lam ps body) := by
  rintro hs
  cases hs

public theorem Stuck.not_intLit {td : TypeDecls} {env : Env} {i : Int} :
    ¬Stuck td env (.intLit i) := by
  rintro hs
  cases hs

public theorem Stuck.not_let {td : TypeDecls} {env : Env} {x : String} {e body : Expression}
    (he : ¬Stuck td env e)
    (hbody : ∀ v, Eval td env e v → ¬Stuck td ⟨(x, v) :: env.bindings, env.globals⟩ body) :
    ¬Stuck td env (.let_ x e body) := by
  rintro hs
  cases hs with
  | letBound h => exact he h
  | letBody hev h => exact hbody _ hev h

/-- `hf` refutes both mismatch rules: `Value.field?` succeeds only on a struct carrying `f`. -/
public theorem Stuck.not_structGet {td : TypeDecls} {env : Env} {e : Expression} {f : FieldName}
    (he : ¬Stuck td env e) (hf : ∀ v, Eval td env e v → ∃ w, v.field? f = some w) :
    ¬Stuck td env (.structGet e f) := by
  rintro hs
  cases hs with
  | structGetOperand h => exact he h
  | structGetNotStruct hev hns =>
    obtain ⟨w, hw⟩ := hf _ hev
    exact hns (Value.isStruct_of_field? hw)
  | structGetMissing hev hnone =>
    obtain ⟨w, hw⟩ := hf _ hev
    simp only [Value.field?] at hw
    simp [hw] at hnone

public theorem Stuck.not_structGet_varRef {td : TypeDecls} {env : Env} {x : String}
    {v : Value} {f : FieldName} {w : Value}
    (hx : env.lookup x = some v) (hf : v.field? f = some w) :
    ¬Stuck td env (.structGet (.varRef x) f) :=
  Stuck.not_structGet (Stuck.not_varRef hx) fun u hu => by
    rw [Option.some.inj ((Eval.varRef_inv hu).symm.trans hx)]
    exact ⟨w, hf⟩

public theorem Stuck.not_structNew {td : TypeDecls} {env : Env} {name : String}
    {fes : List (FieldName × Expression)} (hfes : ∀ p ∈ fes, ¬Stuck td env p.2) :
    ¬Stuck td env (.structNew name fes) := by
  rintro hs
  cases hs with
  | structNewField hmem h => exact hfes _ hmem h

/-- The closure is stated as `Env.closure` (what `lam` and `Globals.value` produce) so the body's
environment is an `Env.extend` of the captured one. -/
public theorem Stuck.not_app_varRef {td : TypeDecls} {env cenv : Env} {x : String} {ps : Context}
    {fbody : Expression} {args : List Expression}
    (hx : env.lookup x = some (cenv.closure ps fbody))
    (hargs : ∀ a ∈ args, ¬Stuck td env a)
    (hat : ∀ vs, args.length = vs.length → (∀ p ∈ args.zip vs, Eval td env p.1 p.2) →
      ArgsHaveType td ps vs)
    (hbody : ∀ vs, args.length = vs.length → (∀ p ∈ args.zip vs, Eval td env p.1 p.2) →
      ¬Stuck td (Env.extend cenv ps vs) fbody) :
    ¬Stuck td env (.app (.varRef x) args) := by
  rintro hs
  cases hs with
  | appFn h => exact Stuck.not_varRef hx h
  | appFnNotClosure hev hnc =>
    obtain rfl := Option.some.inj ((Eval.varRef_inv hev).symm.trans hx)
    exact hnc ⟨_, _, _, _, rfl⟩
  | appArgs hev hlen hvs hnat =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ : _ ∧ _ ∧ _ ∧ _ := by
      simpa [Env.closure, Value.closure.injEq] using
        Option.some.inj ((Eval.varRef_inv hev).symm.trans hx)
    exact hnat (hat _ hlen hvs)
  | appArg hmem h => exact hargs _ hmem h
  | appBody hev hlen hvs _ h =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ : _ ∧ _ ∧ _ ∧ _ := by
      simpa [Env.closure, Value.closure.injEq] using
        Option.some.inj ((Eval.varRef_inv hev).symm.trans hx)
    exact hbody _ hlen hvs h

/-- A call to a global declaration, with the body's environment stated as `FuncDecl.callEnv`. -/
public theorem Stuck.not_app_global {td : TypeDecls} {env : Env} {x : String} {d : FuncDecl}
    {args : List Expression} (hd : env.globals.lookup x = some d)
    (hb : env.bindings.lookup x = none)
    (hargs : ∀ a ∈ args, ¬Stuck td env a)
    (hat : ∀ vs, args.length = vs.length → (∀ p ∈ args.zip vs, Eval td env p.1 p.2) →
      ArgsHaveType td d.parameters vs)
    (hbody : ∀ vs, args.length = vs.length → (∀ p ∈ args.zip vs, Eval td env p.1 p.2) →
      ¬Stuck td (d.callEnv env.globals vs) d.body) :
    ¬Stuck td env (.app (.varRef x) args) :=
  Stuck.not_app_varRef (cenv := Globals.env env.globals) (ps := d.parameters) (fbody := d.body)
    (by rw [Env.lookup_of_globals hb, hd, Option.map_some]; rfl) hargs hat hbody

/-- `Value.beq?_isSome_of_comparable` discharges `hcmp` for typed values. -/
public theorem Stuck.not_equals {td : TypeDecls} {env : Env} {l r : Expression}
    (hl : ¬Stuck td env l) (hr : ¬Stuck td env r)
    (hcmp : ∀ v₁ v₂, Eval td env l v₁ → Eval td env r v₂ → (Value.beq? v₁ v₂).isSome) :
    ¬Stuck td env (.equals l r) := by
  rintro hs
  cases hs with
  | equalsLeft h => exact hl h
  | equalsRight h => exact hr h
  | equalsIncomparable h₁ h₂ hnone =>
    have := hcmp _ _ h₁ h₂
    simp [hnone] at this

public theorem Stuck.not_le {td : TypeDecls} {env : Env} {l r : Expression}
    (hl : ¬Stuck td env l) (hr : ¬Stuck td env r)
    (hcmp : ∀ v₁ v₂, Eval td env l v₁ → Eval td env r v₂ → (Value.le? v₁ v₂).isSome) :
    ¬Stuck td env (.le l r) := by
  rintro hs
  cases hs with
  | leLeft h => exact hl h
  | leRight h => exact hr h
  | leIncomparable h₁ h₂ hnone =>
    have := hcmp _ _ h₁ h₂
    simp [hnone] at this

public theorem Stuck.not_plus {td : TypeDecls} {env : Env} {e₁ e₂ : Expression}
    (h₁ : ¬Stuck td env e₁) (h₂ : ¬Stuck td env e₂)
    (hi₁ : ∀ v, Eval td env e₁ v → v.IsInt) (hi₂ : ∀ v, Eval td env e₂ v → v.IsInt) :
    ¬Stuck td env (.plus e₁ e₂) := by
  rintro hs
  cases hs with
  | plusLeft h => exact h₁ h
  | plusLeftNotInt hev hn => exact hn (hi₁ _ hev)
  | plusRight h => exact h₂ h
  | plusRightNotInt hev hn => exact hn (hi₂ _ hev)

public theorem Stuck.not_minus {td : TypeDecls} {env : Env} {e₁ e₂ : Expression}
    (h₁ : ¬Stuck td env e₁) (h₂ : ¬Stuck td env e₂)
    (hi₁ : ∀ v, Eval td env e₁ v → v.IsInt) (hi₂ : ∀ v, Eval td env e₂ v → v.IsInt) :
    ¬Stuck td env (.minus e₁ e₂) := by
  rintro hs
  cases hs with
  | minusLeft h => exact h₁ h
  | minusLeftNotInt hev hn => exact hn (hi₁ _ hev)
  | minusRight h => exact h₂ h
  | minusRightNotInt hev hn => exact hn (hi₂ _ hev)

public theorem Stuck.not_boolNot {td : TypeDecls} {env : Env} {e : Expression}
    (he : ¬Stuck td env e) (hb : ∀ v, Eval td env e v → v.IsBool) :
    ¬Stuck td env (.boolNot e) := by
  rintro hs
  cases hs with
  | boolNotOperand h => exact he h
  | boolNotNotBool hev hn => exact hn (hb _ hev)

/-- The `unreachable` empty case needs no hypothesis: `Stuck.not_unreachable` refutes it. -/
public theorem Stuck.not_optionMatch_unreachable {td : TypeDecls} {env : Env} {scrut : Expression}
    {t : Ty} {why x : String} {sbody : Expression} (hscrut : ¬Stuck td env scrut)
    (hopt : ∀ v, Eval td env scrut v → v.IsOption)
    (hbody : ∀ w, Eval td env scrut (.option (some w)) →
      ¬Stuck td ⟨(x, w) :: env.bindings, env.globals⟩ sbody) :
    ¬Stuck td env (.optionMatch scrut (.unreachable t why) x sbody) := by
  rintro hs
  cases hs with
  | optionMatchScrut h => exact hscrut h
  | optionMatchNotOption hev hn => exact hn (hopt _ hev)
  | optionMatchNone _ h => exact Stuck.not_unreachable h
  | optionMatchSome hev h => exact hbody _ hev h

public theorem Stuck.not_exceptOk {td : TypeDecls} {env : Env} {ty : Ty} {e : Expression}
    (he : ¬Stuck td env e) : ¬Stuck td env (.exceptOk ty e) := by
  rintro hs
  cases hs with
  | exceptOkInner h => exact he h

public theorem Stuck.not_exceptError {td : TypeDecls} {env : Env} {ty : Ty} {e : Expression}
    (he : ¬Stuck td env e) : ¬Stuck td env (.exceptError ty e) := by
  rintro hs
  cases hs with
  | exceptErrorInner h => exact he h

/-- For an `unreachable` error case, discharge `herr` with `fun _ _ => Stuck.not_unreachable`. -/
public theorem Stuck.not_exceptMatch {td : TypeDecls} {env : Env} {scrut : Expression} {x : String}
    {ebody : Expression} {y : String} {obody : Expression} (hscrut : ¬Stuck td env scrut)
    (hexc : ∀ v, Eval td env scrut v → v.IsExcept)
    (herr : ∀ w, Eval td env scrut (.except (.error w)) →
      ¬Stuck td ⟨(x, w) :: env.bindings, env.globals⟩ ebody)
    (hok : ∀ w, Eval td env scrut (.except (.ok w)) →
      ¬Stuck td ⟨(y, w) :: env.bindings, env.globals⟩ obody) :
    ¬Stuck td env (.exceptMatch scrut x ebody y obody) := by
  rintro hs
  cases hs with
  | exceptMatchScrut h => exact hscrut h
  | exceptMatchNotExcept hev hn => exact hn (hexc _ hev)
  | exceptMatchError hev h => exact herr _ hev h
  | exceptMatchOk hev h => exact hok _ hev h

public theorem Stuck.not_listCons {td : TypeDecls} {env : Env} {e₁ e₂ : Expression}
    (h₁ : ¬Stuck td env e₁) (h₂ : ¬Stuck td env e₂)
    (hl : ∀ v, Eval td env e₂ v → v.IsList) : ¬Stuck td env (.listCons e₁ e₂) := by
  rintro hs
  cases hs with
  | listConsHead h => exact h₁ h
  | listConsTail h => exact h₂ h
  | listConsTailNotList hev hn => exact hn (hl _ hev)

/-- Generic refutation for primitives: every reachable point of the implementation is a `ret` or a
fitting call of a closure whose body is not stuck. -/
public theorem Stuck.not_prim {td : TypeDecls} {env : Env} {r : PrimRef} {tys : List Ty}
    {args : List Expression} {s : PrimSpec} (hs : r.spec? = some s)
    (hargs : ∀ a ∈ args, ¬Stuck td env a)
    (hrun : ∀ vs tr q, args.length = vs.length → (∀ p ∈ args.zip vs, Eval td env p.1 p.2) →
      (∀ c ∈ tr, ArgsHaveType td c.ps c.args) →
      (∀ c ∈ tr, Eval td (Env.extend ⟨c.cb, c.cg⟩ c.ps c.args) c.body c.res) →
      (s.impl vs).Reaches tr q →
      (∃ a, q = .ret a) ∨ ∃ cb cg ps body xs k, q = .call (.closure cb cg ps body) xs k ∧
        ArgsHaveType td ps xs ∧ ¬Stuck td (Env.extend ⟨cb, cg⟩ ps xs) body) :
    ¬Stuck td env (.prim r tys args) := by
  rintro hst
  cases hst with
  | primUnresolved hn => rw [hs] at hn; cases hn
  | primArg hmem h => exact hargs _ hmem h
  | primStuck hs' hlen hargs' hat hcalls hreach =>
    rw [hs, Option.some.injEq] at hs'
    subst hs'
    rcases hrun _ _ _ hlen hargs' hat hcalls hreach with ⟨_, h⟩ | ⟨_, _, _, _, _, _, h, -⟩ <;>
      cases h
  | primCallNotClosure hs' hlen hargs' hat hcalls hreach hn =>
    rw [hs, Option.some.injEq] at hs'
    subst hs'
    rcases hrun _ _ _ hlen hargs' hat hcalls hreach with ⟨_, h⟩ | ⟨_, _, _, _, _, _, h, -⟩
    · cases h
    · cases h; exact hn ⟨_, _, _, _, rfl⟩
  | primCallArgs hs' hlen hargs' hat hcalls hreach hn =>
    rw [hs, Option.some.injEq] at hs'
    subst hs'
    rcases hrun _ _ _ hlen hargs' hat hcalls hreach with ⟨_, h⟩ | ⟨_, _, _, _, _, _, h, hfit, -⟩
    · cases h
    · cases h; exact hn hfit
  | primCallBody hs' hlen hargs' hat hcalls hreach _ hb =>
    rw [hs, Option.some.injEq] at hs'
    subst hs'
    rcases hrun _ _ _ hlen hargs' hat hcalls hreach with ⟨_, h⟩ | ⟨_, _, _, _, _, _, h, -, hns⟩
    · cases h
    · cases h; exact hns hb

/-- For a well-typed primitive, `PrimSpec.safe` handles everything but the called closure bodies. -/
public theorem Stuck.not_prim_of_infer {td : TypeDecls} {env : Env} {ctx : Context} {r : PrimRef}
    {tys : List Ty} {args : List Expression} {t : Ty} {s : PrimSpec} (hs : r.spec? = some s)
    (henv : Env.HasType td env ctx)
    (ht : (Expression.prim r tys args).infer td (ctx ++ Globals.types env.globals) = some t)
    (hargs : ∀ a ∈ args, ¬Stuck td env a)
    (hbodies : ∀ vs tr cb cg ps body xs k, args.length = vs.length →
      (∀ p ∈ args.zip vs, Eval td env p.1 p.2) →
      (∀ c ∈ tr, ArgsHaveType td c.ps c.args) →
      (∀ c ∈ tr, Eval td (Env.extend ⟨c.cb, c.cg⟩ c.ps c.args) c.body c.res) →
      (s.impl vs).Reaches tr (.call (.closure cb cg ps body) xs k) → ArgsHaveType td ps xs →
      ¬Stuck td (Env.extend ⟨cb, cg⟩ ps xs) body) :
    ¬Stuck td env (.prim r tys args) := by
  obtain ⟨sig, ts, hsig, hts, happ⟩ := Expression.infer_prim_eq_some.mp ht
  rw [PrimRef.sig?_of_spec? hs, Option.some.injEq] at hsig
  subst hsig
  obtain ⟨σ, rfl, hholds, rfl⟩ := Scheme.apply_sound happ
  refine Stuck.not_prim hs hargs fun vs tr q hlen hev hat hcalls hreach => ?_
  obtain ⟨hvlen, hvall⟩ :=
    Value.hasType_zip_of_inferList hlen hts fun p hp t' ht' => Eval.hasType (hev p hp) henv ht'
  have hq := hreach.safe (_root_.PrimSpec.safe _ td σ _ hholds ⟨hvlen, hvall⟩) fun c hc ps r hf => by
    obtain ⟨cctx, r', hcenv, hbody, heq⟩ := Value.hasType_closure_iff.mp hf
    injection heq with _ hr
    subst hr
    exact Eval.hasType (hcalls c hc) (Env.hasType_extend (hat c hc) hcenv) (by simpa using hbody)
  cases q with
  | ret a => exact .inl ⟨a, rfl⟩
  | stuck => exact hq.elim
  | call g xs k =>
    obtain ⟨ps', r', hg, hxs, -⟩ := hq
    obtain ⟨cb, cg, ps, body, rfl⟩ := Value.eq_closure_of_hasType hg
    obtain ⟨_, _, _, _, heq⟩ := Value.hasType_closure_iff.mp hg
    injection heq with hps
    subst hps
    have hfit := ArgsHaveType.of_listHasType hxs
    exact .inr ⟨cb, cg, ps, body, xs, k, rfl, hfit,
      hbodies vs tr cb cg ps body xs k hlen hev hat hcalls hreach hfit⟩

/-- Calling closure `f` on `vs` does not go wrong.  For function values a body calls but does not
define, e.g. from a struct field. -/
@[expose] public def Value.CallNotStuck (td : TypeDecls) (f : Value) (vs : List Value) : Prop :=
  ∀ cb cg ps body, f = .closure cb cg ps body → ¬Stuck td (Env.extend ⟨cb, cg⟩ ps vs) body

/-- Calling closure `f` on `vs` has a value. -/
@[expose] public def Value.CallYields (td : TypeDecls) (f : Value) (vs : List Value) : Prop :=
  ∀ cb cg ps body, f = .closure cb cg ps body → ∃ v, Eval td (Env.extend ⟨cb, cg⟩ ps vs) body v

public theorem Value.CallYields.callNotStuck {td : TypeDecls} {f : Value} {vs : List Value}
    (h : Value.CallYields td f vs) : Value.CallNotStuck td f vs := fun cb cg ps body hf =>
  let ⟨_, hv⟩ := h cb cg ps body hf; Eval.not_stuck hv

/-! ### Forms whose operand has a known value

These take an evaluation of the operand instead of a `∀ v, Eval … → …` hypothesis. -/

public theorem Stuck.not_ite_false {td : TypeDecls} {env : Env} {c thn els : Expression}
    (hc : Eval td env c (.bool false)) (hels : ¬Stuck td env els) :
    ¬Stuck td env (.ite c thn els) := by
  rintro hs
  cases hs with
  | iteCond h => exact Eval.not_stuck hc h
  | iteNotBool hev hn => exact hn (Eval.unique hev hc ▸ ⟨false, rfl⟩)
  | iteThen hev _ => cases Eval.unique hev hc
  | iteElse _ h => exact hels h

public theorem Stuck.not_optionMatch {td : TypeDecls} {env : Env} {scrut nbody : Expression}
    {x : String} {sbody : Expression} (hscrut : ¬Stuck td env scrut)
    (hopt : ∀ v, Eval td env scrut v → v.IsOption)
    (hnone : Eval td env scrut (.option none) → ¬Stuck td env nbody)
    (hsome : ∀ w, Eval td env scrut (.option (some w)) →
      ¬Stuck td ⟨(x, w) :: env.bindings, env.globals⟩ sbody) :
    ¬Stuck td env (.optionMatch scrut nbody x sbody) := by
  rintro hs
  cases hs with
  | optionMatchScrut h => exact hscrut h
  | optionMatchNotOption hev hn => exact hn (hopt _ hev)
  | optionMatchNone hev h => exact hnone hev h
  | optionMatchSome hev h => exact hsome _ hev h

public theorem Stuck.not_indMatch_of_eval {td : TypeDecls} {env : Env} {scrut : Expression}
    {alts : List (CtorName × List String × Expression)} {name : String} {c : CtorName}
    {vs : List Value} {xs : List String} {body : Expression}
    (hscrut : Eval td env scrut (.ind name c vs)) (halt : alts.lookup c = some (xs, body))
    (hbody : ¬Stuck td ⟨xs.zip vs ++ env.bindings, env.globals⟩ body) :
    ¬Stuck td env (.indMatch scrut alts) := by
  rintro hs
  cases hs with
  | indMatchScrut h => exact Eval.not_stuck hscrut h
  | indMatchNotInd hev hn => exact hn (Eval.unique hev hscrut ▸ ⟨_, _, _, rfl⟩)
  | indMatchNoAlt hev hnone =>
    obtain ⟨rfl, rfl, rfl⟩ := Value.ind.inj (Eval.unique hscrut hev)
    simp [halt] at hnone
  | indMatchBody hev halt' h =>
    obtain ⟨rfl, rfl, rfl⟩ := Value.ind.inj (Eval.unique hscrut hev)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (halt.symm.trans halt'))
    exact hbody h

/-- `Stuck.not_app_varRef` for a function that is not a name, e.g. a closure from a struct field. -/
public theorem Stuck.not_app_of_eval {td : TypeDecls} {env : Env} {f : Expression}
    {cb : Bindings} {cg : Globals} {ps : Context} {fbody : Expression} {args : List Expression}
    (hf : Eval td env f (.closure cb cg ps fbody))
    (hargs : ∀ a ∈ args, ¬Stuck td env a)
    (hat : ∀ vs, args.length = vs.length → (∀ p ∈ args.zip vs, Eval td env p.1 p.2) →
      ArgsHaveType td ps vs)
    (hbody : ∀ vs, args.length = vs.length → (∀ p ∈ args.zip vs, Eval td env p.1 p.2) →
      ¬Stuck td (Env.extend ⟨cb, cg⟩ ps vs) fbody) :
    ¬Stuck td env (.app f args) := by
  rintro hs
  cases hs with
  | appFn h => exact Eval.not_stuck hf h
  | appFnNotClosure hev hnc => exact hnc (Eval.unique hev hf ▸ ⟨_, _, _, _, rfl⟩)
  | appArgs hev hlen hvs hnat =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := Value.closure.inj (Eval.unique hev hf)
    exact hnat (hat _ hlen hvs)
  | appArg hmem h => exact hargs _ hmem h
  | appBody hev hlen hvs _ h =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := Value.closure.inj (Eval.unique hev hf)
    exact hbody _ hlen hvs h

/-- Progress, under the same hypotheses as `Eval.hasType`.  A `Prop` rather than a theorem because
it is not yet proved (see the module docstring). -/
@[expose] public def Progress (td : TypeDecls) : Prop :=
  ∀ (env : Env) (ctx : Context) (e : Expression) (t : Ty),
    Env.HasType td env ctx →
      e.infer td (ctx ++ Globals.types env.globals) = some t → ¬Stuck td env e


/-- Example: equality on structs whose fields were written in different orders is not stuck, since
`Value.beqFields?` matches fields by name. -/
@[expose] public def Stuck.pairDecls : TypeDecls :=
  { ss := Structs.ofDecls [{ name := "P", fields := [("a", .int), ("b", .int)] }] }

/-- Two equal `P`s with fields in opposite orders, compared. -/
@[expose] public def Stuck.pairEquals : Expression :=
  .equals (.structNew "P" [("a", .intLit 1), ("b", .intLit 2)])
    (.structNew "P" [("b", .intLit 2), ("a", .intLit 1)])

public theorem Stuck.infer_pairEquals :
    Stuck.pairEquals.infer Stuck.pairDecls [] = some .bool :=
  Expression.infer_equals_eq_some.mpr
    ⟨.struct "P",
      Expression.infer_structNew_eq_some.mpr
        ⟨_, [("a", .int), ("b", .int)], rfl, by simp,
          Expression.fieldsComplete_eq_true.mpr ⟨by decide, by simp [List.lookup]⟩, rfl⟩,
      Expression.infer_structNew_eq_some.mpr
        ⟨_, [("b", .int), ("a", .int)], rfl, by simp,
          Expression.fieldsComplete_eq_true.mpr ⟨by decide, by simp [List.lookup]⟩, rfl⟩,
      by decide, rfl⟩

private theorem Stuck.eq_of_eval_pairNew {name : String} {f g : FieldName} {i j : Int} {v : Value}
    (h : Eval Stuck.pairDecls ∅ (.structNew name [(f, .intLit i), (g, .intLit j)]) v) :
    v = .struct name [(f, .int i), (g, .int j)] := by
  cases h with
  | @EStructNew fvs _ _ _ hnames hev =>
    rcases fvs with _ | ⟨p, _ | ⟨q, _ | ⟨r, rest⟩⟩⟩
    · simp at hnames
    · simp at hnames
    · obtain ⟨f', v₁⟩ := p
      obtain ⟨g', v₂⟩ := q
      obtain ⟨rfl, rfl⟩ : f = f' ∧ g = g' := by simpa using hnames
      cases hev ((f, .intLit i), (f, v₁)) (by simp)
      cases hev ((g, .intLit j), (g, v₂)) (by simp)
      rfl
    · simp at hnames

public theorem Stuck.eval_pairEquals : Eval Stuck.pairDecls ∅ Stuck.pairEquals (.bool true) := by
  refine
    .EEquals (v₁ := .struct "P" [("a", .int 1), ("b", .int 2)])
      (v₂ := .struct "P" [("b", .int 2), ("a", .int 1)]) _ _ (.EStructNew _ _ rfl ?_)
      (.EStructNew _ _ rfl ?_) rfl
  all_goals
    rintro ⟨p, q⟩ hp
    simp at hp
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := hp
    · exact .EIntLit _
    · exact .EIntLit _

public theorem Stuck.not_stuck_pairEquals : ¬Stuck Stuck.pairDecls ∅ Stuck.pairEquals := by
  rintro h
  cases h with
  | equalsLeft hl | equalsRight hl =>
    cases hl with
    | structNewField hp hs =>
      rcases List.mem_cons.mp hp with rfl | hp'
      · cases hs
      · rcases List.mem_cons.mp hp' with rfl | hp''
        · cases hs
        · simp at hp''
  | equalsIncomparable h₁ h₂ hb =>
    obtain rfl := Stuck.eq_of_eval_pairNew h₁
    obtain rfl := Stuck.eq_of_eval_pairNew h₂
    simp [Value.beq?, Value.beqFields?, FieldValues.extract?] at hb
