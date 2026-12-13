module

public import Lgtm.Lang.IR
public import Lgtm.Lang.TypeCheck
public import Lgtm.Lang.Value
public import Lgtm.Lang.Prim

/-! # Evaluation

The relational semantics of the IR, and type soundness (`Eval.hasType`).  Values and environments
are in `Value.lean`. -/

/-- Big-step evaluation of an `Expression` to a `Value` under an `Env`.

[tag:eval_ignores_decls] `td` is used only for `ArgsHaveType`; evaluation never consults a
declaration.  Struct and inductive values carry their own field names and constructor, which is all
`structGet`, `structUpdate` and `indMatch` need.  Names that disagree with the declarations still
evaluate; typing rules them out.

[tag:zip_premise_lengths] Rules with one premise per list element state it over `List.zip` and pin
the lengths separately, since `zip` truncates.

[tag:eval_binders_shadow] Bound names are consed in front of `env.bindings`, so they shadow outer
bindings, and a name bound twice in one pattern resolves to the leftmost occurrence.

[tag:eval_one_rule_per_branch] Branching forms have one rule per branch, so a derivation mentions
only the branch taken.

[tag:eval_stuck_ill_typed] Every missing rule, except for `unreachable`, is a case typing rules
out (a non-`bool` condition, a missing field, no alternative for a constructor, ...). -/
public inductive Eval (td : TypeDecls) : Env → Expression → Value → Prop where
  |
  ELam (ps : List (String × Ty)) (body : Expression) :
    Eval td env (.lam ps body) (env.closure ps body)
  |
  EApp (f : Expression) (args : List Expression) :
    Eval td env f (.closure cbindings cglobals ps body) →
      args.length = vs.length →
      (∀ p ∈ args.zip vs, Eval td env p.1 p.2) →
      ArgsHaveType td ps vs →
      Eval td (Env.extend ⟨cbindings, cglobals⟩ ps vs) body v → Eval td env (.app f args) v
  | EBoolLit (b : Bool) : Eval td env (.boolLit b) (.bool b)
  |
  EIteTrue (c thn els : Expression) :
    Eval td env c (.bool true) → Eval td env thn v → Eval td env (.ite c thn els) v
  |
  EIteFalse (c thn els : Expression) :
    Eval td env c (.bool false) → Eval td env els v → Eval td env (.ite c thn els) v
  |
  EBoolAndFalse (l r : Expression) :
    Eval td env l (.bool false) → Eval td env (.boolAnd l r) (.bool false)
  |
  EBoolAndTrue (l r : Expression) :
    Eval td env l (.bool true) → Eval td env r (.bool b) → Eval td env (.boolAnd l r) (.bool b)
  |
  EBoolOrTrue (l r : Expression) :
    Eval td env l (.bool true) → Eval td env (.boolOr l r) (.bool true)
  |
  EBoolOrFalse (l r : Expression) :
    Eval td env l (.bool false) → Eval td env r (.bool b) → Eval td env (.boolOr l r) (.bool b)
  |
  EBoolNot (e : Expression) : Eval td env e (.bool b) → Eval td env (.boolNot e) (.bool (!b))
  /-- `Value.beq?` is `none` for closures and for values of different types, which `Ty.comparable`
[ref:comparable_types] and the shared operand type rule out.  `Value.equiv_of_beq?` and `Value.ne_of_beq?` turn its answer
into `Value.Equiv` (equality up to struct field order) and `≠`. -/
  |
  EEquals (l r : Expression) :
    Eval td env l v₁ →
      Eval td env r v₂ → Value.beq? v₁ v₂ = some b → Eval td env (.equals l r) (.bool b)
  /-- `Value.lt?` is `none` for unordered types (including `bool` and hashmaps, which `Value.beq?`
does handle) and for values of different types, which `Ty.orderable` [ref:orderable_types] and the
shared operand type rule out. -/
  |
  ELt (l r : Expression) :
    Eval td env l v₁ → Eval td env r v₂ → Value.lt? v₁ v₂ = some b → Eval td env (.lt l r) (.bool b)
  |
  ELe (l r : Expression) :
    Eval td env l v₁ → Eval td env r v₂ → Value.le? v₁ v₂ = some b → Eval td env (.le l r) (.bool b)
  /-- Non-recursive. -/
  |
  ELet (x : String) (e : Expression) (body : Expression) :
    Eval td env e v₁ →
      Eval td ⟨(x, v₁) :: env.bindings, env.globals⟩ body v → Eval td env (.let_ x e body) v
  | EVarRef (x : String) : env.lookup x = some v → Eval td env (.varRef x) v
  /-- Fields keep the names and order they were written in; the key equation pins the names (in place
of a length equation [ref:zip_premise_lengths]). -/
  |
  EStructNew (name : String) (fes : List (FieldName × Expression)) :
    fes.map Prod.fst = fvs.map Prod.fst →
      (∀ p ∈ fes.zip fvs, Eval td env p.1.2 p.2.2) →
      Eval td env (.structNew name fes) (.struct name fvs)
  |
  EStructGet (e : Expression) (f : FieldName) :
    Eval td env e (.struct name fvs) → fvs.lookup f = some v → Eval td env (.structGet e f) v
  /-- `FieldValues.update` rebinds in place: the result keeps the original fields and order, and
names the struct lacks are dropped (typing rules these out). -/
  |
  EStructUpdate (e : Expression) (fes : List (FieldName × Expression)) :
    Eval td env e (.struct name fvs) →
      fes.map Prod.fst = us.map Prod.fst →
      (∀ p ∈ fes.zip us, Eval td env p.1.2 p.2.2) →
      Eval td env (.structUpdate e fes) (.struct name (FieldValues.update fvs us))
  |
  EIndNew (name : String) (c : CtorName) (args : List Expression) :
    args.length = vs.length →
      (∀ p ∈ args.zip vs, Eval td env p.1 p.2) → Eval td env (.indNew name c args) (.ind name c vs)
  /-- The alternative is found by constructor name, as in `Expression.inferAlts`, so constructor and
alternative order are irrelevant.  The bound names' types come from the declaration in
`Eval.hasType`, since the value does not record them. -/
  |
  EIndMatch (scrut : Expression) (alts : List (CtorName × List String × Expression)) :
    Eval td env scrut (.ind name c vs) →
      alts.lookup c = some (xs, body) →
      Eval td ⟨xs.zip vs ++ env.bindings, env.globals⟩ body v → Eval td env (.indMatch scrut alts) v
  | EIntLit (i : Int) : Eval td env (.intLit i) (.int i)
  |
  EPlus (e₁ : Expression) (e₂ : Expression) :
    Eval td env e₁ (.int n₁) → Eval td env e₂ (.int n₂) → Eval td env (.plus e₁ e₂) (.int (n₁ + n₂))
  |
  EMinus (e₁ : Expression) (e₂ : Expression) :
    Eval td env e₁ (.int n₁) →
      Eval td env e₂ (.int n₂) → Eval td env (.minus e₁ e₂) (.int (n₁ - n₂))
  | EStringLit (s : String) : Eval td env (.stringLit s) (.string s)
  /-- [tag:eval_drops_annotations] Type annotations (here, and on `listNil`, `exceptOk`, `exceptError`)
are only for `Expression.infer`; values carry no type [ref:values_carry_no_types]. -/
  | ENone (ty : Ty) : Eval td env (.optionNone ty) (.option none)
  | ESome (e : Expression) : Eval td env e v → Eval td env (.optionSome e) (.option (some v))
  |
  EOptionMatchNone (scrut nbody : Expression) (x : String) (sbody : Expression) :
    Eval td env scrut (.option none) →
      Eval td env nbody v → Eval td env (.optionMatch scrut nbody x sbody) v
  |
  EOptionMatchSome (scrut nbody : Expression) (x : String) (sbody : Expression) :
    Eval td env scrut (.option (some w)) →
      Eval td ⟨(x, w) :: env.bindings, env.globals⟩ sbody v →
      Eval td env (.optionMatch scrut nbody x sbody) v
  /-- The annotation is unused [ref:eval_drops_annotations]. -/
  |
  EOk (ty : Ty) (e : Expression) :
    Eval td env e v → Eval td env (.exceptOk ty e) (.except (.ok v))
  |
  EError (ty : Ty) (e : Expression) :
    Eval td env e v → Eval td env (.exceptError ty e) (.except (.error v))
  |
  EExceptMatchError (scrut : Expression) (x : String) (ebody : Expression) (y : String)
      (obody : Expression) :
    Eval td env scrut (.except (.error w)) →
      Eval td ⟨(x, w) :: env.bindings, env.globals⟩ ebody v →
      Eval td env (.exceptMatch scrut x ebody y obody) v
  |
  EExceptMatchOk (scrut : Expression) (x : String) (ebody : Expression) (y : String)
      (obody : Expression) :
    Eval td env scrut (.except (.ok w)) →
      Eval td ⟨(y, w) :: env.bindings, env.globals⟩ obody v →
      Eval td env (.exceptMatch scrut x ebody y obody) v
  | ENil (ty : Ty) : Eval td env (.listNil ty) (.list [])
  |
  ECons (e₁ : Expression) (e₂ : Expression) :
    Eval td env e₁ v → Eval td env e₂ (.list vs) → Eval td env (.listCons e₁ e₂) (.list (v :: vs))
  /-- The head is bound in front of the tail, so `hd = tl` reads as the head
[ref:eval_binders_shadow]. -/
  |
  EListMatchNil (scrut nbody : Expression) (hd tl : String) (cbody : Expression) :
    Eval td env scrut (.list []) →
      Eval td env nbody v → Eval td env (.listMatch scrut nbody hd tl cbody) v
  |
  EListMatchCons (scrut nbody : Expression) (hd tl : String) (cbody : Expression) :
    Eval td env scrut (.list (w :: ws)) →
      Eval td ⟨(hd, w) :: (tl, .list ws) :: env.bindings, env.globals⟩ cbody v →
      Eval td env (.listMatch scrut nbody hd tl cbody) v
  |
  ETupleNew (es : List Expression) :
    es.length = vs.length →
      (∀ p ∈ es.zip vs, Eval td env p.1 p.2) → Eval td env (.tupleNew es) (.tuple vs)
  /-- The index is a literal `Nat`, so it needs no premise and `Expression.infer` can read the type at
it. -/
  |
  ETupleGet (e : Expression) (i : Nat) :
    Eval td env e (.tuple vs) → vs[i]? = some v → Eval td env (.tupleGet e i) v
  /-- [tag:eval_prim_trace] The implementation is a plain Lean function; each closure call it makes
is a `trace` record, checked by the two `EApp`-like premises over `trace`.  `Prog.Replays` ties the
implementation to those answers without mentioning evaluation.  The trace is existentially guessed,
like `EApp`'s argument values, which keeps `Eval` a single inductive relation. -/
  |
  EPrim (r : PrimRef) (tys : List Ty) (args : List Expression) :
    r.spec? = some s →
      args.length = vs.length →
      (∀ p ∈ args.zip vs, Eval td env p.1 p.2) →
      (∀ c ∈ trace, ArgsHaveType td c.ps c.args) →
      (∀ c ∈ trace, Eval td (Env.extend ⟨c.cb, c.cg⟩ c.ps c.args) c.body c.res) →
      (s.impl vs).Replays trace v → Eval td env (.prim r tys args) v

/-! `Expression.unreachable` deliberately has no rule.  Unlike other stuck states
[ref:eval_stuck_ill_typed], it is stuck even when well typed, so reaching it is something a proof
must rule out. -/

/-- Since theorems about declarations assume an `Eval` derivation, proving a call has any value
proves it reaches no `unreachable`. -/
public theorem Eval.not_unreachable {td : TypeDecls} {env : Env} {t : Ty} {why : String}
    {v : Value} : ¬Eval td env (.unreachable t why) v := by
  rintro h
  cases h

/-! ## Inversion

`optionMatch` is inverted only for the shape the model writes, with an `unreachable` empty case.

[tag:inv_drops_args_have_type] Inversion lemmas drop `ArgsHaveType` premises, which proofs about a
call's result do not need; `cases` the derivation to get them. -/

@[grind →] public theorem Eval.varRef_inv {td : TypeDecls} {env : Env} {x : String} {v : Value}
    (h : Eval td env (.varRef x) v) : env.lookup x = some v := by
  cases h with
  | EVarRef _ hx => exact hx

@[grind →] public theorem Eval.lam_inv {td : TypeDecls} {env : Env} {ps : List (String × Ty)}
    {body : Expression} {v : Value} (h : Eval td env (.lam ps body) v) :
    v = env.closure ps body := by
  cases h with
  | ELam _ _ => rfl

@[grind →] public theorem Eval.let_inv {td : TypeDecls} {env : Env} {x : String} {e body : Expression}
    {v : Value} (h : Eval td env (.let_ x e body) v) :
    ∃ w, Eval td env e w ∧ Eval td ⟨(x, w) :: env.bindings, env.globals⟩ body v := by
  cases h with
  | ELet _ _ _ he hbody => exact ⟨_, he, hbody⟩

@[grind →] public theorem Eval.intLit_inv {td : TypeDecls} {env : Env} {i : Int} {v : Value}
    (h : Eval td env (.intLit i) v) : v = .int i := by
  cases h with
  | EIntLit _ => rfl

@[grind →] public theorem Eval.plus_inv {td : TypeDecls} {env : Env} {e₁ e₂ : Expression} {v : Value}
    (h : Eval td env (.plus e₁ e₂) v) :
    ∃ n₁ n₂ : Int, Eval td env e₁ (.int n₁) ∧ Eval td env e₂ (.int n₂) ∧ v = .int (n₁ + n₂) := by
  cases h with
  | EPlus _ _ h₁ h₂ => exact ⟨_, _, h₁, h₂, rfl⟩

@[grind →] public theorem Eval.minus_inv {td : TypeDecls} {env : Env} {e₁ e₂ : Expression} {v : Value}
    (h : Eval td env (.minus e₁ e₂) v) :
    ∃ n₁ n₂ : Int, Eval td env e₁ (.int n₁) ∧ Eval td env e₂ (.int n₂) ∧ v = .int (n₁ - n₂) := by
  cases h with
  | EMinus _ _ h₁ h₂ => exact ⟨_, _, h₁, h₂, rfl⟩

/-- `boolAnd` and `boolOr` have no inversion lemma: which of their two rules fired depends on the
operands' values. -/
@[grind →] public theorem Eval.boolNot_inv {td : TypeDecls} {env : Env} {e : Expression} {v : Value}
    (h : Eval td env (.boolNot e) v) : ∃ b, Eval td env e (.bool b) ∧ v = .bool (!b) := by
  cases h with
  | EBoolNot _ he => exact ⟨_, he, rfl⟩

@[grind →] public theorem Eval.structGet_inv {td : TypeDecls} {env : Env} {e : Expression} {f : FieldName}
    {v : Value} (h : Eval td env (.structGet e f) v) :
    ∃ name fvs, Eval td env e (.struct name fvs) ∧ fvs.lookup f = some v := by
  cases h with
  | EStructGet _ _ he hf => exact ⟨_, _, he, hf⟩

/-- `Eval.structGet_inv` with no existentials, in the form `Stuck` mismatch rules need.  `hop`
quantifies over all operand values [ref:stuck_lemma_forall_hyps]. -/
public theorem Eval.structGet_eq {td : TypeDecls} {env : Env} {e : Expression} {f : FieldName}
    {w u : Value} (hop : ∀ v, Eval td env e v → v.field? f = some w)
    (h : Eval td env (.structGet e f) u) : u = w := by
  grind [Value.field?]

/-- `Eval.structGet_eq` at a `varRef`, whose value is fixed by the environment. -/
public theorem Eval.structGet_varRef_eq {td : TypeDecls} {env : Env} {x : String}
    {v : Value} {f : FieldName} {w u : Value}
    (hx : env.lookup x = some v) (hf : v.field? f = some w)
    (h : Eval td env (.structGet (.varRef x) f) u) : u = w := by
  grind [Value.field?]

@[grind →] public theorem Eval.tupleGet_inv {td : TypeDecls} {env : Env} {e : Expression} {i : Nat}
    {v : Value} (h : Eval td env (.tupleGet e i) v) :
    ∃ vs, Eval td env e (.tuple vs) ∧ vs[i]? = some v := by
  cases h with
  | ETupleGet _ _ he hi => exact ⟨_, he, hi⟩

@[grind →] public theorem Eval.tupleNew_inv {td : TypeDecls} {env : Env} {es : List Expression} {v : Value}
    (h : Eval td env (.tupleNew es) v) :
    ∃ vs, v = .tuple vs ∧ es.length = vs.length ∧ ∀ p ∈ es.zip vs, Eval td env p.1 p.2 := by
  cases h with
  | ETupleNew _ hlen hev => exact ⟨_, rfl, hlen, hev⟩

/-- An `unreachable` empty case means the `some` case ran. -/
@[grind →] public theorem Eval.optionMatch_unreachable_inv {td : TypeDecls} {env : Env} {scrut : Expression}
    {t : Ty} {why x : String} {sbody : Expression} {v : Value}
    (h : Eval td env (.optionMatch scrut (.unreachable t why) x sbody) v) :
    ∃ w, Eval td env scrut (.option (some w)) ∧
      Eval td ⟨(x, w) :: env.bindings, env.globals⟩ sbody v := by
  cases h with
  | EOptionMatchNone _ _ _ _ _ hnone => exact absurd hnone Eval.not_unreachable
  | EOptionMatchSome _ _ _ _ hscrut hbody => exact ⟨_, hscrut, hbody⟩

@[grind →] public theorem Eval.exceptOk_inv {td : TypeDecls} {env : Env} {ty : Ty} {e : Expression}
    {v : Value} (h : Eval td env (.exceptOk ty e) v) :
    ∃ w, Eval td env e w ∧ v = .except (.ok w) := by
  cases h with
  | EOk _ _ he => exact ⟨_, he, rfl⟩

@[grind →] public theorem Eval.exceptError_inv {td : TypeDecls} {env : Env} {ty : Ty}
    {e : Expression} {v : Value} (h : Eval td env (.exceptError ty e) v) :
    ∃ w, Eval td env e w ∧ v = .except (.error w) := by
  cases h with
  | EError _ _ he => exact ⟨_, he, rfl⟩

/-- A disjunction, unlike `optionMatch_unreachable_inv`: the model uses both cases of an except
match. -/
@[grind →] public theorem Eval.exceptMatch_inv {td : TypeDecls} {env : Env} {scrut : Expression}
    {x : String} {ebody : Expression} {y : String} {obody : Expression} {v : Value}
    (h : Eval td env (.exceptMatch scrut x ebody y obody) v) :
    ∃ w,
      (Eval td env scrut (.except (.error w)) ∧
          Eval td ⟨(x, w) :: env.bindings, env.globals⟩ ebody v) ∨
        Eval td env scrut (.except (.ok w)) ∧
          Eval td ⟨(y, w) :: env.bindings, env.globals⟩ obody v := by
  cases h with
  | EExceptMatchError _ _ _ _ _ hscrut hbody => exact ⟨_, .inl ⟨hscrut, hbody⟩⟩
  | EExceptMatchOk _ _ _ _ _ hscrut hbody => exact ⟨_, .inr ⟨hscrut, hbody⟩⟩

/-! ### Result shapes

Shape facts that need no typing: one theorem, `Eval.shape`, covers every form with a syntactically
fixed result shape, so a new form only adds a case to `Expression.shape`. -/

/-- The shape of every value of this form, if fixed syntactically.  `none` for forms that pass a
subexpression's or the environment's value through.  A primitive's shape is its scheme's result head
(`PTy.shape?`), justified by `PrimSpec.shape`. -/
@[expose] public def Expression.shape : Expression → Option Value.Shape
  | .lam .. => some .closure
  | .boolLit _ | .boolAnd .. | .boolOr .. | .boolNot _ | .equals .. | .lt .. | .le .. => some .bool
  | .intLit _ | .plus .. | .minus .. => some .int
  | .stringLit _ => some .string
  | .optionNone _ | .optionSome _ => some .option
  | .exceptOk .. | .exceptError .. => some .except
  | .listNil _ | .listCons .. => some .list
  | .tupleNew _ => some .tuple
  | .structNew .. | .structUpdate .. => some .struct
  | .indNew .. => some .ind
  | .app .. | .ite .. | .let_ .. | .varRef _ | .structGet .. | .indMatch .. | .optionMatch .. |
      .exceptMatch .. | .listMatch .. | .tupleGet .. | .unreachable .. => none
  | .prim r _ _ => r.sig?.bind (·.scheme.result.shape?)

/-- Use with `Value.isBool_of_shape` and friends to get the predicates `Stuck.not_*` lemmas ask
for. -/
public theorem Eval.shape {td : TypeDecls} {env : Env} {e : Expression} {v : Value}
    {s : Value.Shape} (h : Eval td env e v) (hs : e.shape = some s) : v.shape = s := by
  cases h with
  | EPrim r tys args hspec _ _ _ _ hrep =>
    rw [Expression.shape, PrimRef.sig?_of_spec? hspec, Option.bind_some] at hs
    exact _root_.PrimSpec.shape _ _ _ _ _ hrep hs
  | _ => simp_all [Expression.shape, Value.shape, Env.closure]

/-! Instances of `Eval.shape` used by name in the model's progress proofs, stated with the
predicates `Stuck` mismatch rules negate. -/

@[grind →] public theorem Eval.isBool_le {td : TypeDecls} {env : Env} {l r : Expression} {v : Value}
    (h : Eval td env (.le l r) v) : v.IsBool :=
  Value.isBool_of_shape (h.shape rfl)

@[grind →] public theorem Eval.isBool_equals {td : TypeDecls} {env : Env} {l r : Expression} {v : Value}
    (h : Eval td env (.equals l r) v) : v.IsBool :=
  Value.isBool_of_shape (h.shape rfl)


/-- Type soundness. -/
public theorem Eval.hasType {td : TypeDecls} {env : Env} {ctx : Context} {e : Expression}
    {v : Value} {t : Ty} (h : Eval td env e v) (henv : Env.HasType td env ctx)
    (ht : e.infer td (ctx ++ Globals.types env.globals) = some t) : v.HasType td t := by
  induction h generalizing ctx t with
  | @EVarRef v env x hx =>
    obtain ⟨hgs, hdom, hval⟩ := henv
    rw [Expression.infer_varRef, Context.lookup_append] at ht
    cases hb : env.bindings.lookup x with
    | some v' =>
      obtain ⟨t', hct⟩ := Option.isSome_iff_exists.mp (hdom x (by simp [hb]))
      obtain ⟨v'', hv'', hty⟩ := hval x t' hct
      rw [Env.lookup_of_bindings hb] at hx
      rw [hct] at ht
      grind
    | none =>
      have hcn : ctx.lookup x = none := by
        cases hc : ctx.lookup x with
        | none => rfl
        | some t' =>
          obtain ⟨v', hv', -⟩ := hval x t' hc; simp [hv'] at hb
      rw [Env.lookup_of_globals hb] at hx
      rw [hcn, Globals.lookup_types] at ht
      obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.mp ht
      rw [hd, Option.map_some] at hx
      obtain rfl : v = Globals.value env.globals d := (Option.some.inj hx).symm
      refine Value.hasType_closure_iff.mpr ⟨[], d.resultType, ?_, ?_, ?_⟩
      · exact Globals.hasType_env hgs
      · simpa using FuncDecl.wellTyped_iff_infer_eq_some.mp (hgs x d hd)
      · simp [FuncDecl.ty]
  | ECons e₁ e₂ h₁ h₂ ih₁
    ih₂ =>
    obtain ⟨t', ht₁, ht₂, rfl⟩ := Expression.infer_listCons_eq_some.mp ht
    have hv := ih₁ henv ht₁
    cases ih₂ henv ht₂ with
    | list hall => exact .list (by grind)
  | ELam ps body =>
    obtain ⟨r, hbody, rfl⟩ := Expression.infer_lam_eq_some.mp ht
    exact Value.hasType_closure_iff.mpr ⟨ctx, r, henv, by simpa using hbody, rfl⟩
  | EApp f args hf _ _ hat hbody ihf _
    ihbody =>
    obtain ⟨ps', hfty, _⟩ := Expression.infer_app_eq_some.mp ht
    obtain ⟨cctx, r, hcenv, hbodyty, heq⟩ := Value.hasType_closure_iff.mp (ihf henv hfty)
    injection heq with _ hr
    refine ihbody (Env.hasType_extend hat hcenv) ?_
    simp only [Env.globals_extend]
    exact hr ▸ hbodyty
  | EIteTrue c thn els _ _ _
    ihthn =>
    obtain ⟨-, hthn, -⟩ := Expression.infer_ite_eq_some.mp ht
    exact ihthn henv hthn
  | EIteFalse c thn els _ _ _
    ihels =>
    obtain ⟨-, -, hels⟩ := Expression.infer_ite_eq_some.mp ht
    exact ihels henv hels
  | ELet x e body _ _ ih₁
    ihbody =>
    obtain ⟨t', ht', htbody⟩ := Expression.infer_let_eq_some.mp ht
    exact ihbody (Env.hasType_cons (ih₁ henv ht') henv) htbody
  | EStructNew name fes hnames hev
    ihev =>
    obtain ⟨sd, fts, hsd, hfts, hcomplete, rfl⟩ := Expression.infer_structNew_eq_some.mp ht
    -- The inferred types and the values share the written field order; the declaration may not,
    -- so it is related to them through `fieldsComplete`.
    have hkeys : fts.map Prod.fst = fes.map Prod.fst := Expression.map_fst_of_inferFields hfts
    have hdom : ∀ f, (sd.fields.lookup f).isSome = (fes.lookup f).isSome := fun f =>
      (Expression.lookup_isSome_of_fieldsComplete hcomplete f).trans
        (List.lookup_isSome_congr hkeys f)
    -- The names clause is `fieldsComplete`'s permutation, transported along the key equalities.
    refine
      .struct hsd
        (by
          rw [← hnames, ← hkeys]
          exact (Expression.fieldsComplete_eq_true.mp hcomplete).1)
        fun f t' v' hft hfv => ?_
    obtain ⟨e, he⟩ : ∃ e, fes.lookup f = some e :=
      Option.isSome_iff_exists.mp
        (by
          rw [← hdom f]; simp [hft])
    obtain ⟨t'', hft'', hinfer⟩ := Expression.lookup_of_inferFields hfts he
    obtain rfl : t'' = t' := by
      have := (Expression.fieldsComplete_eq_true.mp hcomplete).2 (f, t'') (List.mem_of_lookup hft'')
      grind
    exact ihev _ (List.mem_zip_of_lookup hnames he hfv) henv hinfer
  | EStructGet e f _ hfv
    ihe =>
    obtain ⟨name', sd, he, hsd, hft⟩ := Expression.infer_structGet_eq_some.mp ht
    obtain ⟨sd', hsd', -, htys, hname⟩ := Value.hasType_struct_iff.mp (ihe henv he)
    simp only [Ty.struct.injEq] at hname
    subst hname
    obtain rfl : sd' = sd := by grind
    exact htys _ _ _ hft hfv
  | EStructUpdate e fes _ hnames hev ihe
    ihev =>
    obtain ⟨name', sd, fts, he, hsd, hfts, -, hfields, rfl⟩ :=
      Expression.infer_structUpdate_eq_some.mp ht
    obtain ⟨sd', hsd', hperm, htys, hname⟩ := Value.hasType_struct_iff.mp (ihe henv he)
    simp only [Ty.struct.injEq] at hname
    subst hname
    obtain rfl : sd' = sd := by grind
    -- An in-place update keeps the operand's field names.
    refine
      .struct hsd (by simpa using hperm) fun f t' v' hft hfv =>
        FieldValues.hasType_update htys ?_ hft hfv
    -- Remaining: the new values have their declared field types.
    intro f t' v' hft hus
    obtain ⟨e', he'⟩ : ∃ e', fes.lookup f = some e' :=
      Option.isSome_iff_exists.mp
        (by
          rw [List.lookup_isSome_congr hnames f]; simp [hus])
    obtain ⟨t'', hft'', hinfer⟩ := Expression.lookup_of_inferFields hfts he'
    obtain rfl : t'' = t' := by
      have := hfields (f, t'') (List.mem_of_lookup hft'')
      grind
    exact ihev _ (List.mem_zip_of_lookup hnames he' hus) henv hinfer
  | EIndNew name c args hlen hev
    ihev =>
    obtain ⟨d, ts, hd, hc, hts, rfl⟩ := Expression.infer_indNew_eq_some.mp ht
    obtain ⟨hvlen, hall⟩ :=
      Value.hasType_zip_of_inferList hlen hts fun p hp t' ht' => ihev p hp henv ht'
    exact .ind hd hc hvlen hall
  | EIndMatch scrut alts _ halt _ ihscrut
    ihbody =>
    obtain ⟨name', d, rs, hsc, hd, -, halts, -, hrs⟩ := Expression.infer_indMatch_eq_some.mp ht
    obtain ⟨d', ts, hd', hc, hvlen, hvals, hname⟩ := Value.hasType_ind_iff.mp (ihscrut henv hsc)
    simp only [Ty.ind.injEq] at hname
    subst hname
    obtain rfl : d' = d := by grind
    -- The chosen alternative was checked against its constructor's fields, at the match's type.
    obtain ⟨t', htmem, hxlen, hinfer⟩ := Expression.lookup_of_inferAlts halts hc halt
    obtain rfl : t' = t := hrs t' htmem
    exact ihbody (Env.hasType_match hxlen hvlen hvals henv) (by simpa using hinfer)
  | EOptionMatchNone scrut nbody x sbody _ _ _
    ihnbody =>
    obtain ⟨-, -, hnb, -⟩ := Expression.infer_optionMatch_eq_some.mp ht
    exact ihnbody henv hnb
  | EOptionMatchSome scrut nbody x sbody _ _ ihscrut
    ihsbody =>
    obtain ⟨t', hsc, -, hsb⟩ := Expression.infer_optionMatch_eq_some.mp ht
    obtain ⟨t'', hw, heq⟩ := Value.hasType_option_some_iff.mp (ihscrut henv hsc)
    obtain rfl : t'' = t' := by simpa using heq.symm
    exact ihsbody (Env.hasType_cons hw henv) (by simpa using hsb)
  | EOk ty e _
    ihe =>
    obtain ⟨t', he, rfl⟩ := Expression.infer_exceptOk_eq_some.mp ht
    exact .exceptOk (ihe henv he)
  | EError ty e _
    ihe =>
    obtain ⟨e', he, rfl⟩ := Expression.infer_exceptError_eq_some.mp ht
    exact .exceptError (ihe henv he)
  | EExceptMatchError scrut x ebody y obody _ _ ihscrut
    ihebody =>
    obtain ⟨et, ot, hsc, heb, -⟩ := Expression.infer_exceptMatch_eq_some.mp ht
    obtain ⟨et', ot', hw, heq⟩ := Value.hasType_except_error_iff.mp (ihscrut henv hsc)
    obtain rfl : et' = et := by simpa using (Ty.except.inj heq.symm).1
    exact ihebody (Env.hasType_cons hw henv) (by simpa using heb)
  | EExceptMatchOk scrut x ebody y obody _ _ ihscrut
    ihobody =>
    obtain ⟨et, ot, hsc, -, hob⟩ := Expression.infer_exceptMatch_eq_some.mp ht
    obtain ⟨et', ot', hw, heq⟩ := Value.hasType_except_ok_iff.mp (ihscrut henv hsc)
    obtain rfl : ot' = ot := by simpa using (Ty.except.inj heq.symm).2
    exact ihobody (Env.hasType_cons hw henv) (by simpa using hob)
  | EListMatchNil scrut nbody hd tl cbody _ _ _
    ihnbody =>
    obtain ⟨-, -, hnb, -⟩ := Expression.infer_listMatch_eq_some.mp ht
    exact ihnbody henv hnb
  | EListMatchCons scrut nbody hd tl cbody _ _ ihscrut
    ihcbody =>
    obtain ⟨t', hsc, -, hcb⟩ := Expression.infer_listMatch_eq_some.mp ht
    cases ihscrut henv hsc with
    | list hall =>
      exact
        ihcbody
          (Env.hasType_cons (hall _ (List.mem_cons_self ..))
            (Env.hasType_cons (.list fun u hu => hall u (List.mem_cons_of_mem _ hu)) henv))
          (by simpa using hcb)
  | ETupleNew es hlen hev
    ihev =>
    obtain ⟨ts, hts, rfl⟩ := Expression.infer_tupleNew_eq_some.mp ht
    obtain ⟨hvlen, hall⟩ :=
      Value.hasType_zip_of_inferList hlen hts fun p hp t' ht' => ihev p hp henv ht'
    exact .tuple hvlen hall
  | ETupleGet e i _ hget
    ihe =>
    obtain ⟨ts, he, hi⟩ := Expression.infer_tupleGet_eq_some.mp ht
    obtain ⟨ts', -, htys, heq⟩ := Value.hasType_tuple_iff.mp (ihe henv he)
    obtain rfl : ts = ts' := by simpa using heq
    exact htys _ (List.mem_zip_of_getElem? hget hi)
  | EPrim r tys args hs hlen _ hat _ hrep ihargs ihcalls =>
    obtain ⟨sig, ts, hsig, hts, happ⟩ := Expression.infer_prim_eq_some.mp ht
    rw [PrimRef.sig?_of_spec? hs, Option.some.injEq] at hsig
    subst hsig
    obtain ⟨σ, rfl, hholds, rfl⟩ := Scheme.apply_sound happ
    -- Operands fit the parameters, so the spec's `safe` applies; each traced call is `EApp`'s case.
    obtain ⟨hvlen, hvall⟩ :=
      Value.hasType_zip_of_inferList hlen hts fun p hp t' ht' => ihargs p hp henv ht'
    refine hrep.safe (_root_.PrimSpec.safe _ td σ _ hholds ⟨hvlen, hvall⟩) fun c hc ps r hf => ?_
    obtain ⟨cctx, r', hcenv, hbody, heq⟩ := Value.hasType_closure_iff.mp hf
    injection heq with _ hr
    subst hr
    exact ihcalls c hc (Env.hasType_extend (hat c hc) hcenv) (by simpa using hbody)
  | _ => grind [Value.HasType]

/-- `Apply d td gs args v`: calling `d` with `args` among the globals `gs` returns `v`.

`ArgsHaveType` makes ill-typed or wrong-arity calls stuck, and lets `Apply.hasType` use
`d.parameters` as the body's typing context. -/
public inductive FuncDecl.Apply (d : FuncDecl) (td : TypeDecls) (gs : Globals) :
    List Value → Value → Prop where
  |
  EApply (args : List Value) :
    ArgsHaveType td d.parameters args → Eval td (d.callEnv gs args) d.body v → Apply d td gs args v

/-- No environment hypothesis is needed: `Apply`'s `ArgsHaveType` gives it via
`Env.hasType_callEnv`. -/
public theorem FuncDecl.Apply.hasType {d : FuncDecl} {td : TypeDecls} {gs : Globals}
    {args : List Value} {v : Value} (h : d.Apply td gs args v) (hgs : Globals.WellTyped td gs)
    (hd : d.WellTyped td gs) : v.HasType td d.resultType := by
  cases h with
  | EApply _ hargs hbody =>
    exact hbody.hasType (Env.hasType_callEnv hgs hargs) (by simpa [FuncDecl.callEnv] using hd)

/-- [tag:global_call_lookup] A call to an unshadowed global name is an `Apply` of its declaration.
`hb` and `hd` mirror `Env.lookup` (bindings first, then globals) and are usually discharged by
`simp`.  This lets proofs about a caller use theorems about its callees instead of unfolding them. -/
public theorem FuncDecl.apply_of_eval_app {td : TypeDecls} {env : Env} {x : String} {d : FuncDecl}
    {args : List Expression} {v : Value} (hd : env.globals.lookup x = some d)
    (hb : env.bindings.lookup x = none) (h : Eval td env (.app (.varRef x) args) v) :
    ∃ vs, args.length = vs.length ∧ (∀ p ∈ args.zip vs, Eval td env p.1 p.2) ∧
      d.Apply td env.globals vs v := by
  cases h with
  | EApp f as hf hlen hargs hat hbody =>
    have hx := Eval.varRef_inv hf
    rw [Env.lookup_of_globals hb, hd, Option.map_some, Option.some.injEq] at hx
    simp only [Globals.value, Globals.env, Env.closure, Value.closure.injEq] at hx
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hx
    exact ⟨_, hlen, hargs, .EApply _ hat (by simpa [FuncDecl.callEnv, Globals.env] using hbody)⟩

/-- Converse of `FuncDecl.apply_of_eval_app` [ref:global_call_lookup], for forward proofs. -/
public theorem FuncDecl.eval_app_of_apply {td : TypeDecls} {env : Env} {x : String} {d : FuncDecl}
    {args : List Expression} {vs : List Value} {v : Value} (hd : env.globals.lookup x = some d)
    (hb : env.bindings.lookup x = none) (hlen : args.length = vs.length)
    (hargs : ∀ p ∈ args.zip vs, Eval td env p.1 p.2) (h : d.Apply td env.globals vs v) :
    Eval td env (.app (.varRef x) args) v := by
  cases h with
  | EApply _ hat hbody =>
    refine Eval.EApp _ _ (Eval.EVarRef _ ?_) hlen hargs hat
      (by simpa [FuncDecl.callEnv, Globals.env] using hbody)
    rw [Env.lookup_of_globals hb, hd, Option.map_some]
    simp [Globals.value, Globals.env, Env.closure]

public theorem Globals.apply_hasType {td : TypeDecls} {gs : Globals} {x : String} {d : FuncDecl}
    {args : List Value} {v : Value} (hgs : Globals.WellTyped td gs) (hx : gs.lookup x = some d)
    (h : d.Apply td gs args v) : v.HasType td d.resultType :=
  h.hasType hgs (hgs x d hx)

/-- `p.Apply x args v`: calling `p`'s declaration named `x` with `args` returns `v`, with `p`'s
globals and type declarations in scope. -/
public inductive Program.Apply (p : Program) (x : String) : List Value → Value → Prop where
  |
  call (d : FuncDecl) :
    p.lookup x = some d → d.Apply p.typeDecls p.globals args v → Apply p x args v

/-- Top-level soundness: `Program.WellTyped` (checked by `Program.check`) covers every call. -/
public theorem Program.Apply.hasType {p : Program} {x : String} {d : FuncDecl} {args : List Value}
    {v : Value} (h : p.Apply x args v) (hp : p.WellTyped) (hx : p.lookup x = some d) :
    v.HasType p.typeDecls d.resultType := by
  cases h with
  | call d' hx' hbody =>
    obtain rfl : d' = d := by grind
    exact Globals.apply_hasType hp hx' hbody
