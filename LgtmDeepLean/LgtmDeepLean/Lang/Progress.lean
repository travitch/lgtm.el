module

public import LgtmDeepLean.Lang.Eval
public import LgtmDeepLean.Lang.Eval.Unique

/-! # Going wrong

`Eval.hasType` is preservation: an expression that has a value and a type has a value *of* that
type.  Progress is the other half — that a well-typed expression is never stopped by its own
ill-formedness — and in a big-step semantics it cannot be stated as "a well-typed expression has a
value".  Two things that are nothing to do with typing already make that false:

* a global may call itself, so a body may diverge, and a relational big-step evaluator says nothing
  about the difference between diverging and going wrong — both are `¬∃ v, Eval td env e v`;
* `Expression.unreachable` has no rule by design (`Eval.not_unreachable`), so an expression reaching
  one has no value however well typed it is.  That is the whole point of the form.

So progress is stated negatively instead, over a relation that says what *going wrong* is.  `Stuck
td env e` holds when evaluating `e` under `env` reaches a form that no rule of `Eval` can fire on —
a condition that is not a `bool`, a field the value does not carry, a match with no alternative for
the constructor it was handed.  Progress is then `¬Stuck`, and divergence and `unreachable` cost it
nothing: neither is a derivation of this relation.

## How the rules are arrived at

One recipe, applied to each rule of `Eval` in turn.  Reading a rule's premises left to right, each
one either evaluates a subexpression or asks something of a value an earlier premise produced, and
each gives a rule here:

* *propagation* — a subexpression that must be evaluated is itself stuck.  `iteCond` is `ite`'s, and
  `iteThen` and `iteElse` are the two a conditional needs instead of one, since which branch is
  evaluated depends on the condition's value.  A subexpression no evaluation reaches contributes no
  rule: nothing here mentions the branch a conditional did not take, exactly as `Eval` mentions
  neither.
* *mismatch* — every subexpression evaluated, and what came back is not what the rule matches on.
  `iteNotBool` is `ite`'s, and `Value.IsBool` and its neighbours below are what those rules
  negate.

A rule of `Eval` whose premises are all evaluations and whose result is built by a function
therefore has propagation rules and no mismatch rule: `structNew`, `indNew` and `tupleNew` are
stuck only where a field, an argument or an element is, and `lam`, the literals, `lnil` and
`optionNone` are never stuck at all.

Some rules are deliberately *not* here.  `Expression.unreachable` has none, for the reason it has
no rule in `Eval`: reaching one is something a proof rules out, not something the type checker did.
And nothing says a struct update that names a field the struct does not have is stuck —
`FieldValues.update` drops it and the update has a value, so that is an ill-typed expression with
the wrong answer rather than no answer.

## What this is for

`Progress` below is the theorem the relation exists to state.  `Value.beqFields?` matches struct
fields by name, so two values of one struct type built with their fields in different orders still
have a comparison; `Stuck.eval_pairEquals` is such a pair.

What a proof of the theorem still needs is canonical forms for `Value.HasType`, `ArgsHaveType`
rebuilt from the argument types, and the totality of the two comparisons on the types their forms
insist on.  `Value.cmp?_isSome_of_orderable` is the ordering's and `Value.beq?_isSome_of_comparable`
equality's.  A primitive needs neither directly: `Stuck.not_prim_of_infer` reads `PrimSpec.safe`
for a well-typed one, leaving only the closure bodies it calls. -/

/-- `Stuck td env e`: evaluating `e` under `env` reaches a form no rule of `Eval` can fire on.

This is the relation progress is stated over, and it is `Eval` read for failure: see the module
docstring for the recipe that produced the rules, and `Stuck.not_unreachable` for the one form that
is stuck in `Eval` and absent here. -/
public inductive Stuck (td : TypeDecls) : Env → Expression → Prop where
  /-- A call evaluates its function, then its arguments, then the body under them, so it is stuck
wherever any of those is.  Between them is the one failure a call has of its own: arguments that do
not fit the closure's parameters, which is `ArgsHaveType` and so covers the wrong number of them as
well as the wrong types. -/
  | appFn : Stuck td env f → Stuck td env (.app f args)
  | appFnNotClosure : Eval td env f v → ¬v.IsClosure → Stuck td env (.app f args)
  | appArg {args : List Expression} {arg : Expression} :
    arg ∈ args → Stuck td env arg → Stuck td env (.app f args)
  |
  appArgs :
    Eval td env f (.closure cbindings cglobals ps body) →
      args.length = vs.length →
      (∀ p ∈ args.zip vs, Eval td env p.1 p.2) → ¬ArgsHaveType td ps vs → Stuck td env (.app f args)
  /-- The body of the function, under the bindings the call made: where a call diverges, and the one
rule here that says nothing about the expression it is a rule for. -/
  |
  appBody :
    Eval td env f (.closure cbindings cglobals ps body) →
      args.length = vs.length →
      (∀ p ∈ args.zip vs, Eval td env p.1 p.2) →
      ArgsHaveType td ps vs →
      Stuck td (Env.extend ⟨cbindings, cglobals⟩ ps vs) body → Stuck td env (.app f args)
  /-- A conditional is stuck in its condition, on a condition that is not a `bool`, or in the branch
the condition chose.  Two branch rules rather than one, as `Eval` has two rules rather than one: the
branch that did not run is not mentioned, so a conditional guarding an unevaluable branch with a
condition that never chooses it is not stuck. -/
  | iteCond : Stuck td env c → Stuck td env (.ite c thn els)
  | iteNotBool : Eval td env c v → ¬v.IsBool → Stuck td env (.ite c thn els)
  | iteThen : Eval td env c (.bool true) → Stuck td env thn → Stuck td env (.ite c thn els)
  | iteElse : Eval td env c (.bool false) → Stuck td env els → Stuck td env (.ite c thn els)
  /-- A conjunction is stuck in its left operand, on a left operand that is not a `bool`, or — only
where that operand came out `true` — in its right operand or on a right operand that is not a
`bool`.  A `false` on the left settles the result, so nothing about the right operand can stop it,
which is the short-circuit read as a failure. -/
  | boolAndLeft : Stuck td env l → Stuck td env (.boolAnd l r)
  | boolAndLeftNotBool : Eval td env l v → ¬v.IsBool → Stuck td env (.boolAnd l r)
  | boolAndRight : Eval td env l (.bool true) → Stuck td env r → Stuck td env (.boolAnd l r)
  |
  boolAndRightNotBool :
    Eval td env l (.bool true) → Eval td env r v → ¬v.IsBool → Stuck td env (.boolAnd l r)
  /-- A disjunction is the same relation with the short circuit the other way round: a `true` on the
left settles it, so the right operand is reached only from a `false`. -/
  | boolOrLeft : Stuck td env l → Stuck td env (.boolOr l r)
  | boolOrLeftNotBool : Eval td env l v → ¬v.IsBool → Stuck td env (.boolOr l r)
  | boolOrRight : Eval td env l (.bool false) → Stuck td env r → Stuck td env (.boolOr l r)
  |
  boolOrRightNotBool :
    Eval td env l (.bool false) → Eval td env r v → ¬v.IsBool → Stuck td env (.boolOr l r)
  /-- A negation is stuck in its operand or on an operand that is not a `bool`, and that is all
rules over one operand can be.  No short circuit to read as a failure, unlike `and` and `or`: there
is no second operand for a value to make unreachable. -/
  | boolNotOperand : Stuck td env e → Stuck td env (.boolNot e)
  | boolNotNotBool : Eval td env e v → ¬v.IsBool → Stuck td env (.boolNot e)
  /-- A comparison is stuck in either operand — both are always evaluated, so neither rule mentions
the other operand — or on a pair of values `Value.beq?` has no answer for.  That is a closure on
either side, or two values that disagree about the type they carry, and `Ty.comparable` is the type
checker's side of it. -/
  | equalsLeft : Stuck td env l → Stuck td env (.equals l r)
  | equalsRight : Stuck td env r → Stuck td env (.equals l r)
  |
  equalsIncomparable :
    Eval td env l v₁ → Eval td env r v₂ → Value.beq? v₁ v₂ = none → Stuck td env (.equals l r)
  /-- An ordering is the same rules with `Value.lt?` in place of `Value.beq?`, and
`Ty.orderable` is what rules the last out. -/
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
  /-- A `let` is stuck in what it binds, or in its body under that binding. -/
  | letBound : Stuck td env e → Stuck td env (.let_ x e body)
  |
  letBody :
    Eval td env e v₁ →
      Stuck td ⟨(x, v₁) :: env.bindings, env.globals⟩ body → Stuck td env (.let_ x e body)
  /-- A name neither the bindings nor the globals supply.  This is the only rule with no premise
about a subexpression, because a `varRef` has none: it is stuck or it is a value. -/
  | varRefUnbound : env.lookup x = none → Stuck td env (.varRef x)
  /-- Building a struct is stuck exactly where one of its fields is.  There is no mismatch rule:
every field that has a value gives the value its name, and the struct is those fields — which is
also why a `structNew` naming fields the declaration does not have is ill typed rather than
stuck. -/
  |
  structNewField {fes : List (FieldName × Expression)} {p : FieldName × Expression} :
    p ∈ fes → Stuck td env p.2 → Stuck td env (.structNew name fes)
  /-- Reading a field is stuck in its operand, on an operand that is not a struct value, or on a
struct value that does not carry the field.  The field is looked up in the *value*, so this last is
a fact about what was built rather than about what was declared. -/
  | structGetOperand : Stuck td env e → Stuck td env (.structGet e f)
  | structGetNotStruct : Eval td env e v → ¬v.IsStruct → Stuck td env (.structGet e f)
  |
  structGetMissing :
    Eval td env e (.struct name fvs) → fvs.lookup f = none → Stuck td env (.structGet e f)
  /-- An update is stuck in its operand, on an operand that is not a struct value, or in one of the
expressions it rebinds a field with.  A field it names that the struct does not have is not one of
them: `FieldValues.update` drops it, so such an update has a value — the wrong one, which is what
typing rules out rather than what this relation describes. -/
  | structUpdateOperand : Stuck td env e → Stuck td env (.structUpdate e fes)
  | structUpdateNotStruct : Eval td env e v → ¬v.IsStruct → Stuck td env (.structUpdate e fes)
  |
  structUpdateField {fes : List (FieldName × Expression)} {p : FieldName × Expression} :
    p ∈ fes → Stuck td env p.2 → Stuck td env (.structUpdate e fes)
  /-- Applying a constructor is stuck exactly where one of its arguments is, the way building a
struct is stuck where one of its fields is, and for the same reason. -/
  |
  indNewArg {args : List Expression} {arg : Expression} :
    arg ∈ args → Stuck td env arg → Stuck td env (.indNew name c args)
  /-- A match is stuck in its scrutinee, on a scrutinee that is not a value of an inductive type, on
a value whose constructor no alternative names, or in the alternative that was chosen.  The third is
non-exhaustiveness, which is what the type checker insists on; the alternative is found by name, so
nothing here depends on where the declaration or the match put it. -/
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
  /-- Arithmetic is stuck in either operand or on either operand that is not an `int`.  Both are
always evaluated, so each rule mentions one operand only. -/
  | plusLeft : Stuck td env e₁ → Stuck td env (.plus e₁ e₂)
  | plusLeftNotInt : Eval td env e₁ v → ¬v.IsInt → Stuck td env (.plus e₁ e₂)
  | plusRight : Stuck td env e₂ → Stuck td env (.plus e₁ e₂)
  | plusRightNotInt : Eval td env e₂ v → ¬v.IsInt → Stuck td env (.plus e₁ e₂)
  | minusLeft : Stuck td env e₁ → Stuck td env (.minus e₁ e₂)
  | minusLeftNotInt : Eval td env e₁ v → ¬v.IsInt → Stuck td env (.minus e₁ e₂)
  | minusRight : Stuck td env e₂ → Stuck td env (.minus e₁ e₂)
  | minusRightNotInt : Eval td env e₂ v → ¬v.IsInt → Stuck td env (.minus e₁ e₂)
  /-- An option holding a value is stuck exactly where that value is.  An empty one is never
stuck. -/
  | optionSomeInner : Stuck td env e → Stuck td env (.optionSome e)
  /-- A match on an option is stuck in its scrutinee, on a scrutinee that is not an option, or in
the case the scrutinee chose.  There is no rule for an option whose case is missing, where
`indMatchNoAlt` is one: an option has two cases and the form carries both. -/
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
  /-- A success and a failure are each stuck exactly where the value they wrap is.  Neither has a
mismatch rule: whatever came back is what gets wrapped, the way `optionSome`'s is. -/
  | exceptOkInner : Stuck td env e → Stuck td env (.exceptOk ty e)
  | exceptErrorInner : Stuck td env e → Stuck td env (.exceptError ty e)
  /-- A match on an except is stuck in its scrutinee, on a scrutinee that is not an except, or in
the case the scrutinee chose.  A match on an option's rules with `Value.IsExcept` in place of
`Value.IsOption` and a binding in both case rules rather than in one: an except has two cases and
the form carries both, so there is no rule for a case that is missing, and an error is a value like
any other rather than a failure. -/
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
  /-- A cons is stuck in either operand, or on a tail that is not a list.  Nothing is asked of the
head: a list's element type is whatever the head turned out to be. -/
  | lconsHead : Stuck td env e₁ → Stuck td env (.lcons e₁ e₂)
  | lconsTail : Stuck td env e₂ → Stuck td env (.lcons e₁ e₂)
  | lconsTailNotList : Eval td env e₂ v → ¬v.IsList → Stuck td env (.lcons e₁ e₂)
  /-- A match on a list is stuck in its scrutinee, on a scrutinee that is not a list, or in the case
the scrutinee chose.  A match on an option's rules with `Value.IsList` in place of
`Value.IsOption`: a list has two cases and the form carries both, so there is no rule for a case that
is missing, and the empty list is a value like any other rather than a failure.  What the non-empty
case adds is the second name in the environment its body is stuck under. -/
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
  /-- Building a tuple is stuck exactly where one of its elements is.  How many elements there are
is not checked against anything, so there is nothing else it could be. -/
  |
  tupleNewElem {es : List Expression} {e : Expression} :
    e ∈ es → Stuck td env e → Stuck td env (.tupleNew es)
  /-- Reading an element is stuck in its operand, on an operand that is not a tuple, or on a tuple
with nothing at the index.  The index is read off the expression rather than evaluated, so the last
is a fact about the value's length alone. -/
  | tupleGetOperand : Stuck td env e → Stuck td env (.tupleGet e i)
  | tupleGetNotTuple : Eval td env e v → ¬v.IsTuple → Stuck td env (.tupleGet e i)
  | tupleGetIndex : Eval td env e (.tuple vs) → vs[i]? = none → Stuck td env (.tupleGet e i)
  /-- A primitive is stuck when it resolves to no spec, in an operand, or wherever its implementation
goes wrong once the operands have values: a run along calls that answered reaches a dead end, a call
of something that is not a closure, a call whose arguments do not fit, or a call whose body is
stuck.  The calls before that point are `EPrim`'s premises, so the run is one `Eval` could take. -/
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

/-- An `unreachable` is not stuck, and the omission is deliberate.

`Eval` has no rule for the form, so an expression reaching one has no value — but that is what the
form is *for*: reaching it is something a proof rules out, where everything this relation describes
is something the type checker was supposed to have ruled out already.  Progress would be false of a
relation that included it, and would say nothing about typing.

So `¬∃ v, Eval td env e v` has three sources and this relation covers one of them: going wrong,
divergence, and an `unreachable` reached. -/
public theorem Stuck.not_unreachable {td : TypeDecls} {env : Env} {t : Ty} {why : String} :
    ¬Stuck td env (.unreachable t why) := by
  rintro h
  cases h

/-- Two runs whose calls all evaluated agree on every call they share: `Eval.unique` at the body. -/
private theorem Stuck.callsAgree {td : TypeDecls} {tr tr' : List CallRec}
    (h : ∀ c ∈ tr, Eval td (Env.extend ⟨c.cb, c.cg⟩ c.ps c.args) c.body c.res)
    (h' : ∀ c ∈ tr', Eval td (Env.extend ⟨c.cb, c.cg⟩ c.ps c.args) c.body c.res) :
    Prog.CallsAgree tr tr' := fun c hc c' hc' hfn hargs => by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := Value.closure.inj hfn
  have := h' c' hc'
  rw [← h₁, ← h₂, ← h₃, ← h₄, ← hargs] at this
  exact Eval.unique (h c hc) this

/-- Having a value excludes being stuck: an expression that evaluates to something does not reach a
form no rule of `Eval` can fire on.

This is the theorem that makes a progress proof about one declaration a *corollary* of the proof
that the declaration returns something, rather than the same induction written a second time for
failure.  A theorem of the shape `∃ v, d.Apply ... v` gives `¬Stuck td (d.callEnv ...) d.body`
for nothing, and it needs no more hypotheses than the construction proof did — see
`CommentThread.linearize.not_stuck_body`, which is one line over
`CommentThread.linearize.apply_exists`.

The proof is an induction on the `Eval` derivation, and the two kinds of rule `Stuck` has are
refuted two different ways:

* a *propagation* rule speaks of a subexpression that must be evaluated, so there is a
  subderivation, and the induction hypothesis is exactly its refutation.  Where `Eval`'s premise
  runs over a `List.zip` — one evaluation per element — the induction hypothesis does too, and
  `List.exists_mem_zip_left` is what reads it back at the one element `Stuck` names.
* a *mismatch* rule carries an `Eval` premise of its own for the value it then objects to, and
  `Eval.unique` identifies that value with the one the derivation at hand produced.  That is the
  whole of what determinism buys here, and it is why these cases are one line apiece.

The `prim` rules are the one place more is needed: a run of the implementation that went wrong did
so along calls that agree with the ones this derivation replayed (`Eval.unique` at each body), so
the replay carries on from where it went wrong (`Prog.Reaches.replays`), which no replay can do from
a dead end. -/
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
    | lconsHead h => exact ih₁ h
    | lconsTail h => exact ih₂ h
    | lconsTailNotList hev hn => obtain rfl := Eval.unique h₂ hev; exact hn ⟨_, rfl⟩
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
    -- Each rule that runs the implementation reaches a point along calls that agree with the ones
    -- this derivation replayed, so the replay carries on from that point — which no replay can do
    -- from a dead end or a call of a non-closure, and which makes the call one this derivation made.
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

/-! ## Refuting a derivation, form by form

`¬Stuck` read along a body is what a progress proof about one declaration does, and it is the same
work at every form: take the relation apart, and refute each of that form's rules in turn.  A
propagation rule is refuted by `¬Stuck` of the subexpression it propagates from, and a mismatch rule
by *reading* the value a subexpression produced — every one of them carries an `Eval` premise, which
is why the lemmas below ask for hypotheses about what the subexpressions can evaluate to rather than
for evaluations of them.

Those hypotheses are stated over *every* value a subexpression can produce, not over one.  That is
what a mismatch rule hands over — the `Eval` premise it carries is a derivation of its own.

`Eval.unique` says it produces the same value as the caller's, so the quantifier is no cost to a
caller that has an evaluation in hand: `Eval.Yields.forall_eval` (Eval/Yields.lean) discharges one
of these hypotheses at the single value, which is what every `∀ v, Eval td env e v → P v` below
amounts to.  Where a subexpression is determined — a `varRef`, a `lam` — `Eval.varRef_inv` and
`Eval.lam_inv` answer for every value.

A form whose calls are the thing that can go wrong gets one hypothesis per element or pair rather
than one over the list, matching the rules: `Eval`'s premises run over a zip because a mapping
evaluates every call, where `Stuck` names the one element whose call went wrong.  The
`ArgsHaveType` clause and the `¬Stuck` clause are bundled into that one hypothesis, since a caller
proves both from the same facts about the element.

One lemma per form the model's bodies use, each asking for the premises of its own rules and
nothing else — together with the except forms, which nothing uses yet and which are here so
that the first body to write one is not the thing that has to supply them. -/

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

/-- A `let` is not stuck where what it binds is not stuck and its body is not stuck under any
binding that expression can produce.  The rules of `Stuck` it has, one apiece. -/
public theorem Stuck.not_let {td : TypeDecls} {env : Env} {x : String} {e body : Expression}
    (he : ¬Stuck td env e)
    (hbody : ∀ v, Eval td env e v → ¬Stuck td ⟨(x, v) :: env.bindings, env.globals⟩ body) :
    ¬Stuck td env (.let_ x e body) := by
  rintro hs
  cases hs with
  | letBound h => exact he h
  | letBody hev h => exact hbody _ hev h

/-- Reading a field is not stuck where its operand is not stuck and every value that operand can
produce carries the field.  One hypothesis refutes both mismatch rules: a value `Value.field?`
answers for is a struct value, and the answer is what `structGetMissing` says there is none of. -/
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

/-- The same at an operand that is a name the environment binds, which is where most field reads in
a body are: the operand is determined, so what it produces is that value and the field hypothesis
collapses to one read. -/
public theorem Stuck.not_structGet_varRef {td : TypeDecls} {env : Env} {x : String}
    {v : Value} {f : FieldName} {w : Value}
    (hx : env.lookup x = some v) (hf : v.field? f = some w) :
    ¬Stuck td env (.structGet (.varRef x) f) :=
  Stuck.not_structGet (Stuck.not_varRef hx) fun u hu => by
    rw [Option.some.inj ((Eval.varRef_inv hu).symm.trans hx)]
    exact ⟨w, hf⟩

/-- Building a struct is not stuck where none of its fields is: it has the one rule, and no mismatch
rule for a caller to refute. -/
public theorem Stuck.not_structNew {td : TypeDecls} {env : Env} {name : String}
    {fes : List (FieldName × Expression)} (hfes : ∀ p ∈ fes, ¬Stuck td env p.2) :
    ¬Stuck td env (.structNew name fes) := by
  rintro hs
  cases hs with
  | structNewField hmem h => exact hfes _ hmem h

/-- A call to a name the environment binds to a closure is not stuck where no argument is stuck, the
values the arguments can produce fit the closure's parameters, and the body is not stuck under them.

The closure is given by the binding rather than existential, which is what lets the last two
hypotheses speak of *this* closure's parameters and body: a `varRef` is determined, so the closure
`appArgs` and `appBody` entered is the one the environment holds.  It is given as an `Env.closure`
rather than as a `Value.closure` of two halves, because that is the form a `lam` evaluates to
(`Eval.lam_inv`) and the form `Globals.value` builds — and it is what makes the body's environment
an `Env.extend` of the environment the closure captured. -/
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

/-- And a call to a name the *globals* declare, which is how a body calls another declaration.

`Stuck.not_app_varRef` at the closure `Env.lookup` builds out of the table, so that the body's
environment is the one a call really evaluates it in — `FuncDecl.callEnv`, which is what every
theorem about a declaration is stated over.  The two hypotheses are what `Env.lookup` consults, in
the order it consults them, exactly as in `FuncDecl.apply_of_eval_app`. -/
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

/-- A comparison is not stuck where neither operand is and every pair of values they can produce has
an answer.  `Ty.comparable` is the type checker's side of that third hypothesis, and
`Value.beq?_isSome_of_comparable` derives it for typed values. -/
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

/-- An ordering is the same rules with `Value.le?` in place of `Value.beq?`. -/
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

/-- Arithmetic is not stuck where neither operand is and both produce `int`s.  Two rules per
operand, because both operands are always evaluated. -/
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

/-- A negation is not stuck where its operand is not stuck and produces `bool`s, and that is all
either of its rules can be. -/
public theorem Stuck.not_boolNot {td : TypeDecls} {env : Env} {e : Expression}
    (he : ¬Stuck td env e) (hb : ∀ v, Eval td env e v → v.IsBool) :
    ¬Stuck td env (.boolNot e) := by
  rintro hs
  cases hs with
  | boolNotOperand h => exact he h
  | boolNotNotBool hev hn => exact hn (hb _ hev)

/-- A match on an option whose empty case is an `unreachable` is not stuck where its scrutinee is not
stuck, produces options, and leaves the other case not stuck under whatever it bound.

The empty case needs nothing: `Stuck.not_unreachable` refutes `optionMatchNone` whatever the
scrutinee did, which is the same omission `Eval.optionMatch_unreachable_inv` reads the other way. -/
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

/-- A success and a failure are each not stuck where the value they wrap is not stuck.  One rule
apiece and no mismatch rule to refute, the way `optionSome` has none: whatever came back is what
gets wrapped. -/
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

/-- A match on an except is not stuck where its scrutinee is not stuck, produces excepts, and leaves
whichever case ran not stuck under what that case bound.  The rules of `Stuck` it has, one
apiece.

Both cases are asked about, where `Stuck.not_optionMatch_unreachable` asks about one: the shape the
model writes there is an `unreachable` on the empty case, which `Stuck.not_unreachable` refutes
whatever the scrutinee did, while either case of an except binds a name and either may be the one
that runs.  A caller whose error case *is* an `unreachable` spends that fact here instead —
`fun _ _ => Stuck.not_unreachable` discharges `herr` — so this covers that shape too. -/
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

/-- A cons is not stuck where neither operand is and the tail produces lists.  Nothing is asked of
the head: a list's element type is whatever the head turned out to be. -/
public theorem Stuck.not_lcons {td : TypeDecls} {env : Env} {e₁ e₂ : Expression}
    (h₁ : ¬Stuck td env e₁) (h₂ : ¬Stuck td env e₂)
    (hl : ∀ v, Eval td env e₂ v → v.IsList) : ¬Stuck td env (.lcons e₁ e₂) := by
  rintro hs
  cases hs with
  | lconsHead h => exact h₁ h
  | lconsTail h => exact h₂ h
  | lconsTailNotList hev hn => exact hn (hl _ hev)

/-- A primitive is not stuck where it resolves, no operand is stuck, and every run of its
implementation over the operands' values, along calls that fit and answered, is at an answer or at a
call of a closure that fits and is not stuck.

The generic refutation every primitive goes through: what a caller proves about a particular one is
the last hypothesis, read off its implementation. -/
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

/-- A well-typed primitive is not stuck where no operand is and no closure body its implementation
reaches is: `PrimSpec.safe` rules out the dead ends, the calls of non-closures and the calls with
arguments that do not fit, leaving only the bodies to the caller. -/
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

/-- Calling `f` on `vs` does not go wrong, where `f` is a closure: a hypothesis about a function
value a body calls but does not define, such as one carried in a struct field. -/
@[expose] public def Value.CallNotStuck (td : TypeDecls) (f : Value) (vs : List Value) : Prop :=
  ∀ cb cg ps body, f = .closure cb cg ps body → ¬Stuck td (Env.extend ⟨cb, cg⟩ ps vs) body

/-- And calling `f` on `vs` answers, where `f` is a closure. -/
@[expose] public def Value.CallYields (td : TypeDecls) (f : Value) (vs : List Value) : Prop :=
  ∀ cb cg ps body, f = .closure cb cg ps body → ∃ v, Eval td (Env.extend ⟨cb, cg⟩ ps vs) body v

/-- A call that answers does not go wrong: evaluation is deterministic, so a derivation of the body's
value rules out every `Stuck` derivation (`Eval.not_stuck`). -/
public theorem Value.CallYields.callNotStuck {td : TypeDecls} {f : Value} {vs : List Value}
    (h : Value.CallYields td f vs) : Value.CallNotStuck td f vs := fun cb cg ps body hf =>
  let ⟨_, hv⟩ := h cb cg ps body hf; Eval.not_stuck hv

/-! ### Forms whose operand has a known value

Where a body's operand is determined, the lemmas below take its evaluation instead of a
`∀ v, Eval … → …` hypothesis, and `Eval.unique` collapses the rules that mention another value. -/

/-- A conditional whose condition evaluates to `false` is not stuck where its else branch is not. -/
public theorem Stuck.not_ite_false {td : TypeDecls} {env : Env} {c thn els : Expression}
    (hc : Eval td env c (.bool false)) (hels : ¬Stuck td env els) :
    ¬Stuck td env (.ite c thn els) := by
  rintro hs
  cases hs with
  | iteCond h => exact Eval.not_stuck hc h
  | iteNotBool hev hn => exact hn (Eval.unique hev hc ▸ ⟨false, rfl⟩)
  | iteThen hev _ => cases Eval.unique hev hc
  | iteElse _ h => exact hels h

/-- A match on an option is not stuck where its scrutinee is not stuck, produces options, and
leaves whichever case ran not stuck. -/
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

/-- A match on a value of an inductive type is not stuck where the alternative its constructor picks
is not. -/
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

/-- A call whose function evaluates to a known closure, which is `Stuck.not_app_varRef` for a
function that is not a name — a closure read out of a struct field, say. -/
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

/-- Progress: no expression that checks goes wrong, under any environment the context it checks in
describes.

`Eval.hasType`'s counterpart, and stated under the same two hypotheses: the environment agrees with
the context, and the expression has a type under that context extended with the globals' signatures.

A property of `td` rather than a theorem, because it is not proved: see the module docstring for
what a proof of it still needs. -/
@[expose] public def Progress (td : TypeDecls) : Prop :=
  ∀ (env : Env) (ctx : Context) (e : Expression) (t : Ty),
    Env.HasType td env ctx →
      e.infer td (ctx ++ Globals.types env.globals) = some t → ¬Stuck td env e


/-- A struct of two `int` fields: the smallest declaration two values of one type can be written
against in two different orders. -/
@[expose] public def Stuck.pairDecls : TypeDecls :=
  { ss := Structs.ofDecls [{ name := "P", fields := [("a", .int), ("b", .int)] }] }

/-- Two `P`s with the same fields bound to the same values, written in opposite orders, compared. -/
@[expose] public def Stuck.pairEquals : Expression :=
  .equals (.structNew "P" [("a", .intLit 1), ("b", .intLit 2)])
    (.structNew "P" [("b", .intLit 2), ("a", .intLit 1)])

/-- It checks: both operands are of the one struct type, and that type is comparable — the fields it
declares are `int`s, so the walk `Ty.comparable` does reaches no function type and no hashmap. -/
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

/-- A `structNew` of two `int` literals has the one value: its fields under the names they were
written under, holding what the literals evaluate to.

The names are what `EStructNew`'s first premise pins down and the values are what its second
evaluates, so this is the rule read backwards — which is what taking `Stuck.equalsIncomparable`
apart needs, since that rule speaks of the values its operands produced. -/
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

/-- And it evaluates: both operands produce a struct value, and comparing the two has an answer
— `true`, since the fields are matched by the names they were written under rather than by where
they were written. -/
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

/-- So it is not stuck.

Taking the relation apart is what says so: it could hold with either operand stuck, which is a
field's expression stuck and an `intLit` is not, or with the comparison without an answer, which
`Value.beqFields?` matching fields by name rules out. -/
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
