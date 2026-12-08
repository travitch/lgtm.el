module

public import LgtmDeepLean.Lang.IR
public import LgtmDeepLean.Lang.TypeCheck
public import LgtmDeepLean.Lang.Value
public import LgtmDeepLean.Lang.Prim

/-! # Evaluation

The relational semantics of the IR, and its soundness: evaluating a well-typed expression produces
a value of the type inferred for it.  Values, environments, and what it means for either to have a
type live in `Value.lean`. -/

/-- This is a relational evaluator for expressions under a given `Env` (environment).

This is the bridge from the deeply-embedded DSL to logical terms we can reason about
using standard Lean techniques.  The `Expression` is the DSL term while the `Value` is
how it would be evaluated in Lean.  Proofs are over the latter, which can use the full
Lean standard library.

`td` is carried only so that `EApp` can state `ArgsHaveType`: nothing here consults a type
declaration to compute anything.  A `structNew` is a name and the values its fields were given, a
`structGet` reads a field out of the value it finds, and a `structUpdate` rebinds the fields it names,
so evaluation needs no more of a struct than the value carries.  An `indNew` and an `indMatch` are
the same: the value carries the constructor it was built by, which is all the match needs to find its
alternative.  Whether that agrees with the declaration is the type checker's business, and
`Eval.hasType` is where the two meet. -/
public inductive Eval (td : TypeDecls) : Env → Expression → Value → Prop where
  |
  ELam (ps : List (String × Ty)) (body : Expression) :
    Eval td env (.lam ps body) (env.closure ps body)
  /-- A call evaluates its function and its arguments, then the body in the closure's environment
extended with the parameters. -/
  |
  EApp (f : Expression) (args : List Expression) :
    Eval td env f (.closure cbindings cglobals ps body) →
      args.length = vs.length →
      (∀ p ∈ args.zip vs, Eval td env p.1 p.2) →
      ArgsHaveType td ps vs →
      Eval td (Env.extend ⟨cbindings, cglobals⟩ ps vs) body v → Eval td env (.app f args) v
  | EBoolLit (b : Bool) : Eval td env (.boolLit b) (.bool b)
  /-- A conditional whose condition came out `true` evaluates its first branch, and one whose condition
came out `false` its second.

Two rules rather than one over a `Bool`, so that a proof taking an `ite` apart is left with the branch
that ran rather than with an `if` to reduce, and so that the branch not taken is not mentioned at all:
it is never evaluated, which is the whole of what a conditional does that a two-argument function
could not.

A condition that evaluates to anything but a `bool` leaves this stuck — the only thing that can go
wrong here, and exactly what typing rules out. -/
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
  /-- A negation evaluates its operand and hands back the other `bool`.

One rule rather than the two `boolAnd` and `boolOr` have, and over a `Bool` rather than split into
`true` and `false` cases: there is no second operand for a value to make unnecessary, so nothing is
short-circuited and no case of the operand's value is special.  An operand that comes out anything
but a `bool` leaves this stuck, which is the only thing that can go wrong here. -/
  |
  EBoolNot (e : Expression) : Eval td env e (.bool b) → Eval td env (.boolNot e) (.bool (!b))
  /-- A comparison evaluates both of its operands and hands back what comparing the two values said.

The comparison itself is `Value.beq?`, which is a function on values and mentions nothing about
evaluation; the premise is what makes a pair it has no answer for stuck.  That is a closure on either
side, or two values that disagree about the type they carry — the only things that can go wrong here,
and exactly what `Ty.comparable` and the two operands sharing a type rule out between them.

Both operands are always evaluated, unlike a conditional's branches: a comparison is a comparison of
two values, so neither is in a position to make the other unnecessary even where the answer would be
the same.

One rule rather than the two `ite` has, because what a proof is left with here is not a choice
between branches but the two values and what `Value.beq?` said about them — which
`Value.equiv_of_beq?` turns into `Value.Equiv`, Lean's own equality up to the order a struct carries
its fields in, and `Value.ne_of_beq?` into Lean's own `≠`. -/
  |
  EEquals (l r : Expression) :
    Eval td env l v₁ →
      Eval td env r v₂ → Value.beq? v₁ v₂ = some b → Eval td env (.equals l r) (.bool b)
  /-- An ordering evaluates both of its operands and hands back what comparing the two values said,
exactly as `EEquals` does, with `Value.lt?` in place of `Value.beq?`.

The premise is what makes a pair the comparison has no answer for stuck: a value of a type with no
ordering on either side — a `bool` and a hashmap among them, which `Value.beq?` does answer for — or
two values that disagree about the type they carry.  Those are the only things that can go wrong
here, and exactly what `Ty.orderable` and the two operands sharing a type rule out between them. -/
  |
  ELt (l r : Expression) :
    Eval td env l v₁ → Eval td env r v₂ → Value.lt? v₁ v₂ = some b → Eval td env (.lt l r) (.bool b)
  /-- The same rule read one answer wider: `Value.le?` and `Value.lt?` are one comparison, and which
of them a pair of equal values satisfies is the whole of what the two forms differ in. -/
  |
  ELe (l r : Expression) :
    Eval td env l v₁ → Eval td env r v₂ → Value.le? v₁ v₂ = some b → Eval td env (.le l r) (.bool b)
  /-- Let binds a variable that shadows any existing bindings.

    The bound value is available in the body of the let.  This is a non-recursive let. -/
  |
  ELet (x : String) (e : Expression) (body : Expression) :
    Eval td env e v₁ →
      Eval td ⟨(x, v₁) :: env.bindings, env.globals⟩ body v → Eval td env (.let_ x e body) v
  | EVarRef (x : String) : env.lookup x = some v → Eval td env (.varRef x) v
  /-- Building a struct evaluates each field's expression and keeps the result under that field's name.

The fields come out under the names they went in under and in the order they went in, which is what
`fes.map Prod.fst = fvs.map Prod.fst` says; the premise over the zip is then one evaluation per
field, the way `EApp`'s is one per argument.  Which names those are is not checked here — the
declaration is not consulted — so a `structNew` naming fields the struct does not have still
evaluates.  Being ill typed is what rules it out. -/
  |
  EStructNew (name : String) (fes : List (FieldName × Expression)) :
    fes.map Prod.fst = fvs.map Prod.fst →
      (∀ p ∈ fes.zip fvs, Eval td env p.1.2 p.2.2) →
      Eval td env (.structNew name fes) (.struct name fvs)
  /-- Reading a field evaluates the struct and hands back what that field is bound to.

Bound in the *value*, not declared in the struct: a field the value does not carry leaves this stuck,
which is the only thing that can go wrong here and is exactly what typing rules out. -/
  |
  EStructGet (e : Expression) (f : FieldName) :
    Eval td env e (.struct name fvs) → fvs.lookup f = some v → Eval td env (.structGet e f) v
  /-- Updating a struct evaluates it, evaluates each new field value, and rebinds those fields.

`FieldValues.update` rebinds in place, so the result carries the same fields in the same order as the
struct it came from and differs only in what the named ones hold.  Fields the update names that the
struct does not have are therefore dropped rather than added — again a case typing rules out. -/
  |
  EStructUpdate (e : Expression) (fes : List (FieldName × Expression)) :
    Eval td env e (.struct name fvs) →
      fes.map Prod.fst = us.map Prod.fst →
      (∀ p ∈ fes.zip us, Eval td env p.1.2 p.2.2) →
      Eval td env (.structUpdate e fes) (.struct name (FieldValues.update fvs us))
  /-- Applying a constructor evaluates one expression per data type it takes and keeps the values in
the order they were given, which is the order the constructor takes them in.

The premise is one evaluation per argument, the way `EStructNew`'s is one per field and `EApp`'s is
one per argument, with the lengths pinned down separately because `List.zip` stops at the shorter
list.  The two names are carried through as they were written: nothing here says the type has such a
constructor, or that it takes as many arguments as it was given.  Being ill typed is what rules those
out. -/
  |
  EIndNew (name : String) (c : CtorName) (args : List Expression) :
    args.length = vs.length →
      (∀ p ∈ args.zip vs, Eval td env p.1 p.2) → Eval td env (.indNew name c args) (.ind name c vs)
  /-- A match evaluates its scrutinee, takes the alternative for the constructor that built the value,
binds that alternative's names to the values the constructor carries, and evaluates its expression.

The alternative is found by name, so nothing here depends on where the declaration put a constructor
or on where the match put the alternative for it — which is how `Expression.inferAlts` reads them too,
resolving each alternative's constructor by name.  A match with no alternative for the value it was
handed is stuck, which is exactly what the exhaustiveness the type checker insists on rules out.

The names are bound the way a call binds its parameters — in front of the environment, so they shadow
it, and by `List.zip`, so a name repeated in one alternative takes the value of its leftmost
occurrence.  They are the alternative's own names: nothing about them survives into the value, which
is why the *type* of each has to come from the declaration when `Eval.hasType` types this. -/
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
  /-- An empty option evaluates to the empty value, and its annotation goes nowhere: a value carries no
type, so what the annotation is for is `Expression.infer` alone — exactly as `ENil` drops `lnil`'s. -/
  | ENone (ty : Ty) : Eval td env (.optionNone ty) (.option none)
  | ESome (e : Expression) : Eval td env e v → Eval td env (.optionSome e) (.option (some v))
  /-- A match on an option that came out empty evaluates its first case, and one on an option holding a
value binds that value to the name the second case gives and evaluates that.

Two rules rather than one, the way `ite` has two: a proof taking one apart is left with the case that
ran, and the case that did not run is not mentioned at all — only one of them is ever evaluated.

They are also the two rules `EIndMatch` is one rule for.  A `match` on an inductive type finds its
alternative by the constructor name the value carries, which is a lookup that may fail; an option has
two cases and the value is one of them, so there is nothing to resolve and no way for a match on an
option value to be stuck.  A scrutinee that evaluates to something that is not an option is the only
thing that can go wrong here, and that is what typing rules out.

The name is bound in front of the environment, so it shadows what was there, the way a `let`'s is. -/
  |
  EOptionMatchNone (scrut nbody : Expression) (x : String) (sbody : Expression) :
    Eval td env scrut (.option none) →
      Eval td env nbody v → Eval td env (.optionMatch scrut nbody x sbody) v
  |
  EOptionMatchSome (scrut nbody : Expression) (x : String) (sbody : Expression) :
    Eval td env scrut (.option (some w)) →
      Eval td ⟨(x, w) :: env.bindings, env.globals⟩ sbody v →
      Eval td env (.optionMatch scrut nbody x sbody) v
  /-- A success evaluates what it holds and wraps it, and a failure does the same with its error.
The annotation goes nowhere, as `ENone` drops `optionNone`'s: a value carries no type, so what the
annotation is for is `Expression.infer` alone. -/
  |
  EOk (ty : Ty) (e : Expression) :
    Eval td env e v → Eval td env (.exceptOk ty e) (.except (.ok v))
  |
  EError (ty : Ty) (e : Expression) :
    Eval td env e v → Eval td env (.exceptError ty e) (.except (.error v))
  /-- A match on an except binds what the scrutinee carried to the name the case for that half
gives, and evaluates that case.

`EOptionMatchNone` and `EOptionMatchSome` with a binding in both rules rather than in one, which is
the whole of what separates the two forms: an error carries a value where an empty option carries
nothing.  Two rules for the reason those are two — only one case is ever evaluated, so the case that
did not run is not mentioned — and, as there, nothing is resolved and no case can be missing: a
scrutinee that evaluates to something that is not an except is the only thing that can go wrong
here, and that is what typing rules out.

The name is bound in front of the environment, so it shadows what was there, the way a `let`'s is. -/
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
  | ENil (ty : Ty) : Eval td env (.lnil ty) (.list [])
  |
  ECons (e₁ : Expression) (e₂ : Expression) :
    Eval td env e₁ v → Eval td env e₂ (.list vs) → Eval td env (.lcons e₁ e₂) (.list (v :: vs))
  /-- A match on an empty list evaluates its first case, and one on a list with a head evaluates its
second with the head and the tail bound to the names that case gives them.

The two rules `EOptionMatchNone` and `EOptionMatchSome` are, read over a list, and two rather than one
for the same reason: only one of the cases is ever evaluated, so the one that did not run is not
mentioned at all.  What the non-empty case adds is the *second* name — a list's tail is a list, where
an option holds a value and nothing else — and that tail is a `.list` put back together out of what
was left, which is the one thing either rule builds rather than takes apart.

The names are bound in front of the environment, the head in front of the tail, so each shadows what
was there the way a `let`'s does and a case binding one name twice reads it as the head.  A scrutinee
that evaluates to something that is not a list is the only thing that can go wrong here, and that is
what typing rules out. -/
  |
  EListMatchNil (scrut nbody : Expression) (hd tl : String) (cbody : Expression) :
    Eval td env scrut (.list []) →
      Eval td env nbody v → Eval td env (.listMatch scrut nbody hd tl cbody) v
  |
  EListMatchCons (scrut nbody : Expression) (hd tl : String) (cbody : Expression) :
    Eval td env scrut (.list (w :: ws)) →
      Eval td ⟨(hd, w) :: (tl, .list ws) :: env.bindings, env.globals⟩ cbody v →
      Eval td env (.listMatch scrut nbody hd tl cbody) v
  /-- Building a tuple evaluates one expression per element and keeps the values in the order they
were given, which is the order the type the expression is inferred at gives them.

The premise is one evaluation per element with the lengths pinned down separately, the way
`EIndNew`'s is one per argument and for the same reason: both are positional, and `List.zip` stops
at the shorter list.  Nothing here says how many elements there ought to be, which is the one way
this is easier than `EIndNew` — a constructor's arity is its declaration's, where a tuple's length
is read off the elements themselves. -/
  |
  ETupleNew (es : List Expression) :
    es.length = vs.length →
      (∀ p ∈ es.zip vs, Eval td env p.1 p.2) → Eval td env (.tupleNew es) (.tuple vs)
  /-- Reading an element evaluates the tuple and hands back the value at that position.

Read out of the *value*, as `EStructGet`'s field is: an index the value has nothing at leaves this
stuck, which is the only thing that can go wrong here and is exactly what typing rules out.  The
index is a `Nat` in the expression rather than something to evaluate, so there is no premise for it
— the position is settled before anything runs, which is what let `Expression.infer` read the type
at it. -/
  |
  ETupleGet (e : Expression) (i : Nat) :
    Eval td env e (.tuple vs) → vs[i]? = some v → Eval td env (.tupleGet e i) v
  /-- A primitive evaluates its operands left to right, then runs its implementation over their
values.  Each call the implementation makes is a record of `trace`: a closure, taken apart, called
with arguments that fit its parameters and answered by evaluating its body in the environment it
captured — the two premises over `trace`, which are `EApp`'s.  `Prog.Replays` is what holds the
implementation to those answers, and mentions no evaluation itself.

The trace is guessed, the way `EApp`'s argument values are, and that is what keeps this one
relation: the implementation is an ordinary Lean function, and the only evaluation it needs is of
closure bodies, which happens here. -/
  |
  EPrim (r : PrimRef) (tys : List Ty) (args : List Expression) :
    r.spec? = some s →
      args.length = vs.length →
      (∀ p ∈ args.zip vs, Eval td env p.1 p.2) →
      (∀ c ∈ trace, ArgsHaveType td c.ps c.args) →
      (∀ c ∈ trace, Eval td (Env.extend ⟨c.cb, c.cg⟩ c.ps c.args) c.body c.res) →
      (s.impl vs).Replays trace v → Eval td env (.prim r tys args) v

/-! `Expression.unreachable` is the one form with no rule above, and the omission is the whole of
what the form is.  Every other way to be stuck is something typing rules out — a condition that is
not a `bool`, a field the value does not carry, a match with no alternative for the constructor it
was handed.  This one is stuck for a well-typed expression too, which is what makes reaching it
something a proof has to rule out rather than something the type checker already did. -/

/-- An `unreachable` has no value.

This is what a use of the form is proved safe by.  `Eval td env e v` is a premise everywhere in this
development — `FuncDecl.Apply` asks for one, and so does every theorem about a declaration — so a
proof that a call returns anything at all is a proof that no `unreachable` on the branches it took
was reached.  A branch that cannot be shown unreachable is one no such proof goes through, rather
than one that produces a wrong answer.

Neither the annotation nor the message appears in what this says: there is no evaluation here for
either to be carried by. -/
public theorem Eval.not_unreachable {td : TypeDecls} {env : Env} {t : Ty} {why : String}
    {v : Value} : ¬Eval td env (.unreachable t why) v := by
  rintro h
  cases h

/-! ## Inversion

The rules read backwards: a value the whole form produced, taken apart into the values its
subexpressions produced.  This is what a proof about a declaration works from — `Eval` is a
relation, so a theorem about a call starts from the one premise that it has a value at all and
unpicks it form by form — and these are the same inversion principles `Expression.infer_*_eq_some`
are for the type checker, which is the other relation stated over an `Expression`.

One per form, each with the premises of its rule as an existential over whatever that rule left
implicit.  No form below needs a hypothesis to say which rule applied: the expression determines the
rule, so a value for the form is a value from that rule and nothing else.  `optionMatch` is an
exception — it has two rules — and the version here is for the shape the model writes, an
`unreachable` on the empty case, which `Eval.not_unreachable` rules out.

`ArgsHaveType` premises are dropped: they are what makes a call with ill-typed arguments stuck, and
nothing a proof of what a call *returned* has further use for.  A caller that wants them can still
`cases` the evaluation itself. -/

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

/-! The literals and the arithmetic, where a rule reads the value off the operands with no premise
beyond evaluating them.  A literal's inversion is an equation rather than an existential — there is
nothing in it to be found — and the arithmetic forms hand back the two `Int`s their operands
produced beside what the operation made of them. -/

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

/-- A negation hands back the `Bool` its operand produced beside its own answer, the way the
arithmetic above hands back the `Int`s.  `boolAnd` and `boolOr` have none of these: each has two
rules, and which one fired is what the operands' values say rather than the form. -/
@[grind →] public theorem Eval.boolNot_inv {td : TypeDecls} {env : Env} {e : Expression} {v : Value}
    (h : Eval td env (.boolNot e) v) : ∃ b, Eval td env e (.bool b) ∧ v = .bool (!b) := by
  cases h with
  | EBoolNot _ he => exact ⟨_, he, rfl⟩

@[grind →] public theorem Eval.structGet_inv {td : TypeDecls} {env : Env} {e : Expression} {f : FieldName}
    {v : Value} (h : Eval td env (.structGet e f) v) :
    ∃ name fvs, Eval td env e (.struct name fvs) ∧ fvs.lookup f = some v := by
  cases h with
  | EStructGet _ _ he hf => exact ⟨_, _, he, hf⟩

/-- Reading a field off an operand that carries that field answers with the field and nothing is
left existential: the rule's premise is an evaluation of the operand, so an operand every value of
which binds `f` to `w` is one this form can only produce `w` from.

`Eval.structGet_inv` with both of its existentials spent, which is the form every mismatch rule of
`Stuck` one form further out asks for — those rules speak of the value a subexpression produced, so
refuting one means reading that value rather than evaluating it again.  The hypothesis is over every
value the operand can produce because nothing here makes `Eval` deterministic. -/
public theorem Eval.structGet_eq {td : TypeDecls} {env : Env} {e : Expression} {f : FieldName}
    {w u : Value} (hop : ∀ v, Eval td env e v → v.field? f = some w)
    (h : Eval td env (.structGet e f) u) : u = w := by
  grind [Value.field?]

/-- The same at an operand that is a name the environment binds, where the quantifier collapses: a
`varRef` produces the one value the environment holds. -/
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

/-- A match on an option whose empty case is an `unreachable` took the other case: there is no rule
for an `unreachable`, so a value for the match at all is a value for the scrutinee. -/
@[grind →] public theorem Eval.optionMatch_unreachable_inv {td : TypeDecls} {env : Env} {scrut : Expression}
    {t : Ty} {why x : String} {sbody : Expression} {v : Value}
    (h : Eval td env (.optionMatch scrut (.unreachable t why) x sbody) v) :
    ∃ w, Eval td env scrut (.option (some w)) ∧
      Eval td ⟨(x, w) :: env.bindings, env.globals⟩ sbody v := by
  cases h with
  | EOptionMatchNone _ _ _ _ _ hnone => exact absurd hnone Eval.not_unreachable
  | EOptionMatchSome _ _ _ _ hscrut hbody => exact ⟨_, hscrut, hbody⟩

/-! The except forms inverted.  The two that build a value hand back what they wrapped, as an
equation rather than a choice: each has one rule, and the annotation appears in neither — there is no
evaluation in it for a value to carry. -/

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

/-- A match on an except inverted is its two rules read as the two halves its scrutinee can carry.

A disjunction, unlike the option version here, which is stated for the one shape the model writes —
an `unreachable` on the case that did not run.  Either case of an except binds a name and either may
be the one meant, so there is no half to rule out and the case split is what a proof makes. -/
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

/-! ### The shapes a form gives

And where no type is to hand: a form whose every rule builds a value of one shape produces one,
whatever its operands did.  Every form with a fixed result shape is one of these, and a form with
two rules that agree on the shape (`boolAnd`) is too.

`Expression.shape` is the question read syntactically: which shape, where the form settles one.  So
one theorem answers for all of them at once, and a new form adds a line to the function below rather
than a lemma of its own. -/

/-- The shape every value of this form has, where the form has one.

`none` at the forms that do not: a name, a call, a conditional, a `let`, the matches, a
field or element read, and an `unreachable`.  Those produce whatever their subexpressions or their
environment produced, so there is nothing syntactic to read — what a proof has instead is the
inversion principle, which hands back the subexpression's own value.

A `lt` and a `le` and an `equals` are `bool` whatever they compared — the rule builds the
constructor rather than passing one through.  A primitive's shape is the head of its scheme's result
type, where that settles one (`PTy.shape?`), which `PrimSpec.shape` answers for. -/
@[expose] public def Expression.shape : Expression → Option Value.Shape
  | .lam .. => some .closure
  | .boolLit _ | .boolAnd .. | .boolOr .. | .boolNot _ | .equals .. | .lt .. | .le .. => some .bool
  | .intLit _ | .plus .. | .minus .. => some .int
  | .stringLit _ => some .string
  | .optionNone _ | .optionSome _ => some .option
  | .exceptOk .. | .exceptError .. => some .except
  | .lnil _ | .lcons .. => some .list
  | .tupleNew _ => some .tuple
  | .structNew .. | .structUpdate .. => some .struct
  | .indNew .. => some .ind
  | .app .. | .ite .. | .let_ .. | .varRef _ | .structGet .. | .indMatch .. | .optionMatch .. |
      .exceptMatch .. | .listMatch .. | .tupleGet .. | .unreachable .. => none
  | .prim r _ _ => r.sig?.bind (·.scheme.result.shape?)

/-- And what it says is true of the value: the whole family of shape lemmas, one theorem.

The induction is the one every inversion principle here is — `cases` on the derivation, the
expression settling which rule fired — and each case is then an equation between two constructors
of `Value.Shape`.  The forms `Expression.shape` answers `none` for contribute nothing: the
hypothesis is `none = some s` there.

A caller spends this through the `Value.is*_of_shape` lemmas (Value.lean), which is where a shape
equation becomes the predicate a `Stuck.not_*` lemma asks for:
`Value.isList_of_shape (hu.shape rfl)` is "what a `List.map` produced is a list". -/
public theorem Eval.shape {td : TypeDecls} {env : Env} {e : Expression} {v : Value}
    {s : Value.Shape} (h : Eval td env e v) (hs : e.shape = some s) : v.shape = s := by
  cases h with
  | EPrim r tys args hspec _ _ _ _ hrep =>
    rw [Expression.shape, PrimRef.sig?_of_spec? hspec, Option.bind_some] at hs
    exact _root_.PrimSpec.shape _ _ _ _ _ hrep hs
  | _ => simp_all [Expression.shape, Value.shape, Env.closure]

/-! The ones the model's progress proofs reach for by name, each one `Eval.shape` at its form.
`Value.IsOption` and `Value.IsBool` rather than a shape equation because that is what the mismatch
rules of `Stuck` negate. -/

@[grind →] public theorem Eval.isBool_le {td : TypeDecls} {env : Env} {l r : Expression} {v : Value}
    (h : Eval td env (.le l r) v) : v.IsBool :=
  Value.isBool_of_shape (h.shape rfl)

@[grind →] public theorem Eval.isBool_equals {td : TypeDecls} {env : Env} {l r : Expression} {v : Value}
    (h : Eval td env (.equals l r) v) : v.IsBool :=
  Value.isBool_of_shape (h.shape rfl)


/-- Evaluating a well-typed expression produces a value of its inferred type.

`Expression.unreachable` costs this nothing, for the reason it has no rule: the induction is over
`Eval`, so a form with no rule contributes no case, and its annotation is never compared against a
value because there is never a value. -/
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
    obtain ⟨t', ht₁, ht₂, rfl⟩ := Expression.infer_lcons_eq_some.mp ht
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
    -- Three lists with one set of names between them: the declaration's fields, the types
    -- inference gave the expressions, and the values those evaluated to.  The last two are in the
    -- order the fields were written and the first need not be, so the declaration is reached
    -- through `fieldsComplete` and the other two through the keys they share.
    have hkeys : fts.map Prod.fst = fes.map Prod.fst := Expression.map_fst_of_inferFields hfts
    have hdom : ∀ f, (sd.fields.lookup f).isSome = (fes.lookup f).isSome := fun f =>
      (Expression.lookup_isSome_of_fieldsComplete hcomplete f).trans
        (List.lookup_isSome_congr hkeys f)
    -- The names clause is `fieldsComplete`'s own permutation, carried along the two equalities: a
    -- field written twice is what it turns down, and that is what the clause now asks of the value.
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
    -- An update rebinds in place, so the names it hands back are the ones the operand's own clause
    -- already placed against the declaration's.
    refine
      .struct hsd (by simpa using hperm) fun f t' v' hft hfv =>
        FieldValues.hasType_update htys ?_ hft hfv
    -- What is left is the *new* values: each one is a field's expression evaluated, and the type
    -- checker has already said that expression has the type the declaration gives that field.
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
    -- The alternative the value's constructor resolves to is the one checked against that
    -- constructor's data types, and every alternative was checked at the match's own type.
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
    -- The type of the name this case binds is the one the scrutinee's option type holds, which is
    -- the only thing the value it took apart says about what it carries.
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
    -- The name the error case binds stands at the error half of the scrutinee's type, which is the
    -- half the value it took apart carries a value at.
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
    -- The two names this case binds stand at the element type the scrutinee's list type gives and at
    -- that list type itself, and the value it took apart is a list of elements of the first: the head
    -- is one of them and the tail is the rest, which is a list of them again.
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
    -- The value and the type are two lists of the same length, so the value at the index and the
    -- type at it are a pair the tuple's own `Value.HasType` already speaks for.
    exact htys _ (List.mem_zip_of_getElem? hget hi)
  | EPrim r tys args hs hlen _ hat _ hrep ihargs ihcalls =>
    obtain ⟨sig, ts, hsig, hts, happ⟩ := Expression.infer_prim_eq_some.mp ht
    rw [PrimRef.sig?_of_spec? hs, Option.some.injEq] at hsig
    subst hsig
    obtain ⟨σ, rfl, hholds, rfl⟩ := Scheme.apply_sound happ
    -- The operands are of the parameter types, so the spec's safety applies, and every call the
    -- replay made answered at its closure's result type, which is `EApp`'s case once per call.
    obtain ⟨hvlen, hvall⟩ :=
      Value.hasType_zip_of_inferList hlen hts fun p hp t' ht' => ihargs p hp henv ht'
    refine hrep.safe (_root_.PrimSpec.safe _ td σ _ hholds ⟨hvlen, hvall⟩) fun c hc ps r hf => ?_
    obtain ⟨cctx, r', hcenv, hbody, heq⟩ := Value.hasType_closure_iff.mp hf
    injection heq with _ hr
    subst hr
    exact ihcalls c hc (Env.hasType_extend (hat c hc) hcenv) (by simpa using hbody)
  | _ => grind [Value.HasType]

/-- `Apply d gs args v`: calling `d` with `args` among the globals `gs` returns `v`.

A call binds the parameters to the arguments positionally and evaluates the body under those
bindings over `gs`, so a body mentioning a name that is neither a parameter nor a global has no
value.

The `ArgsHaveType` premise is what makes a call with the wrong arguments stuck rather than junk:
arguments of the wrong type, or the wrong number of them, produce no value at all.  It is also
all `Apply.hasType` needs to read `d.parameters` as the context the body was checked in. -/
public inductive FuncDecl.Apply (d : FuncDecl) (td : TypeDecls) (gs : Globals) :
    List Value → Value → Prop where
  |
  EApply (args : List Value) :
    ArgsHaveType td d.parameters args → Eval td (d.callEnv gs args) d.body v → Apply d td gs args v

/-- Calling a well-typed declaration among well-typed globals returns a value of its declared result
type.

Unlike `Eval.hasType` this needs no hypothesis about the local environment: `Apply` already requires
the arguments to match the parameters, and `Env.hasType_callEnv` turns that into the agreement
between environment and context that `Eval.hasType` asks for.  What is left is a property of the
declaration and the globals alone — nothing about this particular call. -/
public theorem FuncDecl.Apply.hasType {d : FuncDecl} {td : TypeDecls} {gs : Globals}
    {args : List Value} {v : Value} (h : d.Apply td gs args v) (hgs : Globals.WellTyped td gs)
    (hd : d.WellTyped td gs) : v.HasType td d.resultType := by
  cases h with
  | EApply _ hargs hbody =>
    exact hbody.hasType (Env.hasType_callEnv hgs hargs) (by simpa [FuncDecl.callEnv] using hd)

/-- A body calls another declaration by mentioning its name, and this is that step inverted: an
`app` whose function is a `varRef` the local bindings do not shadow is a call to whatever the globals
table declares under that name.

The two hypotheses are what `Env.lookup` consults, in the order it consults them: `hb` says the name
is not shadowed by a local binding — a parameter or a `let` of that name would be the value called
instead — and `hd` says what the table has under it.  Neither is about this call, so both are
discharged once per name by `simp` over the environment a body runs in.

This is the one inversion principle that produces a `FuncDecl.Apply` rather than an `Eval`, which is
what makes a proof about a declaration that calls others a proof built out of theorems about those
others rather than one that unfolds them. -/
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

/-- The converse of `FuncDecl.apply_of_eval_app`: a `FuncDecl.Apply` of `d` is an `Eval` of a call
to whatever name the globals table holds `d` under, provided that name is not shadowed locally.

Where that lemma takes a derivation about a call apart, this builds one: a proof that calls another
declaration — stated as an `Apply` of it, which is what every theorem about a declaration concludes
— is turned into the `Eval` of the `app` that invokes it, which is what a *caller's* body actually
contains.  This is the step that makes a forward proof about a declaration calling another into a
forward proof about the caller, the way `FuncDecl.apply_of_eval_app` makes a backward one. -/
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

/-- Every declaration in a well-typed globals table is well typed, so a call to any of them returns
a value of the type it declares. -/
public theorem Globals.apply_hasType {td : TypeDecls} {gs : Globals} {x : String} {d : FuncDecl}
    {args : List Value} {v : Value} (hgs : Globals.WellTyped td gs) (hx : gs.lookup x = some d)
    (h : d.Apply td gs args v) : v.HasType td d.resultType :=
  h.hasType hgs (hgs x d hx)

/-- `p.Apply x args v`: calling the declaration `p` gives the name `x` with `args` returns `v`.

The body runs among `p`'s own globals and its own structure types, so it may call anything else `p`
declares — itself included — and mention any struct it declares.  A name `p` does not declare has no
call at all, which is the only way this differs from `FuncDecl.Apply` on `p.globals`. -/
public inductive Program.Apply (p : Program) (x : String) : List Value → Value → Prop where
  |
  call (d : FuncDecl) :
    p.lookup x = some d → d.Apply p.typeDecls p.globals args v → Apply p x args v

/-- Calling a name in a well-typed program returns a value of the type the declaration under that
name declares.

This is the top of the stack: `Program.WellTyped` is a property of the program alone, checked once
by `Program.check`, and it covers every call to every name in it. -/
public theorem Program.Apply.hasType {p : Program} {x : String} {d : FuncDecl} {args : List Value}
    {v : Value} (h : p.Apply x args v) (hp : p.WellTyped) (hx : p.lookup x = some d) :
    v.HasType p.typeDecls d.resultType := by
  cases h with
  | call d' hx' hbody =>
    obtain rfl : d' = d := by grind
    exact Globals.apply_hasType hp hx' hbody
