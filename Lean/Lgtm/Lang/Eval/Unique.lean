module

public import LgtmDeepLean.Lang.Eval

/-! # Determinism

`Eval` is a relation, and nothing said so far rules out one expression having two values.  Several
things in this development are shaped by that: `Progress.lean`'s `Stuck.not_*` family asks its
callers for hypotheses over *every* value a subexpression can produce, because the value a `Stuck`
premise produced need not be the one the caller has in hand.

`Eval.unique` is what closes that gap, and `Eval.not_stuck` is what it buys: a declaration's
progress proof becomes a corollary of the proof that it has a value, rather than the same induction
written a second time for failure. -/

/-- Two value lists that are pointwise determined by the same expression list are equal.

This is the helper the rules with a `List.zip` premise share — `EApp`, `EIndNew`, `ETupleNew`,
and `EPrim` all evaluate one subexpression per element and pin the lengths separately, because
`List.zip` stops at the shorter list.

`h` is stated over the two zips at once rather than over a relation the two lists are pointwise in,
so that nothing here has to be told what that relation is: a caller spends the induction hypothesis
of its own premise at `p` and the other derivation's premise at `q`, and `p.1 = q.1` is what says
the two speak of one position. -/
public theorem List.eq_of_zip_unique {α β : Type} {xs : List α} {vs ws : List β}
    (hv : xs.length = vs.length) (hw : xs.length = ws.length)
    (h : ∀ p ∈ xs.zip vs, ∀ q ∈ xs.zip ws, p.1 = q.1 → p.2 = q.2) : vs = ws := by
  induction xs generalizing vs ws with
  | nil =>
    obtain rfl : vs = [] := List.eq_nil_of_length_eq_zero (by simpa using hv.symm)
    exact (List.eq_nil_of_length_eq_zero (by simpa using hw.symm)).symm
  | cons x xs ih =>
    cases vs with
    | nil => simp at hv
    | cons v vs =>
      cases ws with
      | nil => simp at hw
      | cons u ws =>
        obtain rfl : v = u := h (x, v) (by simp) (x, u) (by simp) rfl
        exact congrArg (v :: ·) (ih (by simpa using hv) (by simpa using hw)
          fun p hp q hq hpq =>
            h p (by simp [List.zip_cons_cons, hp]) q (by simp [List.zip_cons_cons, hq]) hpq)

/-- The same where the lists carry a key beside each value, which is the shape the keyed rules
take: `EStructNew` and `EStructUpdate` pin the keys with a `List.map Prod.fst`
equation rather than the lengths, and evaluate one subexpression per value.  So the keys come from
`hkeys` and the values from `h`, and between them they settle the whole list. -/
public theorem List.eq_of_zip_snd_unique {α κ β : Type} {xs : List α} {vs ws : List (κ × β)}
    (hv : xs.length = vs.length) (hkeys : vs.map Prod.fst = ws.map Prod.fst)
    (h : ∀ p ∈ xs.zip vs, ∀ q ∈ xs.zip ws, p.1 = q.1 → p.2.2 = q.2.2) : vs = ws := by
  induction xs generalizing vs ws with
  | nil =>
    obtain rfl : vs = [] := List.eq_nil_of_length_eq_zero (by simpa using hv.symm)
    simp only [List.map_nil] at hkeys
    exact (List.map_eq_nil_iff.mp hkeys.symm).symm
  | cons x xs ih =>
    cases vs with
    | nil => simp at hv
    | cons v vs =>
      cases ws with
      | nil => simp at hkeys
      | cons u ws =>
        obtain ⟨kv, bv⟩ := v
        obtain ⟨ku, bu⟩ := u
        rw [List.map_cons, List.map_cons, List.cons.injEq] at hkeys
        obtain ⟨rfl, hkeys⟩ := hkeys
        obtain rfl : bv = bu := h (x, kv, bv) (by simp) (x, kv, bu) (by simp) rfl
        exact congrArg ((kv, bv) :: ·) (ih (by simpa using hv) hkeys
          fun p hp q hq hpq =>
            h p (by simp [List.zip_cons_cons, hp]) q (by simp [List.zip_cons_cons, hq]) hpq)

/-- An element of a list as long as another is paired with one of that other's elements.

Which is what reads a premise stated over a zip — one evaluation per element — back as a fact about
*one* element, the way `Stuck`'s rules for the list forms name the single element whose call went
wrong.  `Eval.not_stuck` spends this at every such rule. -/
public theorem List.exists_mem_zip_left {α β : Type} {xs : List α} {ys : List β} {x : α}
    (hlen : xs.length = ys.length) (hx : x ∈ xs) : ∃ y, (x, y) ∈ xs.zip ys := by
  induction xs generalizing ys with
  | nil => simp at hx
  | cons a xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons b ys =>
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨b, by simp⟩
      · obtain ⟨y, hy⟩ := ih (by simpa using hlen) hx'
        exact ⟨y, by simp [List.zip_cons_cons, hy]⟩

/-! ### Lists of a known length

`List.length_eq_one_iff` is Lean core's; the ones beside it are not, and they are what a proof reading
the arguments of a concrete call wants — `FuncDecl.apply_of_eval_app` hands back a list whose length
is all that is known of it, and a body passing two or three arguments is the common case.  Core has
`List.eq_getElem_of_length_eq_two`, which answers the same question as an equation between indexed
reads rather than as the existential a `rcases` would leave; these are the existential form.

Stated as `iff`s, the way core's one-element version is, so that either direction is to hand: the
forward one destructures and the backward one is how a caller discharges a length premise. -/

public theorem List.length_eq_two_iff {α : Type} {l : List α} :
    l.length = 2 ↔ ∃ a b, l = [a, b] := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp_all

public theorem List.length_eq_three_iff {α : Type} {l : List α} :
    l.length = 3 ↔ ∃ a b c, l = [a, b, c] := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp_all

/-- `Eval` is deterministic: an expression has at most one value under one environment.

This is what makes the refutation half of a progress proof a corollary of the construction half
rather than a mirror of it — see `Eval.not_stuck`, whose mismatch cases are exactly the places that
need the value a `Stuck` premise produced identified with the one the derivation at hand produced.

The proof is an induction on one derivation and an inversion on the other, and the expression
settles which rule the other derivation used — so most cases are the subderivations' induction
hypotheses and nothing else.  Some cost more:

* the rules with a `List.zip` premise go through `List.eq_of_zip_unique` and
  `List.eq_of_zip_snd_unique`, which is that premise's induction hypothesis spent once rather than
  once per rule;
* `EPrim` goes through `Prog.Replays.unique`: a replay is settled by what its calls answered, and
  two calls of one closure with the same arguments answered the same. -/
public theorem Eval.unique {td : TypeDecls} {env : Env} {e : Expression} {v w : Value}
    (h₁ : Eval td env e v) (h₂ : Eval td env e w) : v = w := by
  induction h₁ generalizing w with
  | ELam ps body => cases h₂; rfl
  | EApp f args hf hlen hargs hat hbody ihf ihargs ihbody =>
    cases h₂ with
    | EApp _ _ hf' hlen' hargs' _ hbody' =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := Value.closure.inj (ihf hf')
      obtain rfl :=
        List.eq_of_zip_unique hlen hlen'
          fun p hp q hq hpq => ihargs p hp (by rw [hpq]; exact hargs' q hq)
      exact ihbody hbody'
  | EBoolLit b => cases h₂; rfl
  | EIteTrue c thn els hc hthn ihc ihthn =>
    cases h₂ with
    | EIteTrue _ _ _ _ hthn' => exact ihthn hthn'
    | EIteFalse _ _ _ hc' _ => exact absurd (ihc hc') (by simp)
  | EIteFalse c thn els hc hels ihc ihels =>
    cases h₂ with
    | EIteTrue _ _ _ hc' _ => exact absurd (ihc hc') (by simp)
    | EIteFalse _ _ _ _ hels' => exact ihels hels'
  | EBoolAndFalse l r hl ihl =>
    cases h₂ with
    | EBoolAndFalse _ _ _ => rfl
    | EBoolAndTrue _ _ hl' _ => exact absurd (ihl hl') (by simp)
  | EBoolAndTrue l r hl hr ihl ihr =>
    cases h₂ with
    | EBoolAndFalse _ _ hl' => exact absurd (ihl hl') (by simp)
    | EBoolAndTrue _ _ _ hr' => exact ihr hr'
  | EBoolOrTrue l r hl ihl =>
    cases h₂ with
    | EBoolOrTrue _ _ _ => rfl
    | EBoolOrFalse _ _ hl' _ => exact absurd (ihl hl') (by simp)
  | EBoolOrFalse l r hl hr ihl ihr =>
    cases h₂ with
    | EBoolOrTrue _ _ hl' => exact absurd (ihl hl') (by simp)
    | EBoolOrFalse _ _ _ hr' => exact ihr hr'
  | EBoolNot e he ihe =>
    cases h₂ with
    | EBoolNot _ he' => exact congrArg (fun b => Value.bool !b) (Value.bool.inj (ihe he'))
  | EEquals l r hl hr hbeq ihl ihr =>
    cases h₂ with
    | EEquals _ _ hl' hr' hbeq' =>
      obtain rfl := ihl hl'
      obtain rfl := ihr hr'
      exact congrArg Value.bool (Option.some.inj (hbeq.symm.trans hbeq'))
  | ELt l r hl hr hlt ihl ihr =>
    cases h₂ with
    | ELt _ _ hl' hr' hlt' =>
      obtain rfl := ihl hl'
      obtain rfl := ihr hr'
      exact congrArg Value.bool (Option.some.inj (hlt.symm.trans hlt'))
  | ELe l r hl hr hle ihl ihr =>
    cases h₂ with
    | ELe _ _ hl' hr' hle' =>
      obtain rfl := ihl hl'
      obtain rfl := ihr hr'
      exact congrArg Value.bool (Option.some.inj (hle.symm.trans hle'))
  | ELet x e body he hbody ihe ihbody =>
    cases h₂ with
    | ELet _ _ _ he' hbody' =>
      obtain rfl := ihe he'
      exact ihbody hbody'
  | EVarRef x hx => exact Option.some.inj (hx.symm.trans (Eval.varRef_inv h₂))
  | EStructNew name fes hnames hev ihev =>
    cases h₂ with
    | EStructNew _ _ hnames' hev' =>
      obtain rfl :=
        List.eq_of_zip_snd_unique (by simpa using congrArg List.length hnames)
          (hnames.symm.trans hnames')
          fun p hp q hq hpq => ihev p hp (by rw [hpq]; exact hev' q hq)
      rfl
  | EStructGet e f he hf ihe =>
    cases h₂ with
    | EStructGet _ _ he' hf' =>
      obtain ⟨rfl, rfl⟩ := Value.struct.inj (ihe he')
      exact Option.some.inj (hf.symm.trans hf')
  | EStructUpdate e fes he hnames hev ihe ihev =>
    cases h₂ with
    | EStructUpdate _ _ he' hnames' hev' =>
      obtain ⟨rfl, rfl⟩ := Value.struct.inj (ihe he')
      obtain rfl :=
        List.eq_of_zip_snd_unique (by simpa using congrArg List.length hnames)
          (hnames.symm.trans hnames')
          fun p hp q hq hpq => ihev p hp (by rw [hpq]; exact hev' q hq)
      rfl
  | EIndNew name c args hlen hev ihev =>
    cases h₂ with
    | EIndNew _ _ _ hlen' hev' =>
      obtain rfl :=
        List.eq_of_zip_unique hlen hlen'
          fun p hp q hq hpq => ihev p hp (by rw [hpq]; exact hev' q hq)
      rfl
  | EIndMatch scrut alts hscrut hlookup hbody ihscrut ihbody =>
    cases h₂ with
    | EIndMatch _ _ hscrut' hlookup' hbody' =>
      obtain ⟨rfl, rfl, rfl⟩ := Value.ind.inj (ihscrut hscrut')
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hlookup.symm.trans hlookup'))
      exact ihbody hbody'
  | EIntLit i => cases h₂; rfl
  | EPlus e₁ e₂ h1 h2 ih1 ih2 =>
    cases h₂ with
    | EPlus _ _ h1' h2' =>
      obtain rfl := Value.int.inj (ih1 h1')
      obtain rfl := Value.int.inj (ih2 h2')
      rfl
  | EMinus e₁ e₂ h1 h2 ih1 ih2 =>
    cases h₂ with
    | EMinus _ _ h1' h2' =>
      obtain rfl := Value.int.inj (ih1 h1')
      obtain rfl := Value.int.inj (ih2 h2')
      rfl
  | EStringLit s => cases h₂; rfl
  | ENone ty => cases h₂; rfl
  | ESome e he ihe =>
    cases h₂ with
    | ESome _ he' =>
      obtain rfl := ihe he'
      rfl
  | EOptionMatchNone scrut nbody x sbody hscrut hnbody ihscrut ihnbody =>
    cases h₂ with
    | EOptionMatchNone _ _ _ _ _ hnbody' => exact ihnbody hnbody'
    | EOptionMatchSome _ _ _ _ hscrut' _ => exact absurd (ihscrut hscrut') (by simp)
  | EOptionMatchSome scrut nbody x sbody hscrut hsbody ihscrut ihsbody =>
    cases h₂ with
    | EOptionMatchNone _ _ _ _ hscrut' _ => exact absurd (ihscrut hscrut') (by simp)
    | EOptionMatchSome _ _ _ _ hscrut' hsbody' =>
      obtain rfl := Option.some.inj (Value.option.inj (ihscrut hscrut'))
      exact ihsbody hsbody'
  | EOk ty e he ihe =>
    cases h₂ with
    | EOk _ _ he' =>
      obtain rfl := ihe he'
      rfl
  | EError ty e he ihe =>
    cases h₂ with
    | EError _ _ he' =>
      obtain rfl := ihe he'
      rfl
  | EExceptMatchError scrut x ebody y obody hscrut hebody ihscrut ihebody =>
    cases h₂ with
    | EExceptMatchError _ _ _ _ _ hscrut' hebody' =>
      obtain rfl := Except.error.inj (Value.except.inj (ihscrut hscrut'))
      exact ihebody hebody'
    | EExceptMatchOk _ _ _ _ _ hscrut' _ => exact absurd (ihscrut hscrut') (by simp)
  | EExceptMatchOk scrut x ebody y obody hscrut hobody ihscrut ihobody =>
    cases h₂ with
    | EExceptMatchError _ _ _ _ _ hscrut' _ => exact absurd (ihscrut hscrut') (by simp)
    | EExceptMatchOk _ _ _ _ _ hscrut' hobody' =>
      obtain rfl := Except.ok.inj (Value.except.inj (ihscrut hscrut'))
      exact ihobody hobody'
  | ENil ty => cases h₂; rfl
  | ECons e₁ e₂ h1 h2 ih1 ih2 =>
    cases h₂ with
    | ECons _ _ h1' h2' =>
      obtain rfl := ih1 h1'
      obtain rfl := Value.list.inj (ih2 h2')
      rfl
  | EListMatchNil scrut nbody hd tl cbody hscrut hnbody ihscrut ihnbody =>
    cases h₂ with
    | EListMatchNil _ _ _ _ _ _ hnbody' => exact ihnbody hnbody'
    | EListMatchCons _ _ _ _ _ hscrut' _ => exact absurd (ihscrut hscrut') (by simp)
  | EListMatchCons scrut nbody hd tl cbody hscrut hcbody ihscrut ihcbody =>
    cases h₂ with
    | EListMatchNil _ _ _ _ _ hscrut' _ => exact absurd (ihscrut hscrut') (by simp)
    | EListMatchCons _ _ _ _ _ hscrut' hcbody' =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj (Value.list.inj (ihscrut hscrut'))
      exact ihcbody hcbody'
  | ETupleNew es hlen hev ihev =>
    cases h₂ with
    | ETupleNew _ hlen' hev' =>
      obtain rfl :=
        List.eq_of_zip_unique hlen hlen'
          fun p hp q hq hpq => ihev p hp (by rw [hpq]; exact hev' q hq)
      rfl
  | ETupleGet e i he hi ihe =>
    cases h₂ with
    | ETupleGet _ _ he' hi' =>
      obtain rfl := Value.tuple.inj (ihe he')
      exact Option.some.inj (hi.symm.trans hi')
  | EPrim r tys args hs hlen hargs hat hcalls hrep ihargs ihcalls =>
    cases h₂ with
    | EPrim _ _ _ hs' hlen' hargs' _ hcalls' hrep' =>
      rw [hs, Option.some.injEq] at hs'
      subst hs'
      obtain rfl :=
        List.eq_of_zip_unique hlen hlen'
          fun p hp q hq hpq => ihargs p hp (by rw [hpq]; exact hargs' q hq)
      -- The replay is determined by the calls' answers, and a call of one closure with the same
      -- arguments evaluates one body in one environment.
      refine (hrep.unique hrep' fun c hc c' hc' hfn hcargs => ?_).1
      obtain ⟨h₁, h₂, h₃, h₄⟩ := Value.closure.inj hfn
      apply ihcalls c hc
      rw [h₁, h₂, h₃, h₄, hcargs]
      exact hcalls' c' hc'
