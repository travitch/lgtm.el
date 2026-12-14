module

public import Lgtm.Lang.Eval

/-! # Determinism

`Eval.unique` is what lets `Eval.not_stuck` [ref:not_stuck_of_eval] refute mismatch rules, and what
`Eval.Yields.forall_eval` uses to discharge `∀ v` hypotheses [ref:stuck_lemma_forall_hyps]. -/

/-- Shared by the rules with a `List.zip` premise [ref:zip_premise_lengths].

[tag:zip_unique_no_relation] `h` relates the two zips directly rather than taking a pointwise
relation: the element also occurs in the environment, so unification cannot infer that relation. -/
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

/-- `List.eq_of_zip_unique` for keyed lists (`EStructNew`, `EStructUpdate`), whose keys are pinned
by `hkeys`. -/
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

/-- Used by `Eval.not_stuck` to read a zip premise at the single element a `Stuck` rule names. -/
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

Analogues of core's `List.length_eq_one_iff`, for destructuring the argument list
`FuncDecl.apply_of_eval_app` returns. -/

public theorem List.length_eq_two_iff {α : Type} {l : List α} :
    l.length = 2 ↔ ∃ a b, l = [a, b] := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp_all

public theorem List.length_eq_three_iff {α : Type} {l : List α} :
    l.length = 3 ↔ ∃ a b c, l = [a, b, c] := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp_all

/-- Determinism.  `EPrim` goes through `Prog.Replays.unique`: equal calls give equal answers. -/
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
      refine (hrep.unique hrep' fun c hc c' hc' hfn hcargs => ?_).1
      obtain ⟨h₁, h₂, h₃, h₄⟩ := Value.closure.inj hfn
      apply ihcalls c hc
      rw [h₁, h₂, h₃, h₄, hcargs]
      exact hcalls' c' hc'
