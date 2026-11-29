module

public import LgtmDeepLean.Lang.Eval.Yields

/-! # Constructing evaluations of the forms `assignCommitsToRepositoryHistories` uses

`Eval.Yields` has no composition rule for the forms that thread an accumulator or call a function
per binding; these build one from a per-element obligation, carrying an invariant through. -/

@[expose] public section

namespace Eval.Yields

/-- The steps of a fold from `a` over `vs`, each meeting `hstep`, exist and end in a state `P` holds of. -/
theorem exists_foldSteps {td : TypeDecls} {cb : Bindings} {cg : Globals} {ps : Context}
    {body : Expression} (P : Value → Prop) {vs : List Value}
    (hstep : ∀ acc u, u ∈ vs → P acc → ArgsHaveType td ps [acc, u] ∧
      ∃ acc', Yields td (Env.extend ⟨cb, cg⟩ ps [acc, u]) body acc' ∧ P acc') :
    ∀ a, P a → ∃ accs, vs.length = accs.length ∧
      (∀ p ∈ List.foldSteps a vs accs, ArgsHaveType td ps [p.1.1, p.1.2] ∧
        Eval td (Env.extend ⟨cb, cg⟩ ps [p.1.1, p.1.2]) body p.2) ∧ P (accs.getLastD a) := by
  induction vs with
  | nil => exact fun a ha => ⟨[], rfl, by simp, ha⟩
  | cons u vs ih =>
    intro a ha
    obtain ⟨hat, acc', hacc', hP⟩ := hstep a u List.mem_cons_self ha
    obtain ⟨accs, hlen, hall, hlast⟩ :=
      ih (fun acc w hw hacc => hstep acc w (List.mem_cons_of_mem _ hw) hacc) acc' hP
    refine ⟨acc' :: accs, by simp [hlen], ?_, by rw [List.getLastD_cons]; exact hlast⟩
    intro p hp
    rw [List.foldSteps_cons_cons] at hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨hat, hacc'⟩
    · exact hall p hp

/-- A left fold whose every step keeps `P` has a value `P` holds of. -/
theorem exists_listFoldl_inv {td : TypeDecls} {env : Env} {e i f : Expression} {vs : List Value}
    {a : Value} {cb : Bindings} {cg : Globals} {ps : Context} {body : Expression}
    (P : Value → Prop) (he : Yields td env e (.list vs)) (hi : Yields td env i a)
    (hf : Yields td env f (.closure cb cg ps body)) (ha : P a)
    (hstep : ∀ acc u, u ∈ vs → P acc → ArgsHaveType td ps [acc, u] ∧
      ∃ acc', Yields td (Env.extend ⟨cb, cg⟩ ps [acc, u]) body acc' ∧ P acc') :
    ∃ v, Yields td env (.listFoldl e i f) v ∧ P v := by
  obtain ⟨accs, hlen, hall, hlast⟩ := exists_foldSteps P hstep a ha
  exact ⟨_, Eval.EListFoldl _ _ _ he hi hf hlen (fun p hp => (hall p hp).1)
    (fun p hp => (hall p hp).2) rfl, hlast⟩

/-- A mapping over a hashmap whose every call has a value has one, binding each key of the map to
a value `Q` relates to that key's binding. -/
theorem exists_hashmapMap_rel {td : TypeDecls} {env : Env} {m f : Expression} {kvs : KeyValues}
    {cb : Bindings} {cg : Globals} {ps : Context} {body : Expression}
    (Q : Value × Value → Value → Prop) (hm : Yields td env m (.hashmap kvs))
    (hf : Yields td env f (.closure cb cg ps body))
    (hcall : ∀ p ∈ kvs, ArgsHaveType td ps [p.1, p.2] ∧
      ∃ w, Yields td (Env.extend ⟨cb, cg⟩ ps [p.1, p.2]) body w ∧ Q p w) :
    ∃ kvs', Yields td env (.hashmapMap m f) (.hashmap kvs') ∧
      ∀ q ∈ kvs', ∃ p ∈ kvs, q.1 = p.1 ∧ Q p q.2 := by
  have : ∃ kvs' : KeyValues, kvs.map Prod.fst = kvs'.map Prod.fst ∧
      (∀ p ∈ kvs.zip kvs', ArgsHaveType td ps [p.1.1, p.1.2] ∧
        Eval td (Env.extend ⟨cb, cg⟩ ps [p.1.1, p.1.2]) body p.2.2) ∧
      ∀ q ∈ kvs', ∃ p ∈ kvs, q.1 = p.1 ∧ Q p q.2 := by
    clear hm
    induction kvs with
    | nil => exact ⟨[], rfl, by simp, by simp⟩
    | cons p kvs ih =>
      obtain ⟨hat, w, hw, hQ⟩ := hcall p List.mem_cons_self
      obtain ⟨kvs', hkeys, hall, hrel⟩ := ih (fun q hq => hcall q (List.mem_cons_of_mem _ hq))
      refine ⟨(p.1, w) :: kvs', by simp [hkeys], ?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp (by simpa using hq) with rfl | hq
        · exact ⟨hat, hw⟩
        · exact hall q hq
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨p, List.mem_cons_self, rfl, hQ⟩
        · obtain ⟨p', hp', h1, h2⟩ := hrel q hq
          exact ⟨p', List.mem_cons_of_mem _ hp', h1, h2⟩
  obtain ⟨kvs', hkeys, hall, hrel⟩ := this
  exact ⟨kvs', Eval.EHashmapMap _ _ hm hf hkeys (fun p hp => (hall p hp).1)
    (fun p hp => (hall p hp).2), hrel⟩

/-- A sort whose every key exists and is comparable with every other has a value, a permutation of
what was sorted. -/
theorem exists_listSortOn {td : TypeDecls} {env : Env} {e f : Expression} {vs : List Value}
    {cb : Bindings} {cg : Globals} {ps : Context} {body : Expression} (K : Value → Prop)
    (he : Yields td env e (.list vs)) (hf : Yields td env f (.closure cb cg ps body))
    (hcall : ∀ u ∈ vs, ArgsHaveType td ps [u] ∧
      ∃ k, Yields td (Env.extend ⟨cb, cg⟩ ps [u]) body k ∧ K k)
    (hcmp : ∀ k k', K k → K k' → (Value.cmp? k k').isSome) :
    ∃ vs', Yields td env (.listSortOn e f) (.list vs') ∧ vs'.Perm vs := by
  have : ∃ ks : List Value, vs.length = ks.length ∧
      (∀ p ∈ vs.zip ks, ArgsHaveType td ps [p.1] ∧
        Eval td (Env.extend ⟨cb, cg⟩ ps [p.1]) body p.2) ∧ ∀ k ∈ ks, K k := by
    clear he
    induction vs with
    | nil => exact ⟨[], rfl, by simp, by simp⟩
    | cons u vs ih =>
      obtain ⟨hat, k, hk, hK⟩ := hcall u List.mem_cons_self
      obtain ⟨ks, hlen, hall, hks⟩ := ih (fun w hw => hcall w (List.mem_cons_of_mem _ hw))
      refine ⟨k :: ks, by simp [hlen], ?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp (by simpa using hq) with rfl | hq
        · exact ⟨hat, hk⟩
        · exact hall q hq
      · intro k' hk'
        rcases List.mem_cons.mp hk' with rfl | hk'
        · exact hK
        · exact hks k' hk'
  obtain ⟨ks, hlen, hall, hks⟩ := this
  refine ⟨_, Eval.EListSortOn _ _ he hf hlen (fun p hp => (hall p hp).1)
    (fun p hp => (hall p hp).2) (fun k hk k' hk' => hcmp k k' (hks k hk) (hks k' hk')), ?_⟩
  have := (Value.sortByKey_perm (vks := vs.zip ks)).map Prod.fst
  rwa [List.map_fst_zip (by omega)] at this

/-- Either some element is the first `p` accepts, or `p` accepts none. -/
theorem first_or_none {α : Type} (p : α → Bool) :
    ∀ vs : List α, (∃ pre w post, vs = pre ++ w :: post ∧ (∀ u ∈ pre, p u = false) ∧ p w = true) ∨
      ∀ u ∈ vs, p u = false
  | [] => .inr (by simp)
  | w :: vs =>
    if hw : p w then .inl ⟨[], w, vs, rfl, by simp, hw⟩
    else match first_or_none p vs with
      | .inl ⟨pre, w', post, h, hpre, hw'⟩ =>
        .inl ⟨w :: pre, w', post, by simp [h], by simp_all, hw'⟩
      | .inr hall => .inr (by simp_all)

/-- A search whose predicate answers `p` on every element has a value: the position of the first
element `p` accepts, if any. -/
theorem exists_listFindIndex_first {td : TypeDecls} {env : Env} {e f : Expression} {vs : List Value}
    {cb : Bindings} {cg : Globals} {ps : Context} {body : Expression} (p : Value → Bool)
    (he : Yields td env e (.list vs)) (hf : Yields td env f (.closure cb cg ps body))
    (hcall : ∀ u ∈ vs, ArgsHaveType td ps [u] ∧
      Yields td (Env.extend ⟨cb, cg⟩ ps [u]) body (.bool (p u))) :
    (∃ pre w post, vs = pre ++ w :: post ∧ (∀ u ∈ pre, p u = false) ∧ p w = true ∧
      Yields td env (.listFindIndex e f) (.option (some (.int (pre.length : Int))))) ∨
    ((∀ u ∈ vs, p u = false) ∧ Yields td env (.listFindIndex e f) (.option none)) := by
  rcases first_or_none p vs with ⟨pre, w, post, rfl, hpre, hw⟩ | hall
  · refine .inl ⟨pre, w, post, rfl, hpre, hw, listFindIndex_found he hf ?_ ?_ ?_⟩
    · intro u hu
      have := hcall u (by simp [hu])
      exact ⟨this.1, hpre u hu ▸ this.2⟩
    · exact (hcall w (by simp)).1
    · exact hw ▸ (hcall w (by simp)).2
  · refine .inr ⟨hall, listFindIndex_notFound he hf fun u hu => ?_⟩
    have := hcall u hu
    exact ⟨this.1, hall u hu ▸ this.2⟩

/-- A mapping over a list whose every call has a value `Q` holds of has one, all of whose elements
`Q` holds of. -/
theorem exists_listMap {td : TypeDecls} {env : Env} {e f : Expression} {vs : List Value}
    {cb : Bindings} {cg : Globals} {ps : Context} {body : Expression} (Q : Value → Prop)
    (he : Yields td env e (.list vs)) (hf : Yields td env f (.closure cb cg ps body))
    (hcall : ∀ u ∈ vs, ArgsHaveType td ps [u] ∧
      ∃ w, Yields td (Env.extend ⟨cb, cg⟩ ps [u]) body w ∧ Q w) :
    ∃ vs', Yields td env (.listMap e f) (.list vs') ∧ ∀ w ∈ vs', Q w := by
  have : ∃ vs' : List Value, vs.length = vs'.length ∧
      (∀ p ∈ vs.zip vs', ArgsHaveType td ps [p.1] ∧
        Yields td (Env.extend ⟨cb, cg⟩ ps [p.1]) body p.2) ∧ ∀ w ∈ vs', Q w := by
    clear he
    induction vs with
    | nil => exact ⟨[], rfl, by simp, by simp⟩
    | cons u vs ih =>
      obtain ⟨hat, w, hw, hQ⟩ := hcall u List.mem_cons_self
      obtain ⟨vs', hlen, hall, hQs⟩ := ih (fun x hx => hcall x (List.mem_cons_of_mem _ hx))
      refine ⟨w :: vs', by simp [hlen], ?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp (by simpa using hq) with rfl | hq
        · exact ⟨hat, hw⟩
        · exact hall q hq
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hQ
        · exact hQs x hx
  obtain ⟨vs', hlen, hall, hQs⟩ := this
  exact ⟨vs', listMap he hf hlen hall, hQs⟩

/-- A `let` whose bound expression has a value `P` holds of, and whose body has a value `Q` holds of
under every such binding. -/
theorem exists_let_P {td : TypeDecls} {env : Env} {x : String} {e body : Expression}
    (P Q : Value → Prop) (he : ∃ w, Yields td env e w ∧ P w)
    (hb : ∀ w, Yields td env e w → P w →
      ∃ v, Yields td ⟨(x, w) :: env.bindings, env.globals⟩ body v ∧ Q v) :
    ∃ v, Yields td env (.let_ x e body) v ∧ Q v := by
  obtain ⟨w, hw, hP⟩ := he
  obtain ⟨v, hv, hQ⟩ := hb w hw hP
  exact ⟨v, let_ hw hv, hQ⟩

/-! The same, read against a goal `∃ v, Yields td env e v ∧ R v`, so the environment is the goal's. -/

theorem exists_hashmapMap_R {td : TypeDecls} {env : Env} {m f : Expression} {kvs : KeyValues}
    {cb : Bindings} {cg : Globals} {ps : Context} {body : Expression}
    (Q : Value × Value → Value → Prop) {R : Value → Prop} (hm : Yields td env m (.hashmap kvs))
    (hf : Yields td env f (.closure cb cg ps body))
    (hcall : ∀ p ∈ kvs, ArgsHaveType td ps [p.1, p.2] ∧
      ∃ w, Yields td (Env.extend ⟨cb, cg⟩ ps [p.1, p.2]) body w ∧ Q p w)
    (hR : ∀ kvs', (∀ q ∈ kvs', ∃ p ∈ kvs, q.1 = p.1 ∧ Q p q.2) → R (.hashmap kvs')) :
    ∃ v, Yields td env (.hashmapMap m f) v ∧ R v :=
  let ⟨kvs', h, hq⟩ := exists_hashmapMap_rel Q hm hf hcall
  ⟨_, h, hR kvs' hq⟩

theorem exists_listSortOn_R {td : TypeDecls} {env : Env} {e f : Expression} {vs : List Value}
    {cb : Bindings} {cg : Globals} {ps : Context} {body : Expression} (K : Value → Prop)
    {R : Value → Prop} (he : Yields td env e (.list vs))
    (hf : Yields td env f (.closure cb cg ps body))
    (hcall : ∀ u ∈ vs, ArgsHaveType td ps [u] ∧
      ∃ k, Yields td (Env.extend ⟨cb, cg⟩ ps [u]) body k ∧ K k)
    (hcmp : ∀ k k', K k → K k' → (Value.cmp? k k').isSome)
    (hR : ∀ vs', vs'.Perm vs → R (.list vs')) :
    ∃ v, Yields td env (.listSortOn e f) v ∧ R v :=
  let ⟨vs', h, hp⟩ := exists_listSortOn K he hf hcall hcmp
  ⟨_, h, hR vs' hp⟩

theorem exists_listMap_R {td : TypeDecls} {env : Env} {e f : Expression} {vs : List Value}
    {cb : Bindings} {cg : Globals} {ps : Context} {body : Expression} (Q : Value → Prop)
    {R : Value → Prop} (he : Yields td env e (.list vs))
    (hf : Yields td env f (.closure cb cg ps body))
    (hcall : ∀ u ∈ vs, ArgsHaveType td ps [u] ∧
      ∃ w, Yields td (Env.extend ⟨cb, cg⟩ ps [u]) body w ∧ Q w)
    (hR : ∀ vs', (∀ w ∈ vs', Q w) → R (.list vs')) :
    ∃ v, Yields td env (.listMap e f) v ∧ R v :=
  let ⟨vs', h, hq⟩ := exists_listMap Q he hf hcall
  ⟨_, h, hR vs' hq⟩

/-- An update of one field whose new value has a value `S` holds of. -/
theorem exists_structUpdate_one {td : TypeDecls} {env : Env} {e fe : Expression} {f : FieldName}
    {name : String} {fvs : FieldValues} (S : Value → Prop) {R : Value → Prop}
    (he : Yields td env e (.struct name fvs)) (hfe : ∃ u, Yields td env fe u ∧ S u)
    (hR : ∀ u, S u → R (.struct name (FieldValues.update fvs [(f, u)]))) :
    ∃ v, Yields td env (.structUpdate e [(f, fe)]) v ∧ R v :=
  let ⟨u, hu, hS⟩ := hfe
  ⟨_, structUpdate he (.cons f hu .nil), hR u hS⟩

theorem exists_listMatch_cons_P {td : TypeDecls} {env : Env} {scrut nbody : Expression}
    {hd tl : String} {cbody : Expression} {w : Value} {ws : List Value} {Q : Value → Prop}
    (hscrut : Yields td env scrut (.list (w :: ws)))
    (h : ∃ v, Yields td ⟨(hd, w) :: (tl, .list ws) :: env.bindings, env.globals⟩ cbody v ∧ Q v) :
    ∃ v, Yields td env (.listMatch scrut nbody hd tl cbody) v ∧ Q v :=
  let ⟨v, hv, hQ⟩ := h; ⟨v, listMatch_cons hscrut hv, hQ⟩

theorem exists_optionMatch_some_P {td : TypeDecls} {env : Env} {scrut nbody : Expression}
    {x : String} {sbody : Expression} {w : Value} {Q : Value → Prop}
    (hscrut : Yields td env scrut (.option (some w)))
    (h : ∃ v, Yields td ⟨(x, w) :: env.bindings, env.globals⟩ sbody v ∧ Q v) :
    ∃ v, Yields td env (.optionMatch scrut nbody x sbody) v ∧ Q v :=
  let ⟨v, hv, hQ⟩ := h; ⟨v, optionMatch_some hscrut hv, hQ⟩

theorem exists_ite_true_P {td : TypeDecls} {env : Env} {c thn els : Expression}
    {Q : Value → Prop} (hc : Yields td env c (.bool true)) (h : ∃ v, Yields td env thn v ∧ Q v) :
    ∃ v, Yields td env (.ite c thn els) v ∧ Q v :=
  let ⟨v, hv, hQ⟩ := h; ⟨v, Eval.EIteTrue _ _ _ hc hv, hQ⟩

theorem exists_ite_false_P {td : TypeDecls} {env : Env} {c thn els : Expression}
    {Q : Value → Prop} (hc : Yields td env c (.bool false)) (h : ∃ v, Yields td env els v ∧ Q v) :
    ∃ v, Yields td env (.ite c thn els) v ∧ Q v :=
  let ⟨v, hv, hQ⟩ := h; ⟨v, Eval.EIteFalse _ _ _ hc hv, hQ⟩

theorem exists_exceptOk_P {td : TypeDecls} {env : Env} {ty : Ty} {e : Expression}
    {Q : Value → Prop} (h : ∃ v, Yields td env e v ∧ Q (.except (.ok v))) :
    ∃ v, Yields td env (.exceptOk ty e) v ∧ Q v :=
  let ⟨_, hv, hQ⟩ := h; ⟨_, exceptOk hv, hQ⟩

theorem ite_true {td : TypeDecls} {env : Env} {c thn els : Expression} {v : Value}
    (hc : Yields td env c (.bool true)) (h : Yields td env thn v) :
    Yields td env (.ite c thn els) v := Eval.EIteTrue _ _ _ hc h

theorem ite_false {td : TypeDecls} {env : Env} {c thn els : Expression} {v : Value}
    (hc : Yields td env c (.bool false)) (h : Yields td env els v) :
    Yields td env (.ite c thn els) v := Eval.EIteFalse _ _ _ hc h

end Eval.Yields

end
