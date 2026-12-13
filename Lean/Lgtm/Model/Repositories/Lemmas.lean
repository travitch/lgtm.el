module

public import Lgtm.Lang.Eval.Yields
public import Lgtm.Model.Program
meta import Lgtm.Lang.Guarantee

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
    ∃ v, Yields td env (.prim (.builtin .listFoldl) [] [e, i, f]) v ∧ P v := by
  obtain ⟨accs, hlen, hall, hlast⟩ := exists_foldSteps P hstep a ha
  exact ⟨_, Eval.listFoldl_intro he hi hf hlen (fun p hp => (hall p hp).1)
    (fun p hp => (hall p hp).2) rfl, hlast⟩

/-- `exists_foldSteps`, also accumulating `G`: each step keeps every `G` already established and
establishes it of the element it visits. -/
theorem exists_foldSteps_accum {td : TypeDecls} {cb : Bindings} {cg : Globals} {ps : Context}
    {body : Expression} (P : Value → Prop) (G : Value → Value → Prop) {vs : List Value}
    (hstep : ∀ acc u, u ∈ vs → P acc → ArgsHaveType td ps [acc, u] ∧
      ∃ acc', Yields td (Env.extend ⟨cb, cg⟩ ps [acc, u]) body acc' ∧ P acc' ∧
        (∀ u', G u' acc → G u' acc') ∧ G u acc') :
    ∀ a, P a → ∃ accs, vs.length = accs.length ∧
      (∀ p ∈ List.foldSteps a vs accs, ArgsHaveType td ps [p.1.1, p.1.2] ∧
        Eval td (Env.extend ⟨cb, cg⟩ ps [p.1.1, p.1.2]) body p.2) ∧ P (accs.getLastD a) ∧
      (∀ u', G u' a → G u' (accs.getLastD a)) ∧ ∀ u ∈ vs, G u (accs.getLastD a) := by
  induction vs with
  | nil => exact fun a ha => ⟨[], rfl, by simp, ha, fun _ h => h, by simp⟩
  | cons u vs ih =>
    intro a ha
    obtain ⟨hat, acc', hacc', hP, hmono, hG⟩ := hstep a u List.mem_cons_self ha
    obtain ⟨accs, hlen, hall, hlast, hmono', hG'⟩ :=
      ih (fun acc w hw hacc => hstep acc w (List.mem_cons_of_mem _ hw) hacc) acc' hP
    refine ⟨acc' :: accs, by simp [hlen], ?_, by rw [List.getLastD_cons]; exact hlast, ?_, ?_⟩
    · intro p hp
      rw [List.foldSteps_cons_cons] at hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨hat, hacc'⟩
      · exact hall p hp
    · intro u' h
      rw [List.getLastD_cons]
      exact hmono' u' (hmono u' h)
    · intro u' hu'
      rw [List.getLastD_cons]
      rcases List.mem_cons.mp hu' with rfl | hu'
      · exact hmono' _ hG
      · exact hG' u' hu'

/-- A left fold whose every step keeps `P` and accumulates `G` has a value `P` holds of and `G`
holds of with every element. -/
theorem exists_listFoldl_accum {td : TypeDecls} {env : Env} {e i f : Expression} {vs : List Value}
    {a : Value} {cb : Bindings} {cg : Globals} {ps : Context} {body : Expression}
    (P : Value → Prop) (G : Value → Value → Prop) (he : Yields td env e (.list vs))
    (hi : Yields td env i a) (hf : Yields td env f (.closure cb cg ps body)) (ha : P a)
    (hstep : ∀ acc u, u ∈ vs → P acc → ArgsHaveType td ps [acc, u] ∧
      ∃ acc', Yields td (Env.extend ⟨cb, cg⟩ ps [acc, u]) body acc' ∧ P acc' ∧
        (∀ u', G u' acc → G u' acc') ∧ G u acc') :
    ∃ v, Yields td env (.prim (.builtin .listFoldl) [] [e, i, f]) v ∧ P v ∧ ∀ u ∈ vs, G u v := by
  obtain ⟨accs, hlen, hall, hlast, -, hG⟩ := exists_foldSteps_accum P G hstep a ha
  exact ⟨_, Eval.listFoldl_intro he hi hf hlen (fun p hp => (hall p hp).1)
    (fun p hp => (hall p hp).2) rfl, hlast, hG⟩

/-- A mapping over a hashmap whose every call has a value has one, binding each key of the map to
a value `Q` relates to that key's binding, and binding every key the map binds. -/
theorem exists_hashmapMap_rel {td : TypeDecls} {env : Env} {m f : Expression} {kvs : KeyValues}
    {cb : Bindings} {cg : Globals} {ps : Context} {body : Expression}
    (Q : Value × Value → Value → Prop) (hm : Yields td env m (.hashmap kvs))
    (hf : Yields td env f (.closure cb cg ps body))
    (hcall : ∀ p ∈ kvs, ArgsHaveType td ps [p.1, p.2] ∧
      ∃ w, Yields td (Env.extend ⟨cb, cg⟩ ps [p.1, p.2]) body w ∧ Q p w) :
    ∃ kvs', Yields td env (.prim (.builtin .hashmapMap) [] [m, f]) (.hashmap kvs') ∧
      (∀ q ∈ kvs', ∃ p ∈ kvs, q.1 = p.1 ∧ Q p q.2) ∧
      ∀ p ∈ kvs, ∃ q ∈ kvs', q.1 = p.1 ∧ Q p q.2 := by
  have : ∃ kvs' : KeyValues, kvs.map Prod.fst = kvs'.map Prod.fst ∧
      (∀ p ∈ kvs.zip kvs', ArgsHaveType td ps [p.1.1, p.1.2] ∧
        Eval td (Env.extend ⟨cb, cg⟩ ps [p.1.1, p.1.2]) body p.2.2) ∧
      (∀ q ∈ kvs', ∃ p ∈ kvs, q.1 = p.1 ∧ Q p q.2) ∧
      ∀ p ∈ kvs, ∃ q ∈ kvs', q.1 = p.1 ∧ Q p q.2 := by
    clear hm
    induction kvs with
    | nil => exact ⟨[], rfl, by simp, by simp, by simp⟩
    | cons p kvs ih =>
      obtain ⟨hat, w, hw, hQ⟩ := hcall p List.mem_cons_self
      obtain ⟨kvs', hkeys, hall, hrel, hfwd⟩ :=
        ih (fun q hq => hcall q (List.mem_cons_of_mem _ hq))
      refine ⟨(p.1, w) :: kvs', by simp [hkeys], ?_, ?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp (by simpa using hq) with rfl | hq
        · exact ⟨hat, hw⟩
        · exact hall q hq
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨p, List.mem_cons_self, rfl, hQ⟩
        · obtain ⟨p', hp', h1, h2⟩ := hrel q hq
          exact ⟨p', List.mem_cons_of_mem _ hp', h1, h2⟩
      · intro p' hp'
        rcases List.mem_cons.mp hp' with rfl | hp'
        · exact ⟨_, List.mem_cons_self, rfl, hQ⟩
        · obtain ⟨q, hq, h1, h2⟩ := hfwd p' hp'
          exact ⟨q, List.mem_cons_of_mem _ hq, h1, h2⟩
  obtain ⟨kvs', hkeys, hall, hrel, hfwd⟩ := this
  exact ⟨kvs', Eval.hashmapMap_intro hm hf hkeys (fun p hp => (hall p hp).1)
    (fun p hp => (hall p hp).2), hrel, hfwd⟩

/-- A sort whose every key exists and is comparable with every other has a value, a permutation of
what was sorted. -/
theorem exists_listSortOn {td : TypeDecls} {env : Env} {e f : Expression} {vs : List Value}
    {cb : Bindings} {cg : Globals} {ps : Context} {body : Expression} (K : Value → Prop)
    (he : Yields td env e (.list vs)) (hf : Yields td env f (.closure cb cg ps body))
    (hcall : ∀ u ∈ vs, ArgsHaveType td ps [u] ∧
      ∃ k, Yields td (Env.extend ⟨cb, cg⟩ ps [u]) body k ∧ K k)
    (hcmp : ∀ k k', K k → K k' → (Value.cmp? k k').isSome) :
    ∃ vs', Yields td env (.prim (.builtin .listSortOn) [] [e, f]) (.list vs') ∧ vs'.Perm vs := by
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
  refine ⟨_, Eval.listSortOn_intro he hf hlen (fun p hp => (hall p hp).1)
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
      Yields td env (.prim (.builtin .listFindIndex) [] [e, f])
        (.option (some (.int (pre.length : Int))))) ∨
    ((∀ u ∈ vs, p u = false) ∧
      Yields td env (.prim (.builtin .listFindIndex) [] [e, f]) (.option none)) := by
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
    ∃ vs', Yields td env (.prim (.builtin .listMap) [] [e, f]) (.list vs') ∧ ∀ w ∈ vs', Q w := by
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
    (hR : ∀ kvs', (∀ q ∈ kvs', ∃ p ∈ kvs, q.1 = p.1 ∧ Q p q.2) →
      (∀ p ∈ kvs, ∃ q ∈ kvs', q.1 = p.1 ∧ Q p q.2) → R (.hashmap kvs')) :
    ∃ v, Yields td env (.prim (.builtin .hashmapMap) [] [m, f]) v ∧ R v :=
  let ⟨kvs', h, hq, hp⟩ := exists_hashmapMap_rel Q hm hf hcall
  ⟨_, h, hR kvs' hq hp⟩

theorem exists_listSortOn_R {td : TypeDecls} {env : Env} {e f : Expression} {vs : List Value}
    {cb : Bindings} {cg : Globals} {ps : Context} {body : Expression} (K : Value → Prop)
    {R : Value → Prop} (he : Yields td env e (.list vs))
    (hf : Yields td env f (.closure cb cg ps body))
    (hcall : ∀ u ∈ vs, ArgsHaveType td ps [u] ∧
      ∃ k, Yields td (Env.extend ⟨cb, cg⟩ ps [u]) body k ∧ K k)
    (hcmp : ∀ k k', K k → K k' → (Value.cmp? k k').isSome)
    (hR : ∀ vs', vs'.Perm vs → R (.list vs')) :
    ∃ v, Yields td env (.prim (.builtin .listSortOn) [] [e, f]) v ∧ R v :=
  let ⟨vs', h, hp⟩ := exists_listSortOn K he hf hcall hcmp
  ⟨_, h, hR vs' hp⟩

theorem exists_listMap_R {td : TypeDecls} {env : Env} {e f : Expression} {vs : List Value}
    {cb : Bindings} {cg : Globals} {ps : Context} {body : Expression} (Q : Value → Prop)
    {R : Value → Prop} (he : Yields td env e (.list vs))
    (hf : Yields td env f (.closure cb cg ps body))
    (hcall : ∀ u ∈ vs, ArgsHaveType td ps [u] ∧
      ∃ w, Yields td (Env.extend ⟨cb, cg⟩ ps [u]) body w ∧ Q w)
    (hR : ∀ vs', (∀ w ∈ vs', Q w) → R (.list vs')) :
    ∃ v, Yields td env (.prim (.builtin .listMap) [] [e, f]) v ∧ R v :=
  let ⟨vs', h, hq⟩ := exists_listMap Q he hf hcall
  ⟨_, h, hR vs' hq⟩

/-- `exists_listMap_R` with `Q` relating each element to its image: every element has an image in
the result, and everything in the result is the image of an element. -/
theorem exists_listMap_rel_R {td : TypeDecls} {env : Env} {e f : Expression} {vs : List Value}
    {cb : Bindings} {cg : Globals} {ps : Context} {body : Expression} (Q : Value → Value → Prop)
    {R : Value → Prop} (he : Yields td env e (.list vs))
    (hf : Yields td env f (.closure cb cg ps body))
    (hcall : ∀ u ∈ vs, ArgsHaveType td ps [u] ∧
      ∃ w, Yields td (Env.extend ⟨cb, cg⟩ ps [u]) body w ∧ Q u w)
    (hR : ∀ vs', (∀ u ∈ vs, ∃ w ∈ vs', Q u w) → (∀ w ∈ vs', ∃ u ∈ vs, Q u w) → R (.list vs')) :
    ∃ v, Yields td env (.prim (.builtin .listMap) [] [e, f]) v ∧ R v := by
  have : ∃ vs' : List Value, vs.length = vs'.length ∧
      (∀ p ∈ vs.zip vs', ArgsHaveType td ps [p.1] ∧
        Yields td (Env.extend ⟨cb, cg⟩ ps [p.1]) body p.2) ∧
      (∀ u ∈ vs, ∃ w ∈ vs', Q u w) ∧ ∀ w ∈ vs', ∃ u ∈ vs, Q u w := by
    clear he hR
    induction vs with
    | nil => exact ⟨[], rfl, by simp, by simp, by simp⟩
    | cons u vs ih =>
      obtain ⟨hat, w, hw, hQ⟩ := hcall u List.mem_cons_self
      obtain ⟨vs', hlen, hall, hfwd, hbwd⟩ := ih (fun x hx => hcall x (List.mem_cons_of_mem _ hx))
      refine ⟨w :: vs', by simp [hlen], ?_, ?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp (by simpa using hq) with rfl | hq
        · exact ⟨hat, hw⟩
        · exact hall q hq
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨w, List.mem_cons_self, hQ⟩
        · obtain ⟨w', hw', h⟩ := hfwd x hx
          exact ⟨w', List.mem_cons_of_mem _ hw', h⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨u, List.mem_cons_self, hQ⟩
        · obtain ⟨u', hu', h⟩ := hbwd x hx
          exact ⟨u', List.mem_cons_of_mem _ hu', h⟩
  obtain ⟨vs', hlen, hall, hfwd, hbwd⟩ := this
  exact ⟨_, listMap he hf hlen hall, hR vs' hfwd hbwd⟩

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

namespace Repositories

/-- `u` is one entry of a repository history: a commit hash beside its message. -/
def IsCommitEntry (u : Value) : Prop := ∃ h m : String, u = .tuple [.string h, .string m]

/-- Whether the history entry `u` is the commit `c`: what the body's search compares. -/
def hashIs (c : String) : Value → Bool
  | .tuple (.string h :: _) => h == c
  | _ => false

/-- Every commit of `commits` the history `arr` holds has an older commit after it. -/
def BaseFor (commits : List String) (arr : Array Value) : Prop :=
  ∀ c ∈ commits, ∀ n, arr.toList.findIdx? (hashIs c) = some n → n + 1 < arr.size

/-- A `PerRepositoryInfo` value whose history is well formed and whose every referenced index has
an older commit after it and is a commit of `commits`. -/
def InfoGood (commits : List String) (info : Value) : Prop :=
  ∃ refs arr, info = .struct "PerRepositoryInfo"
      [("referencedCommits", .list refs), ("repoCommits", .array arr)] ∧
    (∀ u ∈ arr.toList, IsCommitEntry u) ∧ BaseFor commits arr ∧
    ∀ r ∈ refs, ∃ n : Nat, r = .int n ∧ n + 1 < arr.size ∧
      ∃ c ∈ commits, ∃ m : String, arr[n]? = some (.tuple [.string c, .string m])

/-- Every binding of the map is a path bound to an `InfoGood` value. -/
def MapGood (commits : List String) (kvs : KeyValues) : Prop :=
  ∀ p ∈ kvs, (∃ s : String, p.1 = .string s) ∧ InfoGood commits p.2

/-- `info` references an index of its history holding the commit `c`. -/
def CoversEntry (c : String) (info : Value) : Prop :=
  ∃ refs arr, info = .struct "PerRepositoryInfo"
      [("referencedCommits", .list refs), ("repoCommits", .array arr)] ∧
    ∃ (n : Nat) (m : String), .int n ∈ refs ∧ arr[n]? = some (.tuple [.string c, .string m])

/-- Some path of the map is bound, and every binding of that path covers `c`.  Asking it of every
binding, not just one, is what survives a put, which erases all of a key's bindings. -/
def Covered (kvs : KeyValues) (c : String) : Prop :=
  ∃ s : String, (∃ w, (.string s, w) ∈ kvs) ∧ ∀ w, (.string s, w) ∈ kvs → CoversEntry c w

/-- The repository `r`'s history holds the commit `c`. -/
def RepoHas (c : String) (r : Value) : Prop :=
  ∃ cs, r.field? "commits" = some (.list cs) ∧
    ∃ msg, Value.tuple [.struct "GitRevision" [("hash", .string c)], msg] ∈ cs

/-- Every commit the repository `r` lists is one of `commits`. -/
def RepoWithin (commits : List String) (r : Value) : Prop :=
  ∃ cs, r.field? "commits" = some (.list cs) ∧ ∀ x ∈ cs, ∃ c ∈ commits, ∃ m : String,
    x = .tuple [.struct "GitRevision" [("hash", .string c)], .string m]

end Repositories

open Repositories

/-- The precondition: every commit of the changeset a history contains has a base revision. -/
def assignCommitsToRepositoryHistories.BaseRevisionExists (historyIndex commitsInChange : Value) :
    Prop :=
  ∀ entries (commits : List String), historyIndex = .list entries →
    commitsInChange = .list (commits.map .string) →
    ∀ path arr, Value.tuple [path, .array arr] ∈ entries → BaseFor commits arr

theorem Repositories.IsCommitEntry.hasType {td : TypeDecls} {u : Value} (h : IsCommitEntry u) :
    u.HasType td (.tuple [.string, .string]) := by
  obtain ⟨a, b, rfl⟩ := h
  exact .tuple rfl (by simp)

theorem Repositories.InfoGood.hasType {td : TypeDecls} {commits : List String} {info : Value}
    (hsd : td.ss.lookup "PerRepositoryInfo" = some PerRepositoryInfo) (h : InfoGood commits info) :
    info.HasType td (.struct "PerRepositoryInfo") := by
  obtain ⟨refs, arr, rfl, harr, -, hrefs⟩ := h
  refine .struct hsd (by simp [PerRepositoryInfo]) ?_
  intro f t v hf hv
  simp only [PerRepositoryInfo, List.lookup] at hf hv
  split at hf <;> simp_all
  · obtain rfl := hf
    obtain rfl := hv
    exact .list fun r hr => by obtain ⟨n, rfl, -⟩ := hrefs r hr; exact .int _
  · split at hf <;> simp_all
    obtain rfl := hf
    obtain rfl := hv
    exact .array fun u hu => (harr u (by simpa using hu)).hasType

/-- Recording index `n` of a history it is in range of keeps the info good. -/
theorem addCommitRef.apply_good {td : TypeDecls} {gs : Globals} {commits : List String}
    {refs : List Value} {arr : Array Value} {n : Nat}
    (hsd : td.ss.lookup "PerRepositoryInfo" = some PerRepositoryInfo)
    (hgood : InfoGood commits (.struct "PerRepositoryInfo"
      [("referencedCommits", .list refs), ("repoCommits", .array arr)]))
    (hn : n + 1 < arr.size)
    (hc : ∃ c ∈ commits, ∃ m : String, arr[n]? = some (.tuple [.string c, .string m])) :
    addCommitRef.Apply td gs [.int n, .struct "PerRepositoryInfo"
        [("referencedCommits", .list refs), ("repoCommits", .array arr)]]
      (.struct "PerRepositoryInfo"
        [("referencedCommits", .list (.int n :: refs)), ("repoCommits", .array arr)]) ∧
    InfoGood commits (.struct "PerRepositoryInfo"
        [("referencedCommits", .list (.int n :: refs)), ("repoCommits", .array arr)]) := by
  obtain ⟨refs', arr', heq, harr, hbase, hrefs⟩ := hgood
  simp only [Value.struct.injEq, List.cons.injEq, Prod.mk.injEq, Value.list.injEq,
    Value.array.injEq, true_and, and_true] at heq
  obtain ⟨rfl, rfl⟩ := heq
  refine ⟨.EApply _ (.cons "idx" (.int _) (.cons "info"
    (InfoGood.hasType hsd ⟨_, _, rfl, harr, hbase, hrefs⟩) .nil)) ?_,
    _, _, rfl, harr, hbase, ?_⟩
  · have hupd : FieldValues.update
        [("referencedCommits", .list refs), ("repoCommits", .array arr)]
        [("referencedCommits", .list (.int n :: refs))] =
        [("referencedCommits", .list (.int n :: refs)), ("repoCommits", .array arr)] := by
      simp [FieldValues.update, List.lookup]
    rw [← hupd]
    exact Eval.Yields.structUpdate (.varRef (by yields_lookup))
      (.cons "referencedCommits" (.listCons (.varRef (by yields_lookup))
        (.structGet (.varRef (by yields_lookup)) rfl)) .nil)
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨n, rfl, hn, hc⟩
    · exact hrefs r hr

/-- The last index of a non-empty list of indices is one of them. -/
theorem assignCommitsToRepositoryHistories.lastIndex.apply_mem {td : TypeDecls} {gs : Globals}
    (hDeclares : Model.Declares td gs) :
    ∀ (rcs : List Value) (rc : Value), (∀ r ∈ rc :: rcs, ∃ i : Int, r = .int i) →
      ∃ v, assignCommitsToRepositoryHistories.lastIndex.Apply td gs [rc, .list rcs] v ∧
        v ∈ rc :: rcs := by
  intro rcs
  induction rcs with
  | nil =>
    intro rc hints
    obtain ⟨i, rfl⟩ := hints rc List.mem_cons_self
    refine ⟨.int i, .EApply _ (.cons "idx" (.int _) (.cons "rest" (.list (by simp)) .nil)) ?_,
      List.mem_cons_self⟩
    exact Eval.Yields.listMatch_nil (.varRef (by yields_lookup)) (.varRef (by yields_lookup))
  | cons r rs ih =>
    intro rc hints
    obtain ⟨i, rfl⟩ := hints rc List.mem_cons_self
    obtain ⟨v, happly, hmem⟩ := ih r fun r' hr' => hints r' (List.mem_cons_of_mem _ hr')
    have hrest : (Value.list (r :: rs)).HasType td (.list .int) := .list fun r' hr' => by
      obtain ⟨j, rfl⟩ := hints r' (List.mem_cons_of_mem _ hr'); exact .int _
    refine ⟨v, .EApply _ (.cons "idx" (.int _) (.cons "rest" hrest .nil)) ?_,
      List.mem_cons_of_mem _ hmem⟩
    exact Eval.Yields.listMatch_cons (.varRef (by yields_lookup))
      (.app_global (by yields_lookup using hDeclares.lastIndex) (by yields_lookup)
        (.cons (.varRef (by yields_lookup)) (.cons (.varRef (by yields_lookup)) .nil))
        (by yields_lookup using happly))

theorem Repositories.findIdx?_of_first {p : Value → Bool} {vs pre post : List Value} {w : Value}
    (h : vs = pre ++ w :: post) (hpre : ∀ u ∈ pre, p u = false) (hw : p w = true) :
    vs.findIdx? p = some pre.length := by
  subst h
  induction pre with
  | nil => simp [List.findIdx?_cons, hw]
  | cons a pre ih =>
    simp [List.findIdx?_cons, hpre a List.mem_cons_self,
      ih fun u hu => hpre u (List.mem_cons_of_mem _ hu)]

/-- Read backwards, a fold whose every step reaches `P` only from a start in `P` and only on an
element meeting `G`: if it ends in `P`, it started in `P` and every element meets `G`. -/
theorem List.foldSteps_back {α β : Type} {P : α → Prop} {G : β → Prop} :
    ∀ {a : α} {vs : List β} {accs : List α}, vs.length = accs.length →
      (∀ p ∈ List.foldSteps a vs accs, P p.2 → P p.1.1 ∧ G p.1.2) →
      P (accs.getLastD a) → P a ∧ ∀ x ∈ vs, G x
  | _, [], [], _, _, h => ⟨h, by simp⟩
  | a, x :: vs, b :: accs, hlen, hstep, h => by
    rw [List.getLastD_cons] at h
    obtain ⟨hb, hall⟩ := List.foldSteps_back (by simpa using hlen)
      (fun p hp => hstep p (by simp [hp])) h
    obtain ⟨ha, hx⟩ := hstep ((a, x), b) (by simp) hb
    exact ⟨ha, List.forall_mem_cons.mpr ⟨hx, hall⟩⟩

/-- What `baseRevisionExists`'s search predicate answered, read as `hashIs`. -/
theorem Repositories.hashIs_of_eval {td : TypeDecls} {env : Env} {u : Value} {c : String}
    {b : Bool} (hu : env.lookup "c" = some u) (hc : env.lookup "commit" = some (.string c))
    (h : Eval td env (.equals (.tupleGet (.varRef "c") 0) (.varRef "commit")) (.bool b)) :
    hashIs c u = b := by
  cases h with
  | EEquals _ _ hl hr hb =>
  obtain ⟨vs, hvs, hv⟩ := Eval.tupleGet_inv hl
  rw [Eval.varRef_inv hvs] at hu
  rw [Eval.varRef_inv hr] at hc
  cases hu
  cases hc
  rcases vs with _ | ⟨v, vs⟩
  · simp at hv
  simp only [List.getElem?_cons_zero, Option.some.injEq] at hv
  subst hv
  cases v <;> simp_all [Value.beq?, hashIs]

theorem Repositories.MapGood.hasType {td : TypeDecls} {commits : List String} {kvs : KeyValues}
    (hsd : td.ss.lookup "PerRepositoryInfo" = some PerRepositoryInfo) (h : MapGood commits kvs) :
    (Value.hashmap kvs).HasType td (.hashmap .string (.struct "PerRepositoryInfo")) :=
  .hashmap (fun p hp => by obtain ⟨s, hs⟩ := (h p hp).1; exact hs ▸ .string s)
    (fun p hp => (h p hp).2.hasType hsd)

/-- What a search of the map finds: nothing, or a path bound to a good info. -/
def Repositories.FoundGood (commits : List String) (o : Option Value) : Prop :=
  o = none ∨ ∃ (s : String) (info : Value), o = some (.tuple [.string s, info]) ∧ InfoGood commits info

theorem Repositories.FoundGood.hasType {td : TypeDecls} {commits : List String} {o : Option Value}
    (hsd : td.ss.lookup "PerRepositoryInfo" = some PerRepositoryInfo) (h : FoundGood commits o) :
    (Value.option o).HasType td (.option (.tuple [.string, .struct "PerRepositoryInfo"])) := by
  rcases h with rfl | ⟨s, info, rfl, hinfo⟩
  · exact .optionNone
  · exact .optionSome (.tuple rfl (by simp [hinfo.hasType hsd]))

/-- What a search of the map for `c` finds: nothing, or a path's binding with a reference recorded
and a history holding `c`. -/
def Repositories.FoundIn (commits : List String) (c : String) (kvs : KeyValues)
    (o : Option Value) : Prop :=
  o = none ∨ ∃ (s : String) (refs : List Value) (arr : Array Value) (n : Nat),
    o = some (.tuple [.string s, .struct "PerRepositoryInfo"
      [("referencedCommits", .list (.int n :: refs)), ("repoCommits", .array arr)]]) ∧
    (.string s, .struct "PerRepositoryInfo"
      [("referencedCommits", .list refs), ("repoCommits", .array arr)]) ∈ kvs ∧
    InfoGood commits (.struct "PerRepositoryInfo"
      [("referencedCommits", .list (.int n :: refs)), ("repoCommits", .array arr)]) ∧
    ∃ m : String, arr[n]? = some (.tuple [.string c, .string m])

theorem Repositories.FoundIn.foundGood {commits : List String} {c : String} {kvs : KeyValues}
    {o : Option Value} (h : FoundIn commits c kvs o) : FoundGood commits o := by
  rcases h with rfl | ⟨s, refs, arr, n, rfl, -, hinfo, -⟩
  · exact .inl rfl
  · exact .inr ⟨s, _, rfl, hinfo⟩

theorem Repositories.beq?_string (a b : String) :
    Value.beq? (.string a) (.string b) = some (a == b) := by
  simp [Value.beq?]

/-- An erase keeps every binding whose key compares unequal, and keeps nothing else. -/
theorem Repositories.erase?_mem_iff {kvs kvs' : KeyValues} {k : Value}
    (h : KeyValues.erase? kvs k = some kvs') {p : Value × Value} :
    p ∈ kvs' ↔ p ∈ kvs ∧ Value.beq? p.1 k = some false := by
  induction kvs generalizing kvs' with
  | nil =>
    obtain rfl : kvs' = [] := by simpa [KeyValues.erase?] using h.symm
    simp
  | cons q kvs ih =>
    obtain ⟨a, w⟩ := q
    unfold KeyValues.erase? at h
    split at h
    · rename_i rest hb hrest
      obtain rfl : rest = kvs' := Option.some.inj h
      rw [ih hrest]
      constructor
      · rintro ⟨hp, hpk⟩
        exact ⟨List.mem_cons_of_mem _ hp, hpk⟩
      · rintro ⟨hp, hpk⟩
        rcases List.mem_cons.mp hp with rfl | hp
        · simp [hb] at hpk
        · exact ⟨hp, hpk⟩
    · rename_i rest hb hrest
      obtain rfl : (a, w) :: rest = kvs' := Option.some.inj h
      rw [List.mem_cons, ih hrest]
      constructor
      · rintro (rfl | ⟨hp, hpk⟩)
        · exact ⟨List.mem_cons_self, hb⟩
        · exact ⟨List.mem_cons_of_mem _ hp, hpk⟩
      · rintro ⟨hp, hpk⟩
        rcases List.mem_cons.mp hp with rfl | hp
        · exact .inl rfl
        · exact .inr ⟨hp, hpk⟩
    · exact absurd h (by simp)

/-- Recording a reference in the binding of `s` keeps every covered commit covered. -/
theorem Repositories.Covered.insert {kvs kvs' : KeyValues} {s c : String} {refs : List Value}
    {arr : Array Value} {n : Nat} (hcov : Covered kvs c)
    (horig : (.string s, .struct "PerRepositoryInfo"
      [("referencedCommits", .list refs), ("repoCommits", .array arr)]) ∈ kvs)
    (herase : KeyValues.erase? kvs (.string s) = some kvs') :
    Covered ((.string s, .struct "PerRepositoryInfo"
      [("referencedCommits", .list (.int n :: refs)), ("repoCommits", .array arr)]) :: kvs') c := by
  obtain ⟨t, ⟨w0, hw0⟩, hall⟩ := hcov
  by_cases hts : t = s
  · subst hts
    refine ⟨t, ⟨_, List.mem_cons_self⟩, fun w hw => ?_⟩
    rcases List.mem_cons.mp hw with h | hw
    · simp only [Prod.mk.injEq, true_and] at h
      subst h
      obtain ⟨refs0, arr0, heq, k, m, hk, hm⟩ := hall _ horig
      simp only [Value.struct.injEq, List.cons.injEq, Prod.mk.injEq, Value.list.injEq,
        Value.array.injEq, true_and, and_true] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact ⟨_, _, rfl, k, m, List.mem_cons_of_mem _ hk, hm⟩
    · have := ((erase?_mem_iff herase).mp hw).2
      simp [beq?_string] at this
  · refine ⟨t, ⟨w0, List.mem_cons_of_mem _ ((erase?_mem_iff herase).mpr ⟨hw0, ?_⟩)⟩,
      fun w hw => ?_⟩
    · simp [beq?_string, hts]
    · rcases List.mem_cons.mp hw with h | hw
      · simp only [Prod.mk.injEq, Value.string.injEq] at h
        exact absurd h.1 hts
      · exact hall w ((erase?_mem_iff herase).mp hw).1

/-- Recording a reference to `c` in a binding whose history holds `c` covers it. -/
theorem Repositories.Covered.insert_self {kvs kvs' : KeyValues} {s c m : String}
    {refs : List Value} {arr : Array Value} {n : Nat}
    (hm : arr[n]? = some (.tuple [.string c, .string m]))
    (herase : KeyValues.erase? kvs (.string s) = some kvs') :
    Covered ((.string s, .struct "PerRepositoryInfo"
      [("referencedCommits", .list (.int n :: refs)), ("repoCommits", .array arr)]) :: kvs') c := by
  refine ⟨s, ⟨_, List.mem_cons_self⟩, fun w hw => ?_⟩
  rcases List.mem_cons.mp hw with h | hw
  · simp only [Prod.mk.injEq, true_and] at h
    subst h
    exact ⟨_, _, rfl, n, m, List.mem_cons_self, hm⟩
  · have := ((erase?_mem_iff herase).mp hw).2
    simp [beq?_string] at this

/-- A map keyed by strings can always have a string key erased. -/
theorem Repositories.erase?_string {kvs : KeyValues} (hk : ∀ p ∈ kvs, ∃ s : String, p.1 = .string s)
    (k : String) : ∃ kvs', KeyValues.erase? kvs (.string k) = some kvs' := by
  induction kvs with
  | nil => exact ⟨[], rfl⟩
  | cons p kvs ih =>
    obtain ⟨a, w⟩ := p
    obtain ⟨s, hs⟩ := hk _ List.mem_cons_self
    simp only at hs
    subst hs
    obtain ⟨r, hr⟩ := ih fun q hq => hk q (List.mem_cons_of_mem _ hq)
    cases hb : (s == k)
    · exact ⟨(.string s, w) :: r, by simp [KeyValues.erase?, Value.beq?, hb, hr]⟩
    · exact ⟨r, by simp [KeyValues.erase?, Value.beq?, hb, hr]⟩

theorem Repositories.MapGood.insert {commits : List String} {kvs kvs' : KeyValues} {k : String}
    {info : Value} (hmap : MapGood commits kvs) (hinfo : InfoGood commits info)
    (herase : KeyValues.erase? kvs (.string k) = some kvs') :
    MapGood commits ((.string k, info) :: kvs') := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact ⟨⟨k, rfl⟩, hinfo⟩
  · exact hmap p (KeyValues.mem_of_erase? herase hp)

theorem Repositories.strings_of_hasType {td : TypeDecls} {vs : List Value}
    (h : (Value.list vs).HasType td (.list .string)) : ∃ cs : List String, vs = cs.map .string := by
  cases h with
  | list hall =>
    induction vs with
    | nil => exact ⟨[], rfl⟩
    | cons v vs ih =>
      obtain ⟨cs, rfl⟩ := ih fun w hw => hall w (List.mem_cons_of_mem _ hw)
      cases hall v List.mem_cons_self with
      | string s => exact ⟨s :: cs, rfl⟩

theorem Repositories.hasType_strings {td : TypeDecls} {ws : List Value}
    (h : ∀ w ∈ ws, ∃ s : String, w = .string s) : (Value.list ws).HasType td (.list .string) :=
  .list fun w hw => by obtain ⟨s, rfl⟩ := h w hw; exact .string s

theorem Repositories.IsCommitEntry.of_hasType {td : TypeDecls} {u : Value}
    (h : u.HasType td (.tuple [.string, .string])) : IsCommitEntry u := by
  cases h with
  | @tuple vs _ hlen hall =>
    match vs, hlen with
    | [a, b], _ =>
      cases hall (a, .string) (by simp) with
      | string h =>
        cases hall (b, .string) (by simp) with
        | string m => exact ⟨h, m, rfl⟩

/-- A history entry, as typing gives it. -/
theorem Repositories.historyEntry_of_hasType {td : TypeDecls} {u : Value}
    (h : u.HasType td (.tuple [.string, .array (.tuple [.string, .string])])) :
    ∃ (p : String) (arr : Array Value), u = .tuple [.string p, .array arr] ∧
      ∀ x ∈ arr.toList, IsCommitEntry x := by
  cases h with
  | @tuple vs _ hlen hall =>
    match vs, hlen with
    | [a, b], _ =>
      cases hall (a, .string) (by simp) with
      | string p =>
        cases hall (b, .array (.tuple [.string, .string])) (by simp) with
        | array harr => exact ⟨p, _, rfl, fun x hx => IsCommitEntry.of_hasType (harr x hx)⟩

theorem Repositories.beq?_nil (ws : List Value) :
    Value.beq? (.list ws) (.list []) = some ws.isEmpty := by
  cases ws <;> rfl

theorem Repositories.gitRevision_hasType {td : TypeDecls} {h : String}
    (hgit : td.ss.lookup "GitRevision" = some GitRevision) :
    (Value.struct "GitRevision" [("hash", .string h)]).HasType td (.struct "GitRevision") := by
  refine .struct hgit (by simp [GitRevision]) ?_
  intro f t v hf hv
  simp only [GitRevision, List.lookup] at hf hv
  split at hf <;> simp_all
  obtain rfl := hf
  obtain rfl := hv
  exact .string _

theorem Repositories.repository_hasType {td : TypeDecls} {name path h : String}
    {cs : List Value} (hrepo : td.ss.lookup "Repository" = some Repository)
    (hgit : td.ss.lookup "GitRevision" = some GitRevision)
    (hcs : ∀ c ∈ cs, c.HasType td (.tuple [.struct "GitRevision", .string])) :
    (Value.struct "Repository" [("name", .string name), ("path", .string path),
      ("baseRevision", .struct "GitRevision" [("hash", .string h)]),
      ("commits", .list cs)]).HasType td (.struct "Repository") := by
  refine .struct hrepo (by simp [Repository]) ?_
  intro f t v hf hv
  simp only [Repository, List.lookup] at hf hv
  split at hf <;> simp_all
  · obtain rfl := hf; obtain rfl := hv; exact .string _
  split at hf <;> simp_all
  · obtain rfl := hf; obtain rfl := hv; exact .string _
  split at hf <;> simp_all
  · obtain rfl := hf; obtain rfl := hv; exact gitRevision_hasType hgit
  split at hf <;> simp_all
  obtain rfl := hf; obtain rfl := hv; exact .list hcs

/-- Searching a map of good infos for a commit of the changeset answers with nothing or with a good
info, and has an answer. -/
theorem assignCommitsToRepositoryHistories.findCommitRepoIndex.apply_good {td : TypeDecls}
    {gs : Globals} {commits : List String} {c : String} {kvs : KeyValues}
    (hDeclares : Model.Declares td gs) (hc : c ∈ commits) (hmap : MapGood commits kvs) :
    ∃ o, assignCommitsToRepositoryHistories.findCommitRepoIndex.Apply td gs
      [.string c, .hashmap kvs] (.option o) ∧ FoundIn commits c kvs o := by
  have hsd := hDeclares.perRepositoryInfo
  have key : ∃ v, Eval.Yields td (assignCommitsToRepositoryHistories.findCommitRepoIndex.callEnv gs
      [.string c, .hashmap kvs]) assignCommitsToRepositoryHistories.findCommitRepoIndex.body v ∧
      ∃ o, v = .option o ∧ FoundIn commits c kvs o := by
    simp only [assignCommitsToRepositoryHistories.findCommitRepoIndex]
    refine Eval.Yields.exists_listFoldl_inv _
      (Eval.Yields.hashmapToList (.varRef (by yields_lookup))) (Eval.ENone _) .lam
      ⟨none, rfl, .inl rfl⟩ ?_
    intro acc u hu ⟨o, hacc, hgo⟩
    subst hacc
    obtain ⟨⟨k, info⟩, hp, rfl⟩ := List.mem_map.mp hu
    obtain ⟨⟨s, hs⟩, hinfo⟩ := hmap _ hp
    simp only at hs
    subst hs
    have huTy : (Value.tuple [.string s, info]).HasType td
        (.tuple [.string, .struct "PerRepositoryInfo"]) :=
      .tuple rfl (by simp [hinfo.hasType hsd])
    refine ⟨.cons "found" (hgo.foundGood.hasType hsd) (.cons "entry" huTy .nil), ?_⟩
    rcases hgo with rfl | ⟨s', refs', arr', n', rfl, hmem', hinfo', hm'⟩
    · obtain ⟨refs, arr, rfl, harr, hbase, hrefs⟩ := hinfo
      -- The predicate's call on one history entry.
      have hcall : ∀ (env : Env) (u : Value) (b : Bool), u ∈ arr.toList → hashIs c u = b →
          env.bindings.lookup "commit" = some (.string c) →
          ArgsHaveType td [("c", .tuple [.string, .string])] [u] ∧
          Eval.Yields td (Env.extend env [("c", .tuple [.string, .string])] [u])
            (.equals (.tupleGet (.varRef "c") 0) (.varRef "commit")) (.bool b) := by
        intro env u b hu hb henv
        obtain ⟨h, m, rfl⟩ := harr u hu
        subst hb
        refine ⟨.cons "c" (IsCommitEntry.hasType ⟨h, m, rfl⟩) .nil, ?_⟩
        exact .equals (.tupleGet (.varRef (by yields_lookup)) rfl)
          (.varRef (v := .string c) (by simp [Env.extend, Env.lookup, List.lookup, henv]))
          (by simp [Value.beq?, hashIs])
      rcases Eval.Yields.first_or_none (hashIs c) arr.toList with
        ⟨pre, w, post, hsplit, hpre, hw⟩ | hall
      · have hn := hbase c hc pre.length (findIdx?_of_first hsplit hpre hw)
        have hwmem : w ∈ arr.toList := by
          rw [hsplit]; exact List.mem_append_right _ List.mem_cons_self
        obtain ⟨h, m, hwe⟩ := harr w hwmem
        have hhc : h = c := by rw [hwe] at hw; simpa [hashIs] using hw
        have hm : arr[pre.length]? = some (.tuple [.string c, .string m]) := by
          rw [← Array.getElem?_toList, hsplit, ← hhc, ← hwe]; simp
        obtain ⟨happ, hgood'⟩ :=
          addCommitRef.apply_good (gs := gs) hsd ⟨refs, arr, rfl, harr, hbase, hrefs⟩ hn
            ⟨c, hc, m, hm⟩
        refine ⟨_, ?_, _, rfl, .inr ⟨s, refs, arr, pre.length, rfl, hp, hgood', m, hm⟩⟩
        refine .optionMatch_none (.varRef (by yields_lookup))
          (.let_ (.tupleGet (.varRef (by yields_lookup)) rfl)
            (.let_ (.arrayToList (.structGet (.varRef (by yields_lookup)) rfl)) ?_))
        refine .optionMatch_some (.listFindIndex_found (pre := pre) (w := w) (post := post)
          (by rw [← hsplit]; exact .varRef (by yields_lookup)) .lam ?_ ?_ ?_) ?_
        · exact fun u hu => hcall _ u false (by rw [hsplit]; exact List.mem_append_left _ hu)
            (hpre u hu) (by yields_lookup)
        · exact .cons "c" (IsCommitEntry.hasType
            (harr w (by rw [hsplit]; exact List.mem_append_right _ List.mem_cons_self))) .nil
        · exact (hcall _ w true (by rw [hsplit]; exact List.mem_append_right _ List.mem_cons_self)
            hw (by yields_lookup)).2
        · exact Eval.ESome _ (Eval.Yields.tupleNew (.cons (.tupleGet (.varRef (by yields_lookup)) rfl)
            (.cons (.app_global (by yields_lookup using hDeclares.addCommitRef) (by yields_lookup)
              (.cons (.varRef (by yields_lookup)) (.cons (.varRef (by yields_lookup)) .nil))
              (by yields_lookup using happ)) .nil)))
      · refine ⟨_, ?_, _, rfl, .inl rfl⟩
        refine .optionMatch_none (.varRef (by yields_lookup))
          (.let_ (.tupleGet (.varRef (by yields_lookup)) rfl)
            (.let_ (.arrayToList (.structGet (.varRef (by yields_lookup)) rfl)) ?_))
        refine .optionMatch_none (.listFindIndex_notFound (.varRef (by yields_lookup)) .lam ?_)
          (Eval.ENone _)
        exact fun u hu => hcall _ u false hu (hall u hu) (by yields_lookup)
    · exact ⟨_, Eval.Yields.optionMatch_some (.varRef (by yields_lookup))
        (.varRef (by yields_lookup)), _, rfl, .inr ⟨s', refs', arr', n', rfl, hmem', hinfo', hm'⟩⟩
  obtain ⟨v, hv, o, rfl, hgood⟩ := key
  exact ⟨o, .EApply _ (.cons "commit" (.string c) (.cons "perRepositoryInfo"
    (hmap.hasType hsd) .nil)) hv, hgood⟩

/-- A call has a value: the body's `unreachable` — the read of a referenced repository's base
revision — is never reached, given `BaseRevisionExists`.  When that value is a success, every
commit of the changeset is in a repository it lists, and every repository lists only commits of the
changeset. -/
theorem assignCommitsToRepositoryHistories.apply_exists_covers {td : TypeDecls} {gs : Globals}
    {historyIndex : Value} {commits : List String}
    (hDeclares : Model.Declares td gs)
    (hHistory : historyIndex.HasType td
      (.list (.tuple [.string, .array (.tuple [.string, .string])])))
    (hBase : BaseRevisionExists historyIndex (.list (commits.map .string))) :
    ∃ v, assignCommitsToRepositoryHistories.Apply td gs [historyIndex, .list (commits.map .string)] v ∧
      ∀ rs, v = .except (.ok (.list rs)) → (∀ c ∈ commits, ∃ r ∈ rs, RepoHas c r) ∧
        ∀ r ∈ rs, RepoWithin commits r := by
  have hsd := hDeclares.perRepositoryInfo
  have hargs : ArgsHaveType td assignCommitsToRepositoryHistories.parameters
      [historyIndex, .list (commits.map .string)] :=
    .cons "historyIndex" hHistory (.cons "commitsInChange" (hasType_strings fun w hw => by
      obtain ⟨c, -, rfl⟩ := List.mem_map.mp hw; exact ⟨c, rfl⟩) .nil)
  cases hHistory with
  | @list entries _ hentries =>
  suffices h : ∃ v, Eval.Yields td (assignCommitsToRepositoryHistories.callEnv gs
      [.list entries, .list (commits.map .string)]) assignCommitsToRepositoryHistories.body v ∧
      ∀ rs, v = .except (.ok (.list rs)) → (∀ c ∈ commits, ∃ r ∈ rs, RepoHas c r) ∧
        ∀ r ∈ rs, RepoWithin commits r by
    obtain ⟨v, hv, hcov⟩ := h
    exact ⟨v, .EApply _ hargs hv, hcov⟩
  simp only [assignCommitsToRepositoryHistories]
  -- The map from each path to its history.
  refine Eval.Yields.exists_let_P (fun w => ∃ kvs, w = .hashmap kvs ∧ MapGood commits kvs) _ ?_ ?_
  · refine Eval.Yields.exists_listFoldl_inv _ (.varRef (by yields_lookup)) .hashmapEmpty .lam
      ⟨[], rfl, by simp [MapGood]⟩ ?_
    intro acc u hu ⟨kvs, hacc, hmap⟩
    subst hacc
    have huTy := hentries u hu
    obtain ⟨p, arr, rfl, harr⟩ := historyEntry_of_hasType huTy
    refine ⟨.cons "acc" (hmap.hasType hsd) (.cons "entry" huTy .nil), ?_⟩
    obtain ⟨kvs', herase⟩ := erase?_string (fun q hq => (hmap q hq).1) p
    exact ⟨_, .hashmapPut (.varRef (by yields_lookup)) (.tupleGet (.varRef (by yields_lookup)) rfl)
      (.structNew (.cons "referencedCommits" .listNil
        (.cons "repoCommits" (.tupleGet (.varRef (by yields_lookup)) rfl) .nil))) herase,
      _, rfl, hmap.insert ⟨[], arr, rfl, harr, hBase entries commits rfl rfl _ arr hu, by simp⟩
        herase⟩
  intro w0 _ ⟨kvs0, hw0, hmap0⟩
  subst hw0
  -- Each commit of the changeset assigned to the first repository holding it.
  -- A commit visited is left without a repository or covered by one.
  let G2 : Value → Value → Prop := fun u acc => ∀ c, u = .string c →
    ∃ kvs ws, acc = .tuple [.hashmap kvs, .list ws] ∧ (.string c ∈ ws ∨ Covered kvs c)
  refine Eval.Yields.exists_let_P (fun w => (∃ kvs ws, w = .tuple [.hashmap kvs, .list ws] ∧
    MapGood commits kvs ∧ ∀ x ∈ ws, ∃ s : String, x = .string s) ∧
    ∀ u ∈ commits.map Value.string, G2 u w) _ ?_ ?_
  · refine Eval.Yields.exists_listFoldl_accum _ G2 (.varRef (by yields_lookup))
      (.tupleNew (.cons (.varRef (by yields_lookup)) (.cons .listNil .nil))) .lam
      ⟨kvs0, [], rfl, hmap0, by simp⟩ ?_
    intro acc u hu ⟨kvs, ws, hacc, hmap, hws⟩
    subst hacc
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hu
    have hsTy : (Value.tuple [.hashmap kvs, .list ws]).HasType td
        (.tuple [.hashmap .string (.struct "PerRepositoryInfo"), .list .string]) :=
      .tuple rfl (by
        intro q hq
        simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
          or_false] at hq
        rcases hq with rfl | rfl
        · exact hmap.hasType hsd
        · exact hasType_strings hws)
    refine ⟨.cons "s" hsTy (.cons "commit" (.string c) .nil), ?_⟩
    obtain ⟨o, happ, hfound⟩ := findCommitRepoIndex.apply_good hDeclares hc hmap
    rcases hfound with rfl | ⟨s, refs, arr, n, rfl, hmem, hinfo, m, hm⟩
    · refine ⟨_, .optionMatch_none
        (.app_global (by yields_lookup using hDeclares.findCommitRepoIndex) (by yields_lookup)
          (.cons (.varRef (by yields_lookup)) (.cons (.tupleGet (.varRef (by yields_lookup)) rfl)
            .nil)) (by yields_lookup using happ))
        (.tupleNew (.cons (.tupleGet (.varRef (by yields_lookup)) rfl)
          (.cons (.listCons (.varRef (by yields_lookup)) (.tupleGet (.varRef (by yields_lookup)) rfl))
            .nil))), ⟨kvs, _, rfl, hmap, ?_⟩, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨c, rfl⟩
        · exact hws x hx
      · intro u' h c' hc'
        obtain ⟨kvs2, ws2, heq, hor⟩ := h c' hc'
        simp only [Value.tuple.injEq, List.cons.injEq, Value.hashmap.injEq, Value.list.injEq,
          and_true] at heq
        obtain ⟨rfl, rfl⟩ := heq
        exact ⟨_, _, rfl, hor.imp_left (List.mem_cons_of_mem _)⟩
      · intro c' hc'
        obtain rfl : c = c' := by simpa using hc'
        exact ⟨_, _, rfl, .inl List.mem_cons_self⟩
    · obtain ⟨kvs', herase⟩ := erase?_string (fun q hq => (hmap q hq).1) s
      refine ⟨_, .optionMatch_some
        (.app_global (by yields_lookup using hDeclares.findCommitRepoIndex) (by yields_lookup)
          (.cons (.varRef (by yields_lookup)) (.cons (.tupleGet (.varRef (by yields_lookup)) rfl)
            .nil)) (by yields_lookup using happ))
        (.tupleNew (.cons (.hashmapPut (.tupleGet (.varRef (by yields_lookup)) rfl)
            (.tupleGet (.varRef (by yields_lookup)) rfl) (.tupleGet (.varRef (by yields_lookup)) rfl)
            herase)
          (.cons (.tupleGet (.varRef (by yields_lookup)) rfl) .nil))),
        ⟨_, ws, rfl, hmap.insert hinfo herase, hws⟩, ?_, ?_⟩
      · intro u' h c' hc'
        obtain ⟨kvs2, ws2, heq, hor⟩ := h c' hc'
        simp only [Value.tuple.injEq, List.cons.injEq, Value.hashmap.injEq, Value.list.injEq,
          and_true] at heq
        obtain ⟨rfl, rfl⟩ := heq
        exact ⟨_, _, rfl, hor.imp_right fun hcov => hcov.insert hmem herase⟩
      · intro c' hc'
        obtain rfl : c = c' := by simpa using hc'
        exact ⟨_, _, rfl, .inr (Covered.insert_self hm herase)⟩
  rintro w1 _ ⟨⟨kvs1, ws1, hw1, hmap1, -⟩, hcov1⟩
  subst hw1
  refine Eval.Yields.exists_let_P (fun w => w = .list ws1) _
    ⟨_, .tupleGet (.varRef (by yields_lookup)) rfl, rfl⟩ ?_
  rintro _ _ rfl
  -- Each repository's referenced indices sorted.
  refine Eval.Yields.exists_let_P (fun w => ∃ kvs, w = .hashmap kvs ∧ MapGood commits kvs ∧
    ∀ c, Covered kvs1 c → Covered kvs c) _ ?_ ?_
  · refine Eval.Yields.exists_hashmapMap_R
      (fun p w => InfoGood commits w ∧ ∀ c, CoversEntry c p.2 → CoversEntry c w)
      (.tupleGet (.varRef (by yields_lookup)) rfl) .lam ?_ ?_
    · rintro ⟨k, info⟩ hp
      obtain ⟨⟨s, hs⟩, hinfo⟩ := hmap1 _ hp
      simp only at hs
      subst hs
      refine ⟨.cons "_repoPath" (.string s) (.cons "info" (hinfo.hasType hsd) .nil), ?_⟩
      obtain ⟨refs, arr, rfl, harr, hbase, hrefs⟩ := hinfo
      refine Eval.Yields.exists_structUpdate_one
        (fun u => ∃ refs', u = .list refs' ∧ refs'.Perm refs) (.varRef (by yields_lookup)) ?_ ?_
      · exact Eval.Yields.exists_listSortOn_R (fun k => ∃ i : Int, k = .int i)
          (.structGet (.varRef (by yields_lookup)) rfl) .lam
          (fun u hu => by
            obtain ⟨n, rfl, -⟩ := hrefs u hu
            exact ⟨.cons "i" (.int _) .nil, _, .varRef (by yields_lookup), _, rfl⟩)
          (fun k k' ⟨i, hi⟩ ⟨j, hj⟩ => by subst hi hj; simp [Value.cmp?])
          (fun vs' hperm => ⟨vs', rfl, hperm⟩)
      · rintro u ⟨refs', rfl, hperm⟩
        have hupd : FieldValues.update
            [("referencedCommits", .list refs), ("repoCommits", .array arr)]
            [("referencedCommits", .list refs')] =
            [("referencedCommits", .list refs'), ("repoCommits", .array arr)] := by
          simp [FieldValues.update, List.lookup]
        rw [hupd]
        refine ⟨⟨refs', arr, rfl, harr, hbase, fun r hr => hrefs r (hperm.mem_iff.mp hr)⟩, ?_⟩
        rintro c ⟨refs0, arr0, heq, k, m, hk, hm⟩
        simp only [Value.struct.injEq, List.cons.injEq, Prod.mk.injEq, Value.list.injEq,
          Value.array.injEq, true_and, and_true] at heq
        obtain ⟨rfl, rfl⟩ := heq
        exact ⟨refs', _, rfl, k, m, hperm.mem_iff.mpr hk, hm⟩
    · intro kvs' hq hfwd
      refine ⟨kvs', rfl, fun q hq' => ?_, ?_⟩
      · obtain ⟨p, hp, hk, hgood, -⟩ := hq q hq'
        obtain ⟨⟨s, hs⟩, -⟩ := hmap1 p hp
        exact ⟨⟨s, hk.trans hs⟩, hgood⟩
      · rintro c ⟨s, ⟨w0, hw0⟩, hall⟩
        obtain ⟨⟨q1, q2⟩, hq0, hk, -⟩ := hfwd _ hw0
        simp only at hk
        subst hk
        refine ⟨s, ⟨q2, hq0⟩, fun w hw => ?_⟩
        obtain ⟨p, hp, hk', -, hcov'⟩ := hq _ hw
        obtain ⟨p1, p2⟩ := p
        simp only at hk'
        subst hk'
        exact hcov' c (hall p2 hp)
  intro w3 _ ⟨kvs2, hw3, hmap2, hcov2⟩
  subst hw3
  -- One repository per referenced history, one path per unreferenced one.
  -- An entry visited that covers a commit has put a repository holding it in the list.
  let G4 : Value → Value → Prop := fun u acc => ∀ c,
    (∃ (s : String) (w : Value), u = .tuple [.string s, w] ∧ CoversEntry c w) →
    ∃ rs ws, acc = .tuple [.list rs, .list ws] ∧ ∃ r ∈ rs, RepoHas c r
  refine Eval.Yields.exists_let_P (fun w => (∃ rs ws, w = .tuple [.list rs, .list ws] ∧
    (∀ r ∈ rs, r.HasType td (.struct "Repository") ∧ RepoWithin commits r) ∧
    ∀ x ∈ ws, ∃ s : String, x = .string s) ∧
    ∀ u ∈ kvs2.map (fun p => Value.tuple [p.1, p.2]), G4 u w)
    _ ?_ ?_
  · refine Eval.Yields.exists_listFoldl_accum _ G4 (.hashmapToList (.varRef (by yields_lookup)))
      (.tupleNew (.cons .listNil (.cons .listNil .nil))) .lam ⟨[], [], rfl, by simp, by simp⟩ ?_
    intro acc u hu ⟨rs, ws, hacc, hrs, hws⟩
    subst hacc
    obtain ⟨⟨k, info⟩, hp, rfl⟩ := List.mem_map.mp hu
    obtain ⟨⟨p, hk⟩, hinfo⟩ := hmap2 _ hp
    simp only at hk
    subst hk
    have hsTy : (Value.tuple [.list rs, .list ws]).HasType td
        (.tuple [.list (.struct "Repository"), .list .string]) :=
      .tuple rfl (by
        intro q hq
        simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
          or_false] at hq
        rcases hq with rfl | rfl
        · exact .list fun r hr => (hrs r hr).1
        · exact hasType_strings hws)
    have heTy : (Value.tuple [.string p, info]).HasType td
        (.tuple [.string, .struct "PerRepositoryInfo"]) :=
      .tuple rfl (by simp [hinfo.hasType hsd])
    refine ⟨.cons "s" hsTy (.cons "entry" heTy .nil), ?_⟩
    obtain ⟨refs, arr, rfl, harr, hbase, hrefs⟩ := hinfo
    refine Eval.Yields.exists_let_P (fun w => w = .string p) _
      ⟨_, .tupleGet (.varRef (by yields_lookup)) rfl, rfl⟩ ?_
    rintro _ _ rfl
    refine Eval.Yields.exists_let_P (fun w => w = .struct "PerRepositoryInfo"
      [("referencedCommits", .list refs), ("repoCommits", .array arr)]) _
      ⟨_, .tupleGet (.varRef (by yields_lookup)) rfl, rfl⟩ ?_
    rintro _ _ rfl
    rcases refs with _ | ⟨rc, rcs⟩
    · refine ⟨_, .listMatch_nil (.structGet (.varRef (by yields_lookup)) rfl)
        (.tupleNew (.cons (.tupleGet (.varRef (by yields_lookup)) rfl)
          (.cons (.listCons (.varRef (by yields_lookup)) (.tupleGet (.varRef (by yields_lookup)) rfl))
            .nil))), ⟨rs, _, rfl, hrs, ?_⟩, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨p, rfl⟩
        · exact hws x hx
      · intro u' h c' hc'
        obtain ⟨rs0, ws0, heq, hhas⟩ := h c' hc'
        simp only [Value.tuple.injEq, List.cons.injEq, Value.list.injEq, and_true] at heq
        obtain ⟨rfl, rfl⟩ := heq
        exact ⟨_, _, rfl, hhas⟩
      · rintro c ⟨s, w, heq, refs0, arr0, hw, k, m, hk, -⟩
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at heq
        obtain ⟨-, rfl⟩ := heq
        simp only [Value.struct.injEq, List.cons.injEq, Prod.mk.injEq, Value.list.injEq,
          Value.array.injEq, true_and, and_true] at hw
        obtain ⟨rfl, -⟩ := hw
        simp at hk
    obtain ⟨vl, hlast, hmem⟩ := lastIndex.apply_mem hDeclares rcs rc
      (fun r hr => by obtain ⟨n, rfl, -⟩ := hrefs r hr; exact ⟨_, rfl⟩)
    obtain ⟨n, rfl, hn, -⟩ := hrefs _ hmem
    obtain ⟨h, m, hw⟩ := harr arr[n + 1] (Array.getElem_mem_toList hn)
    have hidx : Value.arrayIndex? arr ((n : Int) + 1) = some (.tuple [.string h, .string m]) := by
      rw [← hw]
      simp only [Value.arrayIndex?, show ¬((n : Int) + 1 < 0) by omega, ite_false]
      simp [hn]
    refine Eval.Yields.exists_listMatch_cons_P (.structGet (.varRef (by yields_lookup)) rfl) ?_
    refine Eval.Yields.exists_let_P (fun w => w = .int n) _
      ⟨_, .app_global (by yields_lookup using hDeclares.lastIndex) (by yields_lookup)
        (.cons (.varRef (by yields_lookup)) (.cons (.varRef (by yields_lookup)) .nil))
        (by yields_lookup using hlast), rfl⟩ ?_
    rintro _ _ rfl
    refine Eval.Yields.exists_optionMatch_some_P
      (.arrayIndex (.structGet (.varRef (by yields_lookup)) rfl) (.plus (.varRef (by yields_lookup))
        .intLit) hidx) ?_
    -- The repository's name: its path's last component, or the path itself.
    have hname : ∀ env : Env, env.lookup "repoPath" = some (.string p) →
        Eval.Yields td env
          (.optionMatch (.prim (.builtin .filePathFileName) [] [.varRef "repoPath"])
            (.varRef "repoPath") "n" (.varRef "n")) (.string (p.posixFileName.getD p)) := by
      intro env henv
      cases hfn : p.posixFileName with
      | none =>
        have := Eval.Yields.filePathFileName (td := td) (Eval.Yields.varRef henv)
        rw [hfn] at this
        exact .optionMatch_none this (.varRef henv)
      | some nm =>
        have := Eval.Yields.filePathFileName (td := td) (Eval.Yields.varRef henv)
        rw [hfn] at this
        exact .optionMatch_some this (.varRef rfl)
    refine Eval.Yields.exists_let_P (fun w => w = .string (p.posixFileName.getD p)) _
      ⟨_, hname _ (by yields_lookup), rfl⟩ ?_
    rintro _ _ rfl
    -- The commits at the referenced indices: each covered commit, and only commits of the changeset.
    have hat : ∀ {k k' : Nat} {c c' m m' : String}, Value.int k = .int k' →
        arr[k]? = some (.tuple [.string c, .string m]) →
        arr[k']? = some (.tuple [.string c', .string m']) → c = c' ∧ m = m' := by
      intro k k' c c' m m' hkk h1 h2
      obtain rfl : k = k' := by simp at hkk; omega
      rw [h1] at h2
      simpa using h2
    refine Eval.Yields.exists_let_P (fun w => ∃ cs, w = .list cs ∧
      (∀ x ∈ cs, x.HasType td (.tuple [.struct "GitRevision", .string])) ∧
      (∀ (k : Nat) (c m : String), .int k ∈ rc :: rcs →
        arr[k]? = some (.tuple [.string c, .string m]) →
        Value.tuple [.struct "GitRevision" [("hash", .string c)], .string m] ∈ cs) ∧
      ∀ x ∈ cs, ∃ c ∈ commits, ∃ m : String,
        x = .tuple [.struct "GitRevision" [("hash", .string c)], .string m]) _
      (Eval.Yields.exists_listMap_rel_R (fun u x =>
          x.HasType td (.tuple [.struct "GitRevision", .string]) ∧
          ∃ (k : Nat) (c m : String), u = .int k ∧
            arr[k]? = some (.tuple [.string c, .string m]) ∧
            x = .tuple [.struct "GitRevision" [("hash", .string c)], .string m])
        (.structGet (.varRef (by yields_lookup)) rfl) .lam ?_
        (fun vs' hfwd hbwd => ⟨vs', rfl,
          fun x hx => by obtain ⟨_, _, hty, -⟩ := hbwd x hx; exact hty,
          fun k c m hk hm => by
            obtain ⟨x, hx, -, k', c', m', hk', hm', rfl⟩ := hfwd _ hk
            obtain ⟨rfl, rfl⟩ := hat hk' hm hm'
            exact hx,
          fun x hx => by
            obtain ⟨u, hu, -, k, c, m, rfl, hm, rfl⟩ := hbwd x hx
            obtain ⟨k', hk', -, c', hc', m', hm'⟩ := hrefs _ hu
            obtain ⟨rfl, rfl⟩ := hat hk' hm hm'
            exact ⟨c, hc', m, rfl⟩⟩)) ?_
    · intro u hu
      obtain ⟨k, rfl, hk, c, -, m, hm⟩ := hrefs u hu
      have hidx : Value.arrayIndex? arr (k : Int) = some (.tuple [.string c, .string m]) := by
        simpa [Value.arrayIndex?] using hm
      refine ⟨.cons "i" (.int _) .nil, _,
        .optionMatch_some (.arrayIndex (.structGet (.varRef (by yields_lookup)) rfl)
          (.varRef (by yields_lookup)) hidx)
          (.tupleNew (.cons (.structNew (.cons "hash" (.tupleGet (.varRef (by yields_lookup)) rfl)
            .nil)) (.cons (.tupleGet (.varRef (by yields_lookup)) rfl) .nil))),
        ?_, k, c, m, rfl, hm, rfl⟩
      refine .tuple rfl ?_
      intro q hq
      simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
        or_false] at hq
      rcases hq with rfl | rfl
      · exact gitRevision_hasType hDeclares.gitRevision
      · exact .string _
    rintro _ _ ⟨cs, rfl, hcs, hcsm, hcsin⟩
    refine ⟨_, .let_ (.structNew (.cons "name" (.varRef (by yields_lookup))
        (.cons "path" (.varRef (by yields_lookup))
          (.cons "baseRevision" (.structNew (.cons "hash" (.tupleGet (.varRef (by yields_lookup)) rfl)
            .nil)) (.cons "commits" (.varRef (by yields_lookup)) .nil)))))
      (.tupleNew (.cons (.listCons (.varRef (by yields_lookup)) (.tupleGet (.varRef (by yields_lookup)) rfl))
        (.cons (.tupleGet (.varRef (by yields_lookup)) rfl) .nil))), ⟨_, ws, rfl, ?_, hws⟩, ?_, ?_⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨repository_hasType hDeclares.repository hDeclares.gitRevision hcs,
          cs, by simp [Value.field?, List.lookup], hcsin⟩
      · exact hrs r hr
    · intro u' h c' hc'
      obtain ⟨rs0, ws0, heq, r0, hr0, hhas⟩ := h c' hc'
      simp only [Value.tuple.injEq, List.cons.injEq, Value.list.injEq, and_true] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact ⟨_, _, rfl, r0, List.mem_cons_of_mem _ hr0, hhas⟩
    · rintro c ⟨s, w, heq, refs0, arr0, hw, k, m, hk, hm⟩
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at heq
      obtain ⟨-, rfl⟩ := heq
      simp only [Value.struct.injEq, List.cons.injEq, Prod.mk.injEq, Value.list.injEq,
        Value.array.injEq, true_and, and_true] at hw
      obtain ⟨rfl, rfl⟩ := hw
      exact ⟨_, _, rfl, _, List.mem_cons_self, cs, by simp [Value.field?, List.lookup], _,
        hcsm k c m hk hm⟩
  rintro w4 _ ⟨⟨rs, ws2, hw4, hrs, -⟩, hG4⟩
  subst hw4
  refine Eval.Yields.exists_let_P (fun w => w = .list rs) _
    ⟨_, .tupleGet (.varRef (by yields_lookup)) rfl, rfl⟩ ?_
  rintro _ _ rfl
  refine Eval.Yields.exists_let_P (fun w => w = .list ws2) _
    ⟨_, .tupleGet (.varRef (by yields_lookup)) rfl, rfl⟩ ?_
  rintro _ _ rfl
  -- Success when nothing is missing on either side, failure otherwise.
  cases hb : (ws1.isEmpty && ws2.isEmpty)
  · refine Eval.Yields.exists_ite_false_P (by
      rw [← hb]
      exact .boolAnd (.equals (.varRef (by yields_lookup)) .listNil (beq?_nil _)) fun _ =>
        (.equals (.varRef (by yields_lookup)) .listNil (beq?_nil _))) ?_
    exact ⟨_, .exceptError (.structNew (.cons "commitsWithoutRepository" (.varRef (by yields_lookup))
      (.cons "repositoriesWithoutCommits" (.varRef (by yields_lookup)) .nil))),
      fun _ h => by simp at h⟩
  · refine Eval.Yields.exists_ite_true_P (by
      rw [← hb]
      exact .boolAnd (.equals (.varRef (by yields_lookup)) .listNil (beq?_nil _)) fun _ =>
        (.equals (.varRef (by yields_lookup)) .listNil (beq?_nil _))) ?_
    refine Eval.Yields.exists_exceptOk_P (Eval.Yields.exists_listSortOn_R
      (fun k => ∃ s : String, k = .string s) (.varRef (by yields_lookup)) .lam ?_
      (fun k k' ⟨a, ha⟩ ⟨b, hb⟩ => by subst ha hb; simp [Value.cmp?]) ?_)
    · intro r hr
      obtain ⟨w, hw, hwTy⟩ := Value.hasType_field (hrs r hr).1 hDeclares.repository
        (f := "name") (t := .string) rfl
      cases hwTy with
      | string s =>
        exact ⟨.cons "r" (hrs r hr).1 .nil, _, .structGet (.varRef (by yields_lookup)) hw, s, rfl⟩
    · intro vs' hperm rs' heq
      obtain rfl : vs' = rs' := by simpa using heq
      refine ⟨fun c hc => ?_, fun r hr => (hrs r (hperm.mem_iff.mp hr)).2⟩
      have hws1 : ws1 = [] := by
        simp only [Bool.and_eq_true, List.isEmpty_iff] at hb; exact hb.1
      obtain ⟨kvs, ws, heq1, hor⟩ := hcov1 (.string c) (List.mem_map_of_mem hc) c rfl
      simp only [Value.tuple.injEq, List.cons.injEq, Value.hashmap.injEq, Value.list.injEq,
        and_true] at heq1
      obtain ⟨rfl, rfl⟩ := heq1
      rcases hor with h | hcov
      · rw [hws1] at h; simp at h
      obtain ⟨s, ⟨w, hw⟩, hall⟩ := hcov2 c hcov
      obtain ⟨rs0, ws0, heq4, r, hr, hhas⟩ :=
        hG4 _ (List.mem_map.mpr ⟨(.string s, w), hw, rfl⟩) c ⟨s, w, rfl, hall w hw⟩
      simp only [Value.tuple.injEq, List.cons.injEq, Value.list.injEq, and_true] at heq4
      obtain ⟨rfl, rfl⟩ := heq4
      exact ⟨r, hperm.mem_iff.mpr hr, hhas⟩

/-- A call has a value: the body's `unreachable` is never reached, given `BaseRevisionExists`. -/
theorem assignCommitsToRepositoryHistories.apply_exists {td : TypeDecls} {gs : Globals}
    {historyIndex commitsInChange : Value}
    (hDeclares : Model.Declares td gs)
    (hHistory : historyIndex.HasType td
      (.list (.tuple [.string, .array (.tuple [.string, .string])])))
    (hCommits : commitsInChange.HasType td (.list .string))
    (hBase : BaseRevisionExists historyIndex commitsInChange) :
    ∃ v, assignCommitsToRepositoryHistories.Apply td gs [historyIndex, commitsInChange] v := by
  cases hCommits with
  | @list cvs _ hcvs =>
  obtain ⟨commits, rfl⟩ := strings_of_hasType (.list hcvs : (Value.list cvs).HasType td _)
  obtain ⟨v, h, -⟩ := apply_exists_covers hDeclares hHistory hBase
  exact ⟨v, h⟩

end
