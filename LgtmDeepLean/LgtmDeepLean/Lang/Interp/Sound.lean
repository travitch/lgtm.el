module

public import LgtmDeepLean.Lang.Interp

/-! # Soundness of the interpreter

A value `Expression.interp` answers with is one `Eval` relates the expression to, and likewise for
calls.  Together with `Eval.unique` this makes the interpreter *the* semantics wherever it answers. -/

/-! ## The type checker -/

mutual

public theorem Value.hasTypeB_sound {td : TypeDecls} :
    ∀ (v : Value) (t : Ty), Value.hasTypeB td v t = true → v.HasType td t
  | .bool _, .bool, _ => .bool _
  | .int _, .int, _ => .int _
  | .string _, .string, _ => .string _
  | .list vs, .list t, h => .list (Value.hasTypeAllB_sound vs t (by simpa [Value.hasTypeB] using h))
  | .array ⟨vs⟩, .array t, h =>
    .array (Value.hasTypeAllB_sound vs t (by simpa [Value.hasTypeB] using h))
  | .hashmap kvs, .hashmap kt vt, h => by
    obtain ⟨h1, h2⟩ := Value.hasTypeKVB_sound kvs kt vt (by simpa [Value.hasTypeB] using h)
    exact .hashmap h1 h2
  | .tuple vs, .tuple ts, h => by
    obtain ⟨h1, h2⟩ := Value.hasTypeZipB_sound vs ts (by simpa [Value.hasTypeB] using h)
    exact .tuple h1 h2
  | .option none, .option _, _ => .optionNone
  | .option (some v), .option t, h =>
    .optionSome (Value.hasTypeB_sound v t (by simpa [Value.hasTypeB] using h))
  | .except (.ok v), .except _ t, h =>
    .exceptOk (Value.hasTypeB_sound v t (by simpa [Value.hasTypeB] using h))
  | .except (.error v), .except e _, h =>
    .exceptError (Value.hasTypeB_sound v e (by simpa [Value.hasTypeB] using h))
  | .closure cb cg ps body, .fn ts r, h => by
    simp only [Value.hasTypeB] at h
    split at h
    · next cctx hg hb =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, hinf⟩ := h
      obtain ⟨hdom, hty⟩ := Value.typeOfBindings?_sound cb cctx hb
      exact .closure (Globals.wellTyped_of_check hg) (fun x hx => by rwa [← hdom x])
        (fun x hx => by rwa [hdom x]) hty hinf
    · simp at h
  | .struct n fvs, .struct m, h => by
    simp only [Value.hasTypeB, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    split at h
    · next sd hsd =>
      simp only [Bool.and_eq_true, List.isPerm_iff] at h
      exact .struct hsd h.1 (Value.hasTypeFieldsB_sound fvs sd.fields h.2)
    · simp at h
  | .ind n c vs, .ind m, h => by
    simp only [Value.hasTypeB, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    split at h
    · next d hd =>
      split at h
      · next ts hts =>
        obtain ⟨h1, h2⟩ := Value.hasTypeZipB_sound vs ts h
        exact .ind hd hts h1 h2
      · simp at h
    · simp at h
  | .bool _, .int, h | .bool _, .string, h | .bool _, .option _, h | .bool _, .except _ _, h
  | .bool _, .list _, h | .bool _, .hashmap _ _, h | .bool _, .tuple _, h | .bool _, .fn _ _, h
  | .bool _, .struct _, h | .bool _, .ind _, h | .bool _, .array _, h => by
    simp [Value.hasTypeB] at h
  | .int _, .bool, h | .int _, .string, h | .int _, .option _, h | .int _, .except _ _, h
  | .int _, .list _, h | .int _, .hashmap _ _, h | .int _, .tuple _, h | .int _, .fn _ _, h
  | .int _, .struct _, h | .int _, .ind _, h | .int _, .array _, h => by
    simp [Value.hasTypeB] at h
  | .string _, .bool, h | .string _, .int, h | .string _, .option _, h
  | .string _, .except _ _, h | .string _, .list _, h | .string _, .hashmap _ _, h
  | .string _, .tuple _, h | .string _, .fn _ _, h | .string _, .struct _, h
  | .string _, .ind _, h | .string _, .array _, h => by simp [Value.hasTypeB] at h
  | .option o, .bool, h | .option o, .int, h | .option o, .string, h
  | .option o, .except _ _, h | .option o, .list _, h | .option o, .hashmap _ _, h
  | .option o, .tuple _, h | .option o, .fn _ _, h | .option o, .struct _, h
  | .option o, .ind _, h | .option o, .array _, h => by cases o <;> simp [Value.hasTypeB] at h
  | .except r, .bool, h | .except r, .int, h | .except r, .string, h
  | .except r, .option _, h | .except r, .list _, h | .except r, .hashmap _ _, h
  | .except r, .tuple _, h | .except r, .fn _ _, h | .except r, .struct _, h
  | .except r, .ind _, h | .except r, .array _, h => by cases r <;> simp [Value.hasTypeB] at h
  | .list _, .bool, h | .list _, .int, h | .list _, .string, h | .list _, .option _, h
  | .list _, .except _ _, h | .list _, .hashmap _ _, h | .list _, .tuple _, h
  | .list _, .fn _ _, h | .list _, .struct _, h | .list _, .ind _, h | .list _, .array _, h => by
    simp [Value.hasTypeB] at h
  | .array _, .bool, h | .array _, .int, h | .array _, .string, h | .array _, .option _, h
  | .array _, .except _ _, h | .array _, .hashmap _ _, h | .array _, .tuple _, h
  | .array _, .fn _ _, h | .array _, .struct _, h | .array _, .ind _, h | .array _, .list _, h => by
    simp [Value.hasTypeB] at h
  | .hashmap _, .bool, h | .hashmap _, .int, h | .hashmap _, .string, h
  | .hashmap _, .option _, h | .hashmap _, .except _ _, h | .hashmap _, .list _, h
  | .hashmap _, .tuple _, h | .hashmap _, .fn _ _, h | .hashmap _, .struct _, h
  | .hashmap _, .ind _, h | .hashmap _, .array _, h => by simp [Value.hasTypeB] at h
  | .tuple _, .bool, h | .tuple _, .int, h | .tuple _, .string, h | .tuple _, .option _, h
  | .tuple _, .except _ _, h | .tuple _, .list _, h | .tuple _, .hashmap _ _, h
  | .tuple _, .fn _ _, h | .tuple _, .struct _, h | .tuple _, .ind _, h | .tuple _, .array _, h => by
    simp [Value.hasTypeB] at h
  | .closure .., .bool, h | .closure .., .int, h | .closure .., .string, h
  | .closure .., .option _, h | .closure .., .except _ _, h | .closure .., .list _, h
  | .closure .., .hashmap _ _, h | .closure .., .tuple _, h | .closure .., .struct _, h
  | .closure .., .ind _, h | .closure .., .array _, h => by simp [Value.hasTypeB] at h
  | .struct .., .bool, h | .struct .., .int, h | .struct .., .string, h
  | .struct .., .option _, h | .struct .., .except _ _, h | .struct .., .list _, h
  | .struct .., .hashmap _ _, h | .struct .., .tuple _, h | .struct .., .fn _ _, h
  | .struct .., .ind _, h | .struct .., .array _, h => by simp [Value.hasTypeB] at h
  | .ind .., .bool, h | .ind .., .int, h | .ind .., .string, h | .ind .., .option _, h
  | .ind .., .except _ _, h | .ind .., .list _, h | .ind .., .hashmap _ _, h
  | .ind .., .tuple _, h | .ind .., .fn _ _, h | .ind .., .struct _, h | .ind .., .array _, h => by
    simp [Value.hasTypeB] at h

public theorem Value.hasTypeAllB_sound {td : TypeDecls} :
    ∀ (vs : List Value) (t : Ty), Value.hasTypeAllB td vs t = true → ∀ v ∈ vs, v.HasType td t
  | [], _, _ => by simp
  | v :: vs, t, h => by
    simp only [Value.hasTypeAllB, Bool.and_eq_true] at h
    intro w hw
    rcases List.mem_cons.mp hw with hw | hw
    · rw [hw]; exact Value.hasTypeB_sound v t h.1
    · exact Value.hasTypeAllB_sound vs t h.2 w hw

public theorem Value.hasTypeZipB_sound {td : TypeDecls} :
    ∀ (vs : List Value) (ts : List Ty), Value.hasTypeZipB td vs ts = true →
      vs.length = ts.length ∧ ∀ p ∈ vs.zip ts, p.1.HasType td p.2
  | [], [], _ => by simp
  | v :: vs, t :: ts, h => by
    simp only [Value.hasTypeZipB, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := Value.hasTypeZipB_sound vs ts h.2
    refine ⟨by simp [h1], fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · exact Value.hasTypeB_sound v t h.1
    · exact h2 p hp
  | [], _ :: _, h | _ :: _, [], h => by simp [Value.hasTypeZipB] at h

public theorem Value.hasTypeKVB_sound {td : TypeDecls} :
    ∀ (kvs : List (Value × Value)) (kt vt : Ty), Value.hasTypeKVB td kvs kt vt = true →
      (∀ p ∈ kvs, p.1.HasType td kt) ∧ (∀ p ∈ kvs, p.2.HasType td vt)
  | [], _, _, _ => by simp
  | (k, v) :: kvs, kt, vt, h => by
    simp only [Value.hasTypeKVB, Bool.and_eq_true] at h
    obtain ⟨⟨hk, hv⟩, hrest⟩ := h
    obtain ⟨h1, h2⟩ := Value.hasTypeKVB_sound kvs kt vt hrest
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩ <;> rcases List.mem_cons.mp hp with rfl | hp
    · exact Value.hasTypeB_sound k kt hk
    · exact h1 p hp
    · exact Value.hasTypeB_sound v vt hv
    · exact h2 p hp

public theorem Value.hasTypeFieldsB_sound {td : TypeDecls} :
    ∀ (fvs : List (String × Value)) (fts : List (FieldName × Ty)),
      Value.hasTypeFieldsB td fvs fts = true →
      ∀ f t v, fts.lookup f = some t → fvs.lookup f = some v → v.HasType td t
  | [], _, _ => by simp
  | (g, w) :: fvs, fts, h => by
    simp only [Value.hasTypeFieldsB, Bool.and_eq_true] at h
    obtain ⟨hw, hrest⟩ := h
    intro f t v hf hv
    simp only [List.lookup_cons] at hv
    split at hv
    · next heq =>
      have hfg : f = g := by simpa using heq
      rw [hfg] at hf
      rw [hf] at hw
      rw [← Option.some.inj hv]
      exact Value.hasTypeB_sound w t hw
    · exact Value.hasTypeFieldsB_sound fvs fts hrest f t v hf hv

public theorem Value.typeOf?_sound {td : TypeDecls} :
    ∀ (v : Value) (t : Ty), Value.typeOf? td v = some t → v.HasType td t
  | .bool _, t, h => by simp only [Value.typeOf?, Option.some.injEq] at h; subst h; exact .bool _
  | .int _, t, h => by simp only [Value.typeOf?, Option.some.injEq] at h; subst h; exact .int _
  | .string _, t, h => by
    simp only [Value.typeOf?, Option.some.injEq] at h; subst h; exact .string _
  | .list [], t, h => by simp [Value.typeOf?] at h
  | .list (v :: vs), t, h => by
    simp only [Value.typeOf?] at h
    split at h
    · next u hu =>
      split at h
      · next hall =>
        obtain rfl := (Option.some.inj h).symm
        refine .list fun w hw => ?_
        rcases List.mem_cons.mp hw with hw | hw
        · rw [hw]; exact Value.typeOf?_sound v u hu
        · exact Value.hasTypeAllB_sound vs u hall w hw
      · simp at h
    · simp at h
  | .array ⟨[]⟩, t, h => by simp [Value.typeOf?] at h
  | .array ⟨v :: vs⟩, t, h => by
    simp only [Value.typeOf?] at h
    split at h
    · next u hu =>
      split at h
      · next hall =>
        obtain rfl := (Option.some.inj h).symm
        refine .array fun w hw => ?_
        rcases List.mem_cons.mp hw with hw | hw
        · rw [hw]; exact Value.typeOf?_sound v u hu
        · exact Value.hasTypeAllB_sound vs u hall w hw
      · simp at h
    · simp at h
  | .hashmap [], t, h => by simp [Value.typeOf?] at h
  | .hashmap ((k, v) :: kvs), t, h => by
    simp only [Value.typeOf?] at h
    split at h
    · next kt vt hk hv =>
      split at h
      · next hall =>
        obtain rfl := (Option.some.inj h).symm
        obtain ⟨h1, h2⟩ := Value.hasTypeKVB_sound kvs kt vt hall
        refine .hashmap (fun p hp => ?_) (fun p hp => ?_) <;> rcases List.mem_cons.mp hp with rfl | hp
        · exact Value.typeOf?_sound _ kt hk
        · exact h1 p hp
        · exact Value.typeOf?_sound _ vt hv
        · exact h2 p hp
      · simp at h
    · simp at h
  | .tuple vs, t, h => by
    simp only [Value.typeOf?, Option.map_eq_some_iff] at h
    obtain ⟨ts, hts, rfl⟩ := h
    obtain ⟨h1, h2⟩ := Value.typeOfList?_sound vs ts hts
    exact .tuple h1 h2
  | .option none, t, h => by simp [Value.typeOf?] at h
  | .option (some v), t, h => by
    simp only [Value.typeOf?, Option.map_eq_some_iff] at h
    obtain ⟨u, hu, rfl⟩ := h
    exact .optionSome (Value.typeOf?_sound v u hu)
  | .except _, t, h => by simp [Value.typeOf?] at h
  | .closure cb cg ps body, t, h => by
    simp only [Value.typeOf?] at h
    split at h
    · next cctx hg hb =>
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨r, hinf, rfl⟩ := h
      obtain ⟨hdom, hty⟩ := Value.typeOfBindings?_sound cb cctx hb
      exact .closure (Globals.wellTyped_of_check hg) (fun x hx => by rwa [← hdom x])
        (fun x hx => by rwa [hdom x]) hty hinf
    · simp at h
  | .struct n fvs, t, h => by
    simp only [Value.typeOf?] at h
    split at h
    · next sd hsd =>
      split at h
      · next hc =>
        obtain rfl := (Option.some.inj h).symm
        simp only [Bool.and_eq_true, List.isPerm_iff] at hc
        exact .struct hsd hc.1 (Value.hasTypeFieldsB_sound fvs sd.fields hc.2)
      · simp at h
    · simp at h
  | .ind n c vs, t, h => by
    simp only [Value.typeOf?] at h
    split at h
    · next d hd =>
      split at h
      · next ts hts =>
        split at h
        · next hz =>
          obtain rfl := (Option.some.inj h).symm
          obtain ⟨h1, h2⟩ := Value.hasTypeZipB_sound vs ts hz
          exact .ind hd hts h1 h2
        · simp at h
      · simp at h
    · simp at h

public theorem Value.typeOfList?_sound {td : TypeDecls} :
    ∀ (vs : List Value) (ts : List Ty), Value.typeOfList? td vs = some ts →
      vs.length = ts.length ∧ ∀ p ∈ vs.zip ts, p.1.HasType td p.2
  | [], ts, h => by
    simp only [Value.typeOfList?, Option.some.injEq] at h; subst h; simp
  | v :: vs, ts, h => by
    simp only [Value.typeOfList?] at h
    split at h
    · next t ts' ht hts =>
      obtain rfl := (Option.some.inj h).symm
      obtain ⟨h1, h2⟩ := Value.typeOfList?_sound vs ts' hts
      refine ⟨by simp [h1], fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hp
      · exact Value.typeOf?_sound v t ht
      · exact h2 p hp
    · simp at h

public theorem Value.typeOfBindings?_sound {td : TypeDecls} :
    ∀ (cb : List (String × Value)) (cctx : Context), Value.typeOfBindings? td cb = some cctx →
      (∀ x, (cctx.lookup x).isSome = (cb.lookup x).isSome) ∧
        ∀ x t v, cctx.lookup x = some t → cb.lookup x = some v → v.HasType td t
  | [], cctx, h => by
    simp only [Value.typeOfBindings?, Option.some.injEq] at h; subst h; simp
  | (y, w) :: cb, cctx, h => by
    simp only [Value.typeOfBindings?] at h
    split at h
    · next t cctx' ht hb =>
      obtain rfl := (Option.some.inj h).symm
      obtain ⟨hdom, hty⟩ := Value.typeOfBindings?_sound cb cctx' hb
      refine ⟨fun x => ?_, fun x t' v hx hv => ?_⟩
      · simp only [List.lookup_cons]
        split <;> simp_all
      · simp only [List.lookup_cons] at hx hv
        by_cases hxy : x == y
        · simp only [hxy, Option.some.injEq] at hx hv
          rw [← hx, ← hv]
          exact Value.typeOf?_sound w t ht
        · simp only [hxy] at hx hv
          exact hty x t' v hx hv
    · simp at h

end

public theorem ArgsHaveType.of_check {td : TypeDecls} :
    ∀ {ps : Context} {vs : List Value}, ArgsHaveType.check td ps vs = true → ArgsHaveType td ps vs
  | [], [], _ => .nil
  | (x, t) :: ps, v :: vs, h => by
    simp only [ArgsHaveType.check, Bool.and_eq_true] at h
    exact .cons x (Value.hasTypeB_sound v t h.1) (ArgsHaveType.of_check h.2)
  | [], _ :: _, h | _ :: _, [], h => by simp [ArgsHaveType.check] at h

/-! ## The helpers -/

namespace Interp

@[simp] theorem bind_eq_ok {α β : Type} {x : M α} {f : α → M β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

@[simp] theorem pure_eq_ok {α : Type} {a b : α} : (pure a : M α) = .ok b ↔ a = b := by
  simp [pure, Except.pure]

@[simp] theorem throw_eq_ok {α : Type} {e : Abort} {b : α} : (throw e : M α) = .ok b ↔ False := by
  simp [throw, throwThe, MonadExceptOf.throw]

theorem mapM_ok {α β : Type} {f : α → M β} :
    ∀ {as : List α} {bs : List β}, mapM f as = .ok bs →
      as.length = bs.length ∧ ∀ p ∈ as.zip bs, f p.1 = .ok p.2
  | [], bs, h => by simp only [mapM, pure_eq_ok] at h; subst h; simp
  | a :: as, bs, h => by
    simp only [mapM, bind_eq_ok, pure_eq_ok] at h
    obtain ⟨b, hb, bs', hbs, rfl⟩ := h
    obtain ⟨h1, h2⟩ := mapM_ok hbs
    refine ⟨by simp [h1], fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hb
    · exact h2 p hp

theorem mapM_ok_mem {α β : Type} {f : α → M β} :
    ∀ {as : List α} {bs : List β}, mapM f as = .ok bs → ∀ a ∈ as, ∃ b, f a = .ok b
  | [], _, _ => by simp
  | a :: as, bs, h => by
    simp only [mapM, bind_eq_ok, pure_eq_ok] at h
    obtain ⟨b, hb, bs', hbs, rfl⟩ := h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨b, hb⟩
    · exact mapM_ok_mem hbs x hx

theorem mapSnd_ok {α β γ : Type} {f : α × β → M γ} :
    ∀ {ps : List (α × β)} {qs : List (α × γ)}, mapSnd f ps = .ok qs →
      ps.map Prod.fst = qs.map Prod.fst ∧ ∀ p ∈ ps.zip qs, f p.1 = .ok p.2.2
  | [], qs, h => by simp only [mapSnd, pure_eq_ok] at h; subst h; simp
  | p :: ps, qs, h => by
    simp only [mapSnd, bind_eq_ok, pure_eq_ok] at h
    obtain ⟨c, hc, cs, hcs, rfl⟩ := h
    obtain ⟨h1, h2⟩ := mapSnd_ok hcs
    refine ⟨by simp [h1], fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hc
    · exact h2 q hq

/-- `f` as a Lean predicate, read as `false` where it did not answer. -/
def predOf {α : Type} (f : α → M Bool) (a : α) : Bool :=
  match f a with
  | .ok b => b
  | .error _ => false

theorem filterM_ok {α : Type} {f : α → M Bool} :
    ∀ {as r : List α}, filterM f as = .ok r →
      (∀ a ∈ as, f a = .ok (predOf f a)) ∧ r = as.filter (predOf f)
  | [], r, h => by simp only [filterM, pure_eq_ok] at h; subst h; simp
  | a :: as, r, h => by
    simp only [filterM, bind_eq_ok, pure_eq_ok] at h
    obtain ⟨b, hb, r', hr', rfl⟩ := h
    obtain ⟨h1, rfl⟩ := filterM_ok hr'
    have hp : predOf f a = b := by simp [predOf, hb]
    refine ⟨fun x hx => ?_, ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · rw [hp]; exact hb
      · exact h1 x hx
    · cases b <;> simp [hp]

theorem findIdxM_none {α : Type} {f : α → M Bool} :
    ∀ {as : List α}, findIdxM f as = .ok none → ∀ a ∈ as, f a = .ok false
  | [], _ => by simp
  | a :: as, h => by
    simp only [findIdxM, bind_eq_ok] at h
    obtain ⟨b, hb, h⟩ := h
    cases b with
    | true => simp at h
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, bind_eq_ok, pure_eq_ok, Option.map_eq_none_iff] at h
      obtain ⟨r, hr, rfl⟩ := h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hb
      · exact findIdxM_none hr x hx

theorem findIdxM_some {α : Type} {f : α → M Bool} :
    ∀ {as : List α} {i : Nat}, findIdxM f as = .ok (some i) →
      ∃ pre w post, as = pre ++ w :: post ∧ (∀ u ∈ pre, f u = .ok false) ∧ f w = .ok true ∧
        i = pre.length
  | [], _, h => by simp [findIdxM] at h
  | a :: as, i, h => by
    simp only [findIdxM, bind_eq_ok] at h
    obtain ⟨b, hb, h⟩ := h
    cases b with
    | true =>
      simp only [↓reduceIte, pure_eq_ok, Option.some.injEq] at h
      exact ⟨[], a, as, by simp, by simp, hb, by simp [h]⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, bind_eq_ok, pure_eq_ok,
        Option.map_eq_some_iff] at h
      obtain ⟨r, hr, j, rfl, rfl⟩ := h
      obtain ⟨pre, w, post, rfl, hpre, hw, rfl⟩ := findIdxM_some hr
      refine ⟨a :: pre, w, post, by simp, fun u hu => ?_, hw, by simp⟩
      rcases List.mem_cons.mp hu with rfl | hu
      · exact hb
      · exact hpre u hu

theorem foldlM_ok {α β : Type} {f : α → β → M α} :
    ∀ {a : α} {xs : List β} {r : α}, foldlM f a xs = .ok r →
      ∃ accs, xs.length = accs.length ∧ (∀ p ∈ List.foldSteps a xs accs, f p.1.1 p.1.2 = .ok p.2) ∧
        accs.getLastD a = r
  | a, [], r, h => by
    simp only [foldlM, pure_eq_ok] at h
    exact ⟨[], rfl, by simp, h⟩
  | a, x :: xs, r, h => by
    simp only [foldlM, bind_eq_ok] at h
    obtain ⟨b, hb, h⟩ := h
    obtain ⟨accs, hlen, hall, hr⟩ := foldlM_ok h
    refine ⟨b :: accs, by simp [hlen], fun p hp => ?_, by rw [List.getLastD_cons]; exact hr⟩
    rcases List.mem_cons.mp (List.foldSteps_cons_cons ▸ hp) with rfl | hp
    · exact hb
    · exact hall p hp

section
variable {ev : Env → Expression → M Value} {td : TypeDecls}

theorem call_ok (hev : ∀ env e v, ev env e = .ok v → Eval td env e v) {cb : Bindings}
    {cg : Globals} {ps : Context} {body : Expression} {args : List Value} {v : Value}
    (h : call ev td cb cg ps body args = .ok v) :
    ArgsHaveType td ps args ∧ Eval td (Env.extend ⟨cb, cg⟩ ps args) body v := by
  simp only [call] at h
  split at h
  · next hc => exact ⟨ArgsHaveType.of_check hc, hev _ _ _ h⟩
  · simp at h

theorem callBool_ok (hev : ∀ env e v, ev env e = .ok v → Eval td env e v) {cb : Bindings}
    {cg : Globals} {ps : Context} {body : Expression} {args : List Value} {b : Bool}
    (h : callBool ev td cb cg ps body args = .ok b) :
    ArgsHaveType td ps args ∧ Eval td (Env.extend ⟨cb, cg⟩ ps args) body (.bool b) := by
  simp only [callBool, bind_eq_ok] at h
  obtain ⟨w, hw, h⟩ := h
  split at h
  · simp only [pure_eq_ok] at h
    subst h
    exact call_ok hev hw
  · simp at h

end

end Interp

/-! ## The interpreter -/

open Interp in
public theorem Expression.run_sound :
    ∀ {fuel : Nat} {td : TypeDecls} {env : Env} {e : Expression} {v : Value},
      e.run fuel td env = .ok v → Eval td env e v := by
  intro fuel
  induction fuel with
  | zero => intro td env e v h; simp [Expression.run] at h
  | succ fuel ih =>
  intro td env e v h
  have hev : ∀ env e v, Expression.run fuel td env e = .ok v → Eval td env e v :=
    fun _ _ _ h => ih h
  cases e with
  | lam ps body =>
    simp only [Expression.run, pure_eq_ok] at h; subst h; exact .ELam ps body
  | app f args =>
    simp only [Expression.run, bind_eq_ok] at h
    obtain ⟨fv, hf, h⟩ := h
    split at h
    · obtain ⟨vs, hvs, h⟩ := bind_eq_ok.mp h
      obtain ⟨hlen, hargs⟩ := mapM_ok hvs
      obtain ⟨hat, hbody⟩ := call_ok hev h
      exact .EApp f args (ih hf) hlen (fun p hp => ih (hargs p hp)) hat hbody
    · simp at h
  | boolLit b => simp only [Expression.run, pure_eq_ok] at h; subst h; exact .EBoolLit b
  | ite c thn els =>
    simp only [Expression.run, bind_eq_ok] at h
    obtain ⟨cv, hc, h⟩ := h
    split at h
    · next b =>
      cases b
      · exact .EIteFalse c thn els (ih hc) (ih h)
      · exact .EIteTrue c thn els (ih hc) (ih h)
    · simp at h
  | boolAnd l r =>
    simp only [Expression.run, bind_eq_ok] at h
    obtain ⟨lv, hl, h⟩ := h
    split at h
    · next b =>
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, pure_eq_ok] at h
        subst h; exact .EBoolAndFalse l r (ih hl)
      · simp only [↓reduceIte, bind_eq_ok] at h
        obtain ⟨rv, hr, h⟩ := h
        split at h
        · simp only [pure_eq_ok] at h; subst h; exact .EBoolAndTrue l r (ih hl) (ih hr)
        · simp at h
    · simp at h
  | boolOr l r =>
    simp only [Expression.run, bind_eq_ok] at h
    obtain ⟨lv, hl, h⟩ := h
    split at h
    · next b =>
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, bind_eq_ok] at h
        obtain ⟨rv, hr, h⟩ := h
        split at h
        · simp only [pure_eq_ok] at h; subst h; exact .EBoolOrFalse l r (ih hl) (ih hr)
        · simp at h
      · simp only [↓reduceIte, pure_eq_ok] at h
        subst h; exact .EBoolOrTrue l r (ih hl)
    · simp at h
  | boolNot e =>
    simp only [Expression.run, bind_eq_ok] at h
    obtain ⟨w, he, h⟩ := h
    split at h
    · simp only [pure_eq_ok] at h; subst h; exact .EBoolNot e (ih he)
    · simp at h
  | equals l r =>
    simp only [Expression.run, bind_eq_ok] at h
    obtain ⟨v₁, h₁, v₂, h₂, h⟩ := h
    split at h
    · next b hb => simp only [pure_eq_ok] at h; subst h; exact .EEquals l r (ih h₁) (ih h₂) hb
    · simp at h
  | lt l r =>
    simp only [Expression.run, bind_eq_ok] at h
    obtain ⟨v₁, h₁, v₂, h₂, h⟩ := h
    split at h
    · next b hb => simp only [pure_eq_ok] at h; subst h; exact .ELt l r (ih h₁) (ih h₂) hb
    · simp at h
  | le l r =>
    simp only [Expression.run, bind_eq_ok] at h
    obtain ⟨v₁, h₁, v₂, h₂, h⟩ := h
    split at h
    · next b hb => simp only [pure_eq_ok] at h; subst h; exact .ELe l r (ih h₁) (ih h₂) hb
    · simp at h
  | let_ x e body =>
    simp only [Expression.run, bind_eq_ok] at h
    obtain ⟨v₁, h₁, h⟩ := h
    exact .ELet x e body (ih h₁) (ih h)
  | varRef x =>
    simp only [Expression.run] at h
    split at h
    · next w hw => simp only [pure_eq_ok] at h; subst h; exact .EVarRef x hw
    · simp at h
  | stringLength e =>
    simp only [Expression.run, bind_eq_ok] at h
    obtain ⟨w, he, h⟩ := h
    split at h
    · simp only [pure_eq_ok] at h; subst h; exact .EStringLength e (ih he)
    · simp at h
  | filePathFileName e =>
    simp only [Expression.run, bind_eq_ok] at h
    obtain ⟨w, he, h⟩ := h
    split at h
    · simp only [pure_eq_ok] at h; subst h; exact .EFilePathFileName e (ih he)
    · simp at h
  | structNew name fes =>
    simp only [Expression.run, bind_eq_ok, pure_eq_ok] at h
    obtain ⟨fvs, hfvs, rfl⟩ := h
    obtain ⟨h1, h2⟩ := mapSnd_ok hfvs
    exact .EStructNew name fes h1 (fun p hp => ih (h2 p hp))
  | structGet e f =>
    simp only [Expression.run, bind_eq_ok] at h
    obtain ⟨w, he, h⟩ := h
    split at h
    · split at h
      · next u hu => simp only [pure_eq_ok] at h; subst h; exact .EStructGet e f (ih he) hu
      · simp at h
    · simp at h
  | structUpdate e fes =>
    simp only [Expression.run, bind_eq_ok] at h
    obtain ⟨w, he, h⟩ := h
    split at h
    · simp only [bind_eq_ok, pure_eq_ok] at h
      obtain ⟨us, hus, rfl⟩ := h
      obtain ⟨h1, h2⟩ := mapSnd_ok hus
      exact .EStructUpdate e fes (ih he) h1 (fun p hp => ih (h2 p hp))
    · simp at h
  | indNew name c args =>
    simp only [Expression.run, bind_eq_ok, pure_eq_ok] at h
    obtain ⟨vs, hvs, rfl⟩ := h
    obtain ⟨h1, h2⟩ := mapM_ok hvs
    exact .EIndNew name c args h1 (fun p hp => ih (h2 p hp))
  | indMatch scrut alts =>
    simp only [Expression.run, bind_eq_ok] at h
    obtain ⟨w, hs, h⟩ := h
    split at h
    · split at h
      · next xs body halt => exact .EIndMatch scrut alts (ih hs) halt (ih h)
      · simp at h
    · simp at h
  | intLit i => simp only [Expression.run, pure_eq_ok] at h; subst h; exact .EIntLit i
  | plus e₁ e₂ =>
    simp only [Expression.run, bind_eq_ok] at h
    obtain ⟨w₁, h₁, h⟩ := h
    split at h
    · obtain ⟨w₂, h₂, h⟩ := bind_eq_ok.mp h
      split at h
      · simp only [pure_eq_ok] at h; subst h; exact .EPlus e₁ e₂ (ih h₁) (ih h₂)
      · simp at h
    · simp at h
  | minus e₁ e₂ =>
    simp only [Expression.run, bind_eq_ok] at h
    obtain ⟨w₁, h₁, h⟩ := h
    split at h
    · obtain ⟨w₂, h₂, h⟩ := bind_eq_ok.mp h
      split at h
      · simp only [pure_eq_ok] at h; subst h; exact .EMinus e₁ e₂ (ih h₁) (ih h₂)
      · simp at h
    · simp at h
  | min e₁ e₂ =>
    simp only [Expression.run, bind_eq_ok] at h
    obtain ⟨w₁, h₁, h⟩ := h
    split at h
    · obtain ⟨w₂, h₂, h⟩ := bind_eq_ok.mp h
      split at h
      · simp only [pure_eq_ok] at h; subst h; exact .EMin e₁ e₂ (ih h₁) (ih h₂)
      · simp at h
    · simp at h
  | max e₁ e₂ =>
    simp only [Expression.run, bind_eq_ok] at h
    obtain ⟨w₁, h₁, h⟩ := h
    split at h
    · obtain ⟨w₂, h₂, h⟩ := bind_eq_ok.mp h
      split at h
      · simp only [pure_eq_ok] at h; subst h; exact .EMax e₁ e₂ (ih h₁) (ih h₂)
      · simp at h
    · simp at h
  | stringLit s => simp only [Expression.run, pure_eq_ok] at h; subst h; exact .EStringLit s
  | optionNone ty => simp only [Expression.run, pure_eq_ok] at h; subst h; exact .ENone ty
  | optionSome e =>
    simp only [Expression.run, bind_eq_ok, pure_eq_ok] at h
    obtain ⟨w, he, rfl⟩ := h
    exact .ESome e (ih he)
  | optionMatch scrut nbody x sbody =>
    simp only [Expression.run, bind_eq_ok] at h
    obtain ⟨w, hs, h⟩ := h
    split at h
    · split at h
      · exact .EOptionMatchNone scrut nbody x sbody (ih hs) (ih h)
      · exact .EOptionMatchSome scrut nbody x sbody (ih hs) (ih h)
    · simp at h
  | exceptOk ty e =>
    simp only [Expression.run, bind_eq_ok, pure_eq_ok] at h
    obtain ⟨w, he, rfl⟩ := h
    exact .EOk ty e (ih he)
  | exceptError ty e =>
    simp only [Expression.run, bind_eq_ok, pure_eq_ok] at h
    obtain ⟨w, he, rfl⟩ := h
    exact .EError ty e (ih he)
  | exceptMatch scrut x ebody y obody =>
    simp only [Expression.run, bind_eq_ok] at h
    obtain ⟨w, hs, h⟩ := h
    split at h
    · split at h
      · exact .EExceptMatchError scrut x ebody y obody (ih hs) (ih h)
      · exact .EExceptMatchOk scrut x ebody y obody (ih hs) (ih h)
    · simp at h
  | lnil ty => simp only [Expression.run, pure_eq_ok] at h; subst h; exact .ENil ty
  | lcons e₁ e₂ =>
    simp only [Expression.run, bind_eq_ok] at h
    obtain ⟨w₁, h₁, w₂, h₂, h⟩ := h
    split at h
    · simp only [pure_eq_ok] at h; subst h; exact .ECons e₁ e₂ (ih h₁) (ih h₂)
    · simp at h
  | listMatch scrut nbody hd tl cbody =>
    simp only [Expression.run, bind_eq_ok] at h
    obtain ⟨w, hs, h⟩ := h
    split at h
    · split at h
      · exact .EListMatchNil scrut nbody hd tl cbody (ih hs) (ih h)
      · exact .EListMatchCons scrut nbody hd tl cbody (ih hs) (ih h)
    · simp at h
  | listIndex l i =>
    simp only [Expression.run, bind_eq_ok] at h
    obtain ⟨w₁, h₁, h⟩ := h
    split at h
    · obtain ⟨w₂, h₂, h⟩ := bind_eq_ok.mp h
      split at h
      · simp only [pure_eq_ok] at h; subst h; exact .EListIndex l i (ih h₁) (ih h₂)
      · simp at h
    · simp at h
  | listFilter e f =>
    simp only [Expression.run, bind_eq_ok] at h
    obtain ⟨w₁, h₁, h⟩ := h
    split at h
    · obtain ⟨w₂, h₂, h⟩ := bind_eq_ok.mp h
      split at h
      · simp only [bind_eq_ok, pure_eq_ok] at h
        obtain ⟨r, hr, rfl⟩ := h
        obtain ⟨hall, rfl⟩ := filterM_ok hr
        exact .EListFilter e f (ih h₁) (ih h₂) (fun u hu => (callBool_ok hev (hall u hu)).1)
          (fun u hu => (callBool_ok hev (hall u hu)).2)
      · simp at h
    · simp at h
  | listMap e f =>
    simp only [Expression.run, bind_eq_ok] at h
    obtain ⟨w₁, h₁, h⟩ := h
    split at h
    · obtain ⟨w₂, h₂, h⟩ := bind_eq_ok.mp h
      split at h
      · simp only [bind_eq_ok, pure_eq_ok] at h
        obtain ⟨vs', hvs', rfl⟩ := h
        obtain ⟨hlen, hall⟩ := mapM_ok hvs'
        exact .EListMap e f (ih h₁) (ih h₂) hlen (fun p hp => (call_ok hev (hall p hp)).1)
          (fun p hp => (call_ok hev (hall p hp)).2)
      · simp at h
    · simp at h
  | listFlatMap e f =>
    simp only [Expression.run, bind_eq_ok] at h
    obtain ⟨w₁, h₁, h⟩ := h
    split at h
    · next vs =>
      obtain ⟨w₂, h₂, h⟩ := bind_eq_ok.mp h
      split at h
      · next cb cg ps body =>
        simp only [bind_eq_ok, pure_eq_ok] at h
        obtain ⟨vss, hvss, rfl⟩ := h
        obtain ⟨hlen, hall⟩ := mapM_ok hvss
        have hcall : ∀ p ∈ vs.zip vss, ArgsHaveType td ps [p.1] ∧
            Eval td (Env.extend ⟨cb, cg⟩ ps [p.1]) body (.list p.2) := fun p hp => by
          have h := hall p hp
          simp only [bind_eq_ok] at h
          obtain ⟨r, hr, h⟩ := h
          split at h
          · simp only [pure_eq_ok] at h
            subst h
            exact call_ok hev hr
          · simp at h
        exact .EListFlatMap e f (ih h₁) (ih h₂) hlen (fun p hp => (hcall p hp).1)
          (fun p hp => (hcall p hp).2)
      · simp at h
    · simp at h
  | listLength e =>
    simp only [Expression.run, bind_eq_ok] at h
    obtain ⟨w, he, h⟩ := h
    split at h
    · simp only [pure_eq_ok] at h; subst h; exact .EListLength e (ih he)
    · simp at h
  | listFindIndex e f =>
    simp only [Expression.run, bind_eq_ok] at h
    obtain ⟨w₁, h₁, h⟩ := h
    split at h
    · obtain ⟨w₂, h₂, h⟩ := bind_eq_ok.mp h
      split at h
      · simp only [bind_eq_ok, pure_eq_ok] at h
        obtain ⟨r, hr, rfl⟩ := h
        cases r with
        | none =>
          have hall := findIdxM_none hr
          exact .EListFindIndexNone e f (ih h₁) (ih h₂) (fun u hu => (callBool_ok hev (hall u hu)).1)
            (fun u hu => (callBool_ok hev (hall u hu)).2)
        | some i =>
          obtain ⟨pre, w, post, rfl, hpre, hw, rfl⟩ := findIdxM_some hr
          exact .EListFindIndexSome e f (ih h₁) (ih h₂)
            (fun u hu => (callBool_ok hev (hpre u hu)).1)
            (fun u hu => (callBool_ok hev (hpre u hu)).2) (callBool_ok hev hw).1
            (callBool_ok hev hw).2
      · simp at h
    · simp at h
  | listReverse e =>
    simp only [Expression.run, bind_eq_ok] at h
    obtain ⟨w, he, h⟩ := h
    split at h
    · simp only [pure_eq_ok] at h; subst h; exact .EListReverse e (ih he)
    · simp at h
  | listSortOn e f =>
    simp only [Expression.run, bind_eq_ok] at h
    obtain ⟨w₁, h₁, h⟩ := h
    split at h
    · obtain ⟨w₂, h₂, h⟩ := bind_eq_ok.mp h
      split at h
      · simp only [bind_eq_ok] at h
        obtain ⟨ks, hks, h⟩ := h
        split at h
        · next hcmp =>
          simp only [pure_eq_ok] at h
          subst h
          obtain ⟨hlen, hall⟩ := mapM_ok hks
          simp only [List.all_eq_true] at hcmp
          exact .EListSortOn e f (ih h₁) (ih h₂) hlen (fun p hp => (call_ok hev (hall p hp)).1)
            (fun p hp => (call_ok hev (hall p hp)).2) hcmp
        · simp at h
      · simp at h
    · simp at h
  | listSortBy e f =>
    simp only [Expression.run, bind_eq_ok] at h
    obtain ⟨w₁, h₁, h⟩ := h
    split at h
    · next vs =>
      obtain ⟨w₂, h₂, h⟩ := bind_eq_ok.mp h
      split at h
      · next cb cg ps body =>
        simp only [bind_eq_ok, pure_eq_ok] at h
        obtain ⟨tbl, htbl, rfl⟩ := h
        have hpair : ∀ a ∈ vs, ∀ b ∈ vs,
            callBool (Expression.run fuel td) td cb cg ps body [a, b] =
              .ok (cmpOf (Expression.run fuel td) td cb cg ps body a b) := by
          intro a ha b hb
          obtain ⟨row, hrow⟩ := mapM_ok_mem htbl a ha
          obtain ⟨r, hr⟩ := mapM_ok_mem hrow b hb
          simp [cmpOf, hr]
        exact .EListSortBy e f (ih h₁) (ih h₂)
          (fun a ha b hb => (callBool_ok hev (hpair a ha b hb)).1)
          (fun a ha b hb => (callBool_ok hev (hpair a ha b hb)).2)
      · simp at h
    · simp at h
  | listFoldl e i f =>
    simp only [Expression.run, bind_eq_ok] at h
    obtain ⟨w₁, h₁, h⟩ := h
    split at h
    · obtain ⟨a, ha, h⟩ := bind_eq_ok.mp h
      obtain ⟨w₂, h₂, h⟩ := bind_eq_ok.mp h
      split at h
      · obtain ⟨accs, hlen, hall, hr⟩ := foldlM_ok h
        exact .EListFoldl e i f (ih h₁) (ih ha) (ih h₂) hlen
          (fun p hp => (call_ok hev (hall p hp)).1) (fun p hp => (call_ok hev (hall p hp)).2) hr
      · simp at h
    · simp at h
  | arrayIndex a i =>
    simp only [Expression.run, bind_eq_ok] at h
    obtain ⟨w₁, h₁, h⟩ := h
    split at h
    · obtain ⟨w₂, h₂, h⟩ := bind_eq_ok.mp h
      split at h
      · simp only [pure_eq_ok] at h; subst h; exact .EArrayIndex a i (ih h₁) (ih h₂)
      · simp at h
    · simp at h
  | arrayToList a =>
    simp only [Expression.run, bind_eq_ok] at h
    obtain ⟨w, ha, h⟩ := h
    split at h
    · simp only [pure_eq_ok] at h; subst h; exact .EArrayToList a (ih ha)
    · simp at h
  | arrayFromList l =>
    simp only [Expression.run, bind_eq_ok] at h
    obtain ⟨w, hl, h⟩ := h
    split at h
    · simp only [pure_eq_ok] at h; subst h; exact .EArrayFromList l (ih hl)
    · simp at h
  | hashmapEmpty kt vt =>
    simp only [Expression.run, pure_eq_ok] at h; subst h; exact .EHashmapEmpty kt vt
  | hashmapPut m k v =>
    simp only [Expression.run, bind_eq_ok] at h
    obtain ⟨w, hm, h⟩ := h
    split at h
    · simp only [bind_eq_ok] at h
      obtain ⟨vk, hk, vv, hv, h⟩ := h
      split at h
      · next kvs' herase =>
        simp only [pure_eq_ok] at h; subst h
        exact .EHashmapPut m k v (ih hm) (ih hk) (ih hv) herase
      · simp at h
    · simp at h
  | hashmapGet m k =>
    simp only [Expression.run, bind_eq_ok] at h
    obtain ⟨w, hm, h⟩ := h
    split at h
    · simp only [bind_eq_ok] at h
      obtain ⟨vk, hk, h⟩ := h
      split at h
      · next o hlookup =>
        simp only [pure_eq_ok] at h; subst h
        exact .EHashmapGet m k (ih hm) (ih hk) hlookup
      · simp at h
    · simp at h
  | hashmapMap m f =>
    simp only [Expression.run, bind_eq_ok] at h
    obtain ⟨w₁, h₁, h⟩ := h
    split at h
    · obtain ⟨w₂, h₂, h⟩ := bind_eq_ok.mp h
      split at h
      · simp only [bind_eq_ok, pure_eq_ok] at h
        obtain ⟨kvs', hkvs', rfl⟩ := h
        obtain ⟨hkeys, hall⟩ := mapSnd_ok hkvs'
        exact .EHashmapMap m f (ih h₁) (ih h₂) hkeys (fun p hp => (call_ok hev (hall p hp)).1)
          (fun p hp => (call_ok hev (hall p hp)).2)
      · simp at h
    · simp at h
  | hashmapToList m =>
    simp only [Expression.run, bind_eq_ok] at h
    obtain ⟨w, hm, h⟩ := h
    split at h
    · simp only [pure_eq_ok] at h; subst h; exact .EHashmapToList m (ih hm)
    · simp at h
  | tupleNew es =>
    simp only [Expression.run, bind_eq_ok, pure_eq_ok] at h
    obtain ⟨vs, hvs, rfl⟩ := h
    obtain ⟨h1, h2⟩ := mapM_ok hvs
    exact .ETupleNew es h1 (fun p hp => ih (h2 p hp))
  | tupleGet e i =>
    simp only [Expression.run, bind_eq_ok] at h
    obtain ⟨w, he, h⟩ := h
    split at h
    · split at h
      · next u hu => simp only [pure_eq_ok] at h; subst h; exact .ETupleGet e i (ih he) hu
      · simp at h
    · simp at h
  | unreachable t why => simp [Expression.run] at h

/-- A value the interpreter answers with is one `Eval` relates the expression to. -/
public theorem Expression.interp_sound {fuel : Nat} {td : TypeDecls} {env : Env} {e : Expression}
    {v : Value} (h : e.interp fuel td env = .value v) : Eval td env e v := by
  simp only [Expression.interp, Outcome.ofM] at h
  split at h
  · next w hw => cases h; exact Expression.run_sound hw
  all_goals cases h

public theorem FuncDecl.interpCall_sound {fuel : Nat} {d : FuncDecl} {td : TypeDecls}
    {gs : Globals} {args : List Value} {v : Value} (h : d.interpCall fuel td gs args = .value v) :
    d.Apply td gs args v := by
  simp only [FuncDecl.interpCall] at h
  split at h
  · next hc => exact .EApply args (ArgsHaveType.of_check hc) (Expression.interp_sound h)
  · cases h

public theorem Program.interpCall_sound {fuel : Nat} {p : Program} {name : String}
    {args : List Value} {v : Value} (h : p.interpCall fuel name args = .value v) :
    p.Apply name args v := by
  simp only [Program.interpCall] at h
  split at h
  · next d hd => exact .call d hd (FuncDecl.interpCall_sound h)
  · cases h
