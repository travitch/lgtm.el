module

public import Lgtm.Lang.IR
public import Lgtm.Lang.TypeCheck.TypeDecls

/-! # Comparable types

Which types equality (`Expression.equals`) accepts, `Ty.comparable`, and which types ordering
(`Expression.lt`, `Expression.le`) accepts, `Ty.orderable`.

[tag:comparable_types] A type is comparable unless it reaches a function, hashmap or opaque type, or
a structure that names a field twice.  Reachability is a depth-first walk through declarations,
bounded by `TypeDecls.budget` to satisfy termination checking.

[tag:orderable_types] Orderable types are `int`, `string`, and `option`, `list` and `tuple` of
orderable types.  No declared type is orderable, so no walk is needed.
-/

@[expose] public def TypeDecls.names (td : TypeDecls) : List String :=
  td.ss.map Prod.fst ++ td.is.map Prod.fst

/-- How many declarations a comparability walk may open before giving up with `true`.  One more
than the number of declared names, so it only cuts off a cycle, which is sound. -/
@[expose] public def TypeDecls.budget (td : TypeDecls) : Nat := td.names.length + 1

mutual

/-- Is no function, hashmap or opaque type reachable from `t`, with `sOk` and `iOk` deciding for
structure and inductive names?  The oracles keep the declaration walk out of this mutual block.

[tag:hashmap_not_comparable] Hashmap values have no canonical form [ref:hashmap_binding_order], so a
structural comparison would not decide map equality. -/
@[expose] public def Ty.comparableWith (sOk iOk : String → Bool) : Ty → Bool
  | .bool | .int | .string => true
  | .fn _ _ => false
  | .hashmap _ _ => false
  | .opaque => false
  | .option t => Ty.comparableWith sOk iOk t
  | .except e t => Ty.comparableWith sOk iOk e && Ty.comparableWith sOk iOk t
  | .list t => Ty.comparableWith sOk iOk t
  | .array t => Ty.comparableWith sOk iOk t
  | .tuple ts => Ty.comparableWithList sOk iOk ts
  | .struct name => sOk name
  | .ind name => iOk name

@[expose] public def Ty.comparableWithList (sOk iOk : String → Bool) : List Ty → Bool
  | [] => true
  | t :: ts => Ty.comparableWith sOk iOk t && Ty.comparableWithList sOk iOk ts

end

@[simp] public theorem Ty.comparableWithList_eq_all {sOk iOk : String → Bool} {ts : List Ty} :
    Ty.comparableWithList sOk iOk ts = ts.all (Ty.comparableWith sOk iOk) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [Ty.comparableWithList, ih]

mutual

/-- Is the structure `name` comparable, within `n` further declarations?  At `n = 0` the answer is
`true`: the walk is then in a cycle, which adds nothing a shallower walk did not see.

[tag:struct_duplicate_field_not_comparable] A structure naming a field twice is not comparable:
`Value.HasType.struct` types only the first binding of a repeated name, so a later one may hold a
closure, which `Value.beq?` cannot compare.  This is a stopgap; typing every binding in
`Value.HasType.struct` would fix it at the source. -/
@[expose] public def TypeDecls.structComparable (td : TypeDecls) : Nat → String → Bool
  | 0, _ => true
  | n + 1, name =>
    match td.ss.lookup name with
    | some sd =>
      decide (sd.fields.map Prod.fst).Nodup &&
      sd.fields.all fun p =>
        Ty.comparableWith (td.structComparable n) (td.indComparable n) p.2
    | none => false

@[expose] public def TypeDecls.indComparable (td : TypeDecls) : Nat → String → Bool
  | 0, _ => true
  | n + 1, name =>
    match td.is.lookup name with
    | some d =>
      d.constructors.all fun p =>
        p.2.all fun t => Ty.comparableWith (td.structComparable n) (td.indComparable n) t
    | none => false

end

/-- Can values of type `t` be compared for equality?  [ref:comparable_types] -/
@[expose] public def Ty.comparable (td : TypeDecls) (t : Ty) : Bool :=
  Ty.comparableWith (td.structComparable td.budget) (td.indComparable td.budget) t

@[simp, grind =] public theorem Ty.comparable_bool {td : TypeDecls} :
    Ty.comparable td .bool = true := rfl

@[simp, grind =] public theorem Ty.comparable_int {td : TypeDecls} :
    Ty.comparable td .int = true := rfl

@[simp, grind =] public theorem Ty.comparable_string {td : TypeDecls} :
    Ty.comparable td .string = true := rfl

@[simp, grind =] public theorem Ty.comparable_fn {td : TypeDecls} {ps : List Ty} {r : Ty} :
    Ty.comparable td (.fn ps r) = false := rfl

/-- [ref:hashmap_not_comparable] -/
@[simp, grind =] public theorem Ty.comparable_hashmap {td : TypeDecls} {kt vt : Ty} :
    Ty.comparable td (.hashmap kt vt) = false := rfl

@[simp, grind =] public theorem Ty.comparable_opaque {td : TypeDecls} :
    Ty.comparable td .opaque = false := rfl

@[simp, grind =] public theorem Ty.comparable_list {td : TypeDecls} {t : Ty} :
    Ty.comparable td (.list t) = Ty.comparable td t := rfl

@[simp, grind =] public theorem Ty.comparable_array {td : TypeDecls} {t : Ty} :
    Ty.comparable td (.array t) = Ty.comparable td t := rfl

@[simp, grind =] public theorem Ty.comparable_option {td : TypeDecls} {t : Ty} :
    Ty.comparable td (.option t) = Ty.comparable td t := rfl

@[simp, grind =] public theorem Ty.comparable_except {td : TypeDecls} {e t : Ty} :
    Ty.comparable td (.except e t) = (Ty.comparable td e && Ty.comparable td t) := rfl

/-- `hashmapToList`'s `tuple [kt, vt]` list is comparable when `kt` and `vt` are.  That is fine:
comparing the lists observes insertion order, as it should. -/
@[simp, grind =] public theorem Ty.comparable_tuple {td : TypeDecls} {ts : List Ty} :
    Ty.comparable td (.tuple ts) = ts.all (Ty.comparable td) := by
  rw [Ty.comparable, Ty.comparableWith, Ty.comparableWithList_eq_all]
  rfl

/-! ## Ordered types

[ref:orderable_types] Structs and inductives are not ordered: fields are named, not positional, and
constructor declaration order is not a meaningful order. -/

mutual

/-- Is `t` ordered?  [ref:orderable_types]

`bool` is excluded because it is what comparisons produce, not something they need to compare.
Hashmaps are excluded as for equality [ref:hashmap_not_comparable]; `except` see
`Ty.orderable_except`. -/
@[expose] public def Ty.orderable : Ty → Bool
  | .int | .string => true
  | .option t => Ty.orderable t
  | .list t => Ty.orderable t
  | .tuple ts => Ty.orderableList ts
  | .bool | .fn _ _ | .hashmap _ _ | .except _ _ | .array _ | .struct _ | .ind _ | .opaque => false

@[expose] public def Ty.orderableList : List Ty → Bool
  | [] => true
  | t :: ts => Ty.orderable t && Ty.orderableList ts

end

@[simp] public theorem Ty.orderableList_eq_all {ts : List Ty} :
    Ty.orderableList ts = ts.all Ty.orderable := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [Ty.orderableList, ih]

@[simp, grind =] public theorem Ty.orderable_int : Ty.orderable .int = true := rfl

@[simp, grind =] public theorem Ty.orderable_string : Ty.orderable .string = true := rfl

@[simp, grind =] public theorem Ty.orderable_bool : Ty.orderable .bool = false := rfl

@[simp, grind =] public theorem Ty.orderable_fn {ps : List Ty} {r : Ty} :
    Ty.orderable (.fn ps r) = false := rfl

@[simp, grind =] public theorem Ty.orderable_hashmap {kt vt : Ty} :
    Ty.orderable (.hashmap kt vt) = false := rfl

@[simp, grind =] public theorem Ty.orderable_opaque : Ty.orderable .opaque = false := rfl

/-- Error and success carry unrelated types, so neither "errors first" nor the reverse is natural
(Lean's `Except` has no `Ord` either). -/
@[simp, grind =] public theorem Ty.orderable_except {e t : Ty} :
    Ty.orderable (.except e t) = false := rfl

/-- Convert an array to a list to compare it lexicographically. -/
@[simp, grind =] public theorem Ty.orderable_array {t : Ty} :
    Ty.orderable (.array t) = false := rfl

@[simp, grind =] public theorem Ty.orderable_struct {name : String} :
    Ty.orderable (.struct name) = false := rfl

@[simp, grind =] public theorem Ty.orderable_ind {name : String} :
    Ty.orderable (.ind name) = false := rfl

/-- `none` comes first. -/
@[simp, grind =] public theorem Ty.orderable_option {t : Ty} :
    Ty.orderable (.option t) = Ty.orderable t := rfl

@[simp, grind =] public theorem Ty.orderable_list {t : Ty} :
    Ty.orderable (.list t) = Ty.orderable t := rfl

@[simp, grind =] public theorem Ty.orderable_tuple {ts : List Ty} :
    Ty.orderable (.tuple ts) = ts.all Ty.orderable := by
  rw [Ty.orderable, Ty.orderableList_eq_all]

/-! ## The budget is enough

Proofs about values need the answer of an unbounded walk; `Ty.comparableWith_of_comparable` gives
it.  Argument: more budget only turns `true` into `false`; once two consecutive budgets agree, all
later ones do; undeclared names are `false` from budget `1`, so budgets can only disagree at the
`budget - 1` declared names, each of which changes at most once. -/

mutual

/-- Oracles that say `true` more often accept more types. -/
public theorem Ty.comparableWith_mono {s i s' i' : String → Bool}
    (hs : ∀ x, s x = true → s' x = true) (hi : ∀ x, i x = true → i' x = true) :
    ∀ t : Ty, Ty.comparableWith s i t = true → Ty.comparableWith s' i' t = true
  | .bool, _ | .int, _ | .string, _ => rfl
  | .fn _ _, h | .hashmap _ _, h | .opaque, h => by simp [Ty.comparableWith] at h
  | .option t, h | .list t, h | .array t, h => Ty.comparableWith_mono hs hi t h
  | .except e t, h => by
    simp only [Ty.comparableWith, Bool.and_eq_true] at h ⊢
    exact ⟨Ty.comparableWith_mono hs hi e h.1, Ty.comparableWith_mono hs hi t h.2⟩
  | .tuple ts, h => Ty.comparableWithList_mono hs hi ts h
  | .struct n, h => hs n h
  | .ind n, h => hi n h

public theorem Ty.comparableWithList_mono {s i s' i' : String → Bool}
    (hs : ∀ x, s x = true → s' x = true) (hi : ∀ x, i x = true → i' x = true) :
    ∀ ts : List Ty, Ty.comparableWithList s i ts = true → Ty.comparableWithList s' i' ts = true
  | [], _ => rfl
  | t :: ts, h => by
    rw [Ty.comparableWithList, Bool.and_eq_true] at h ⊢
    exact ⟨Ty.comparableWith_mono hs hi t h.1, Ty.comparableWithList_mono hs hi ts h.2⟩

end

/-- One step of the walk, with the `match` read as an `Option`. -/
public theorem TypeDecls.structComparable_succ {td : TypeDecls} {n : Nat} {name : String} :
    td.structComparable (n + 1) name =
      ((td.ss.lookup name).map fun sd => decide (sd.fields.map Prod.fst).Nodup &&
        sd.fields.all fun p =>
          Ty.comparableWith (td.structComparable n) (td.indComparable n) p.2).getD false := by
  rw [TypeDecls.structComparable]
  cases td.ss.lookup name <;> rfl

public theorem TypeDecls.indComparable_succ {td : TypeDecls} {n : Nat} {name : String} :
    td.indComparable (n + 1) name =
      ((td.is.lookup name).map fun d => d.constructors.all fun p => p.2.all fun t =>
        Ty.comparableWith (td.structComparable n) (td.indComparable n) t).getD false := by
  rw [TypeDecls.indComparable]
  cases td.is.lookup name <;> rfl

/-- More budget answers `true` less often. -/
private theorem TypeDecls.comparable_antitone_succ (td : TypeDecls) : ∀ n,
    (∀ x, td.structComparable (n + 1) x = true → td.structComparable n x = true) ∧
    (∀ x, td.indComparable (n + 1) x = true → td.indComparable n x = true)
  | 0 => ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | n + 1 => by
    obtain ⟨hs, hi⟩ := td.comparable_antitone_succ n
    refine ⟨fun x h => ?_, fun x h => ?_⟩
    · rw [TypeDecls.structComparable_succ] at h ⊢
      cases hl : td.ss.lookup x with
      | none => simp [hl] at h
      | some sd =>
        simp only [hl, Option.map_some, Option.getD_some, Bool.and_eq_true,
          List.all_eq_true] at h ⊢
        exact ⟨h.1, fun p hp => Ty.comparableWith_mono hs hi p.2 (h.2 p hp)⟩
    · rw [TypeDecls.indComparable_succ] at h ⊢
      cases hl : td.is.lookup x with
      | none => simp [hl] at h
      | some d =>
        simp only [hl, Option.map_some, Option.getD_some, List.all_eq_true] at h ⊢
        exact fun p hp t ht => Ty.comparableWith_mono hs hi t (h p hp t ht)

private theorem TypeDecls.comparable_antitone (td : TypeDecls) {m n : Nat} (hmn : m ≤ n) :
    (∀ x, td.structComparable n x = true → td.structComparable m x = true) ∧
    (∀ x, td.indComparable n x = true → td.indComparable m x = true) := by
  induction hmn with
  | refl => exact ⟨fun _ h => h, fun _ h => h⟩
  | step _ ih =>
    obtain ⟨hs, hi⟩ := td.comparable_antitone_succ _
    exact ⟨fun x h => ih.1 x (hs x h), fun x h => ih.2 x (hi x h)⟩

/-- Two consecutive budgets that agree agree with every later one. -/
private theorem TypeDecls.comparable_stable {td : TypeDecls} {n : Nat}
    (hs : td.structComparable (n + 1) = td.structComparable n)
    (hi : td.indComparable (n + 1) = td.indComparable n) :
    ∀ k, td.structComparable (n + k) = td.structComparable n ∧
      td.indComparable (n + k) = td.indComparable n
  | 0 => ⟨rfl, rfl⟩
  | k + 1 => by
    obtain ⟨hs', hi'⟩ := TypeDecls.comparable_stable hs hi k
    refine ⟨funext fun x => ?_, funext fun x => ?_⟩
    · rw [← Nat.add_assoc, TypeDecls.structComparable_succ, hs', hi', ← TypeDecls.structComparable_succ,
        hs]
    · rw [← Nat.add_assoc, TypeDecls.indComparable_succ, hs', hi', ← TypeDecls.indComparable_succ,
        hi]

/-- Every name `td` declares, tagged `true` for a structure and `false` for an inductive. -/
private def TypeDecls.nodes (td : TypeDecls) : List (Bool × String) :=
  td.ss.map (fun p => (true, p.1)) ++ td.is.map (fun p => (false, p.1))

/-- Whether the walk at budget `n` turns the tagged name down. -/
private def TypeDecls.refuses (td : TypeDecls) (n : Nat) : Bool × String → Bool
  | (true, x) => !td.structComparable n x
  | (false, x) => !td.indComparable n x

private theorem TypeDecls.refuses_succ {td : TypeDecls} {n : Nat} {y : Bool × String}
    (h : td.refuses n y = true) : td.refuses (n + 1) y = true := by
  obtain ⟨hs, hi⟩ := td.comparable_antitone_succ n
  obtain ⟨b, x⟩ := y
  cases b <;> simp only [TypeDecls.refuses, Bool.not_eq_true'] at h ⊢
  · cases h' : td.indComparable (n + 1) x
    · rfl
    · simp [hi x h'] at h
  · cases h' : td.structComparable (n + 1) x
    · rfl
    · simp [hs x h'] at h

/-- Counts that agree under a pointwise implication are the same predicate on the list. -/
private theorem List.countP_eq_imp {α : Type} {p q : α → Bool} :
    ∀ {l : List α}, (∀ a ∈ l, p a = true → q a = true) → l.countP p = l.countP q →
      ∀ a ∈ l, q a = true → p a = true
  | [], _, _, a, ha, _ => by simp at ha
  | b :: l, himp, heq, a, ha, hq => by
    have hle := List.countP_mono_left (l := l) fun x hx => himp x (by simp [hx])
    rw [List.countP_cons, List.countP_cons] at heq
    have hb : p b = q b := by
      cases hpb : p b <;> cases hqb : q b <;> simp_all <;> omega
    have hl : l.countP p = l.countP q := by
      rw [hb] at heq
      omega
    rcases List.mem_cons.mp ha with rfl | ha
    · rw [hb]; exact hq
    · exact List.countP_eq_imp (fun x hx => himp x (by simp [hx])) hl a ha hq

/-- An undeclared name is turned down by every budget but `0`. -/
private theorem TypeDecls.lookup_none_of_not_mem {β : Type} {l : List (String × β)} {x : String}
    (h : x ∉ l.map Prod.fst) : l.lookup x = none :=
  List.lookup_eq_none_iff.mpr fun p hp => by
    have : x ≠ p.1 := fun he => h (he ▸ List.mem_map_of_mem hp)
    simpa using this

/-- Two consecutive budgets past `0` that turn down as many declared names agree everywhere. -/
private theorem TypeDecls.comparable_eq_of_count {td : TypeDecls} {n : Nat} (hn : 1 ≤ n)
    (h : td.nodes.countP (td.refuses n) = td.nodes.countP (td.refuses (n + 1))) :
    td.structComparable (n + 1) = td.structComparable n ∧
      td.indComparable (n + 1) = td.indComparable n := by
  have himp := List.countP_eq_imp (l := td.nodes) (fun y _ hy => TypeDecls.refuses_succ hy) h
  obtain ⟨hs, hi⟩ := td.comparable_antitone_succ n
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨funext fun x => ?_, funext fun x => ?_⟩
  · by_cases hx : x ∈ td.ss.map Prod.fst
    · have hmem : (true, x) ∈ td.nodes := by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        simp only [TypeDecls.nodes, List.mem_append, List.mem_map]
        exact .inl ⟨p, hp, rfl⟩
      have := himp _ hmem
      simp only [TypeDecls.refuses, Bool.not_eq_true'] at this
      cases h1 : td.structComparable (m + 1 + 1) x <;> cases h2 : td.structComparable (m + 1) x
      · rfl
      · exact absurd (this h1) (by simp [h2])
      · simp [hs x h1] at h2
      · rfl
    · rw [TypeDecls.structComparable_succ, TypeDecls.structComparable_succ,
        TypeDecls.lookup_none_of_not_mem hx]
      rfl
  · by_cases hx : x ∈ td.is.map Prod.fst
    · have hmem : (false, x) ∈ td.nodes := by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        simp only [TypeDecls.nodes, List.mem_append, List.mem_map]
        exact .inr ⟨p, hp, rfl⟩
      have := himp _ hmem
      simp only [TypeDecls.refuses, Bool.not_eq_true'] at this
      cases h1 : td.indComparable (m + 1 + 1) x <;> cases h2 : td.indComparable (m + 1) x
      · rfl
      · exact absurd (this h1) (by simp [h2])
      · simp [hi x h1] at h2
      · rfl
    · rw [TypeDecls.indComparable_succ, TypeDecls.indComparable_succ,
        TypeDecls.lookup_none_of_not_mem hx]
      rfl

/-- Some budget no later than `TypeDecls.budget` is one the walk has settled at. -/
private theorem TypeDecls.exists_stable (td : TypeDecls) :
    ∃ n, n ≤ td.budget ∧ td.structComparable (n + 1) = td.structComparable n ∧
      td.indComparable (n + 1) = td.indComparable n := by
  have hlen : td.nodes.length + 1 = td.budget := by
    simp [TypeDecls.nodes, TypeDecls.budget, TypeDecls.names]
  have hmono : ∀ n, td.nodes.countP (td.refuses n) ≤ td.nodes.countP (td.refuses (n + 1)) :=
    fun n => List.countP_mono_left fun y _ hy => TypeDecls.refuses_succ hy
  apply Classical.byContradiction
  intro hne
  have hlt : ∀ n, 1 ≤ n → n ≤ td.budget →
      td.nodes.countP (td.refuses n) < td.nodes.countP (td.refuses (n + 1)) := by
    intro n h1 h2
    have := hmono n
    have : td.nodes.countP (td.refuses n) ≠ td.nodes.countP (td.refuses (n + 1)) := fun heq =>
      hne ⟨n, h2, TypeDecls.comparable_eq_of_count h1 heq⟩
    omega
  have hgrow : ∀ k, k ≤ td.budget → k ≤ td.nodes.countP (td.refuses (k + 1)) := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have := hlt (k + 1) (by omega) hk
      have := ih (by omega)
      omega
  have := hgrow td.budget (Nat.le_refl _)
  have := List.countP_le_length (p := td.refuses (td.budget + 1)) (l := td.nodes)
  omega

/-- What the walk at `TypeDecls.budget` accepts, the walk at every budget accepts. -/
public theorem TypeDecls.comparable_of_budget (td : TypeDecls) (n : Nat) :
    (∀ x, td.structComparable td.budget x = true → td.structComparable n x = true) ∧
    (∀ x, td.indComparable td.budget x = true → td.indComparable n x = true) := by
  by_cases hn : n ≤ td.budget
  · exact td.comparable_antitone hn
  · obtain ⟨m, hm, hs, hi⟩ := td.exists_stable
    obtain ⟨hs₁, hi₁⟩ := TypeDecls.comparable_stable hs hi (n - m)
    obtain ⟨hs₂, hi₂⟩ := TypeDecls.comparable_stable hs hi (td.budget - m)
    rw [Nat.add_sub_cancel' (by omega)] at hs₁ hi₁ hs₂ hi₂
    rw [hs₁, hi₁, ← hs₂, ← hi₂]
    exact ⟨fun _ h => h, fun _ h => h⟩

/-- A comparable type is accepted by the walk at every budget. -/
public theorem Ty.comparableWith_of_comparable {td : TypeDecls} {t : Ty}
    (h : Ty.comparable td t = true) (n : Nat) :
    Ty.comparableWith (td.structComparable n) (td.indComparable n) t = true :=
  Ty.comparableWith_mono (td.comparable_of_budget n).1 (td.comparable_of_budget n).2 t h
