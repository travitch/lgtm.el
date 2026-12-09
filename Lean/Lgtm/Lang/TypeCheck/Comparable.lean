module

public import Lgtm.Lang.IR
public import Lgtm.Lang.TypeCheck.TypeDecls

/-! # Comparable types

This module defines what types the polymorphic comparisons can be applied to: equality
(`Expression.equals`), which is `Ty.comparable`, and ordering (`Expression.lt` and
`Expression.le`), which is `Ty.orderable`.

Any type that is not and does not contain a function type or a hashmap type can be compared for
equality, provided no structure it reaches names a field twice (see `TypeDecls.structComparable`).

The general strategy is to use depth-first search over all types transitively referenced by
the type under consideration.  Lean requires that recursion is bounded.  We use the number of
defined types as the recursion bound for each depth-first search.

Ordering needs none of that machinery, and the second half of this module says why: it accepts no
type that names a declaration, so nothing is ever looked up and there is no cycle to bound.

 -/

/-- The names of every type `td` declares. -/
@[expose] public def TypeDecls.names (td : TypeDecls) : List String :=
  td.ss.map Prod.fst ++ td.is.map Prod.fst

/-- How many declarations a comparability walk may open before it gives up and says `true`.

One per name `td` declares, and one more.  That is enough to be sure that the search is only
forcibly terminated in the presence of a cycle, which remains sound. -/
@[expose] public def TypeDecls.budget (td : TypeDecls) : Nat := td.names.length + 1

mutual

/-- Is neither a function type nor a hashmap type reachable from `t`, with `sOk` and `iOk` deciding
that for the structure and inductive names `t` mentions?

Leaving the decision on structure and inductive types to the `sOk` and `iOk` oracles instead of
directly computing them from `TypeDecls` is helpful to avoid sinking this into the mutual block and
to keep the termination checking simple.  The one thing it is mutual with is
`Ty.comparableWithList`, which walks the types a `tuple` holds: a `Ty` carries a `List Ty` there, so
the walk over the list is a second function for the reason `Ty.beqList` is one beside `Ty.beq`.

A hashmap stops the walk the way a function type does, and for a reason of the same kind: a `Value`
of hashmap type is an association list, so two of them carry the bindings they were put in in the
order they were put in, and two maps binding the same keys to the same values are different lists
whenever they were built in different orders.  A structural comparison would therefore answer
something other than whether the two are the same map, which is the one thing `Expression.equals`
means — so a hashmap has no comparison rather than a misleading one.  Unlike a function type this
is a property of the representation rather than of the type, and it is the one thing here that a
canonical form for hashmap values would lift. -/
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

/-- The same question of every type in a list: the types a `tuple` holds, each of which a comparison
of two tuples has to reach the bottom of.

A tuple is positional and its length is part of its type, so there is nothing here that a list's
element type does not already face — which is why this is `Ty.comparableWith` run along a list and
nothing more. -/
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

/-- Is no function type reachable from the structure type `name`, within `n` further declarations?

When `n = 0`, the recursion budget has run out and the answer there is `true`.  By then the walk is
deeper than any path of distinct names, so it is in a cycle and a cycle adds nothing a shallower
walk did not already see.

A structure that names a field twice is not comparable either.  `Value.HasType.struct` types only
the first binding of a repeated name, so a later one may hold a closure, which `Value.beq?` cannot
compare.  This is a stopgap: strengthening `Value.HasType.struct` to type every binding (e.g.
`∀ p ∈ fvs, ∃ t, sd.fields.lookup p.1 = some t ∧ HasType td p.2 t`, or equivalently rejecting
duplicate bindings) would be better in the long run, since it removes the mismatch at its source. -/
@[expose] public def TypeDecls.structComparable (td : TypeDecls) : Nat → String → Bool
  | 0, _ => true
  | n + 1, name =>
    match td.ss.lookup name with
    | some sd =>
      decide (sd.fields.map Prod.fst).Nodup &&
      sd.fields.all fun p =>
        Ty.comparableWith (td.structComparable n) (td.indComparable n) p.2
    | none => false

/-- The same question for an inductive type, which carries lists of data types rather than named
fields and is otherwise answered the same way. -/
@[expose] public def TypeDecls.indComparable (td : TypeDecls) : Nat → String → Bool
  | 0, _ => true
  | n + 1, name =>
    match td.is.lookup name with
    | some d =>
      d.constructors.all fun p =>
        p.2.all fun t => Ty.comparableWith (td.structComparable n) (td.indComparable n) t
    | none => false

end

/-- Test if two values of type `t` be compared.  The `TypeDecls` is required to provide
the context of how types referenced in `t` are defined. -/
@[expose] public def Ty.comparable (td : TypeDecls) (t : Ty) : Bool :=
  Ty.comparableWith (td.structComparable td.budget) (td.indComparable td.budget) t

@[simp, grind =] public theorem Ty.comparable_bool {td : TypeDecls} :
    Ty.comparable td .bool = true := rfl

@[simp, grind =] public theorem Ty.comparable_int {td : TypeDecls} :
    Ty.comparable td .int = true := rfl

@[simp, grind =] public theorem Ty.comparable_string {td : TypeDecls} :
    Ty.comparable td .string = true := rfl

/-- Function types are not comparable. -/
@[simp, grind =] public theorem Ty.comparable_fn {td : TypeDecls} {ps : List Ty} {r : Ty} :
    Ty.comparable td (.fn ps r) = false := rfl

/-- A hashmap is not comparable whatever it holds, where a list of the same elements would be: it is
the association list a hashmap value is that has no canonical form, not the types it relates. -/
@[simp, grind =] public theorem Ty.comparable_hashmap {td : TypeDecls} {kt vt : Ty} :
    Ty.comparable td (.hashmap kt vt) = false := rfl

/-- An opaque value cannot be compared: the core knows nothing about what it holds. -/
@[simp, grind =] public theorem Ty.comparable_opaque {td : TypeDecls} :
    Ty.comparable td .opaque = false := rfl

/-- A list is comparable exactly when its elements are. -/
@[simp, grind =] public theorem Ty.comparable_list {td : TypeDecls} {t : Ty} :
    Ty.comparable td (.list t) = Ty.comparable td t := rfl

/-- And an array exactly when its elements are, as a list is. -/
@[simp, grind =] public theorem Ty.comparable_array {td : TypeDecls} {t : Ty} :
    Ty.comparable td (.array t) = Ty.comparable td t := rfl

/-- And an option exactly when the type it holds is, for the same reason: the only value of one that
a comparison has anything to look at is the value it holds. -/
@[simp, grind =] public theorem Ty.comparable_option {td : TypeDecls} {t : Ty} :
    Ty.comparable td (.option t) = Ty.comparable td t := rfl

/-- And an except exactly when both halves are: a comparison of two of them that agree about which
half they carry is a comparison of the values they carry there, so either half is one it may have to
reach the bottom of.

Both rather than one, which is where this parts company with `option`: an error carries a value of
its own, so there is no half a comparison is sure not to be handed. -/
@[simp, grind =] public theorem Ty.comparable_except {td : TypeDecls} {e t : Ty} :
    Ty.comparable td (.except e t) = (Ty.comparable td e && Ty.comparable td t) := rfl

/-- A tuple is comparable exactly when every type it holds is, which is the list case read
positionally: the two tuples a comparison is given are the same length — that is their type — so
every position is one it has to be able to reach the bottom of.

A hashmap type among them stops it, so `tuple [kt, vt]` — what `hashmapToList` produces a list of —
is comparable exactly when the map's two types are.  That is not the comparison on hashmaps arriving
by another route: what `Ty.comparable` turns a hashmap down for is the order its bindings are carried
in, and a list of tuples compared elementwise answers about that order rather than in spite of it. -/
@[simp, grind =] public theorem Ty.comparable_tuple {td : TypeDecls} {ts : List Ty} :
    Ty.comparable td (.tuple ts) = ts.all (Ty.comparable td) := by
  rw [Ty.comparable, Ty.comparableWith, Ty.comparableWithList_eq_all]
  rfl

/-! ## Ordered types

Which types `Expression.lt` and `Expression.le` can be applied to, the way `Ty.comparable` is which
types `Expression.equals` can be.

It takes no `TypeDecls`, and that is the whole difference between the two.  An ordering is given on
`int` and `string` and carried through `option`, `list` and `tuple`, none of which names a
declaration, so there is nothing to look up, nothing to be missing, and no cycle for a budget to cut
off.  A `struct` or an `ind` is not ordered at all rather than ordered when the types it leads to
are: a declaration's fields are named rather than positional, so there is nothing to say which of
them an ordering should look at first, and a constructor's place in an ordering would be its place in
a list of constructors — neither is an order the declaration meant. -/

mutual

/-- Is `t` a type with an ordering: `int` or `string`, or an `option`, `list` or `tuple` of types
that are?

`bool` is turned down with the nominal types.  `false < true` is an ordering nobody would argue
with, but a `bool` is what a comparison *produces* here rather than something it is given, so there
is nothing an ordering on it would be for.  A hashmap is turned down for the reason `Ty.comparable`
turns it down — the order its bindings are carried in is not canonical, so no comparison of two maps
answers about the maps — and a function type for the reason that one turns it down.  An except is
turned down for a reason of its own: see `Ty.orderable_except`. -/
@[expose] public def Ty.orderable : Ty → Bool
  | .int | .string => true
  | .option t => Ty.orderable t
  | .list t => Ty.orderable t
  | .tuple ts => Ty.orderableList ts
  | .bool | .fn _ _ | .hashmap _ _ | .except _ _ | .array _ | .struct _ | .ind _ | .opaque => false

/-- The same question of every type in a list: the types a `tuple` holds, each of which a
lexicographic comparison may have to reach before it has an answer.

`Ty.orderable` run along a list and nothing more, which is a second function for the reason
`Ty.beqList` is one beside `Ty.beq`: a `Ty` carries a `List Ty` at `tuple`, so the walk over the
list is what the recursion there goes through. -/
@[expose] public def Ty.orderableList : List Ty → Bool
  | [] => true
  | t :: ts => Ty.orderable t && Ty.orderableList ts

end

@[simp] public theorem Ty.orderableList_eq_all {ts : List Ty} :
    Ty.orderableList ts = ts.all Ty.orderable := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [Ty.orderableList, ih]

/-! What `Ty.orderable` comes to at each type former, which is what a proof elsewhere reads it
through.  All but the tuple case are the definition's own equations; they are stated here so that
`simp` and `grind` have them without being handed the definition. -/

@[simp, grind =] public theorem Ty.orderable_int : Ty.orderable .int = true := rfl

@[simp, grind =] public theorem Ty.orderable_string : Ty.orderable .string = true := rfl

/-- A `bool` is ordered by nothing here: it is what a comparison produces, not what one compares. -/
@[simp, grind =] public theorem Ty.orderable_bool : Ty.orderable .bool = false := rfl

@[simp, grind =] public theorem Ty.orderable_fn {ps : List Ty} {r : Ty} :
    Ty.orderable (.fn ps r) = false := rfl

@[simp, grind =] public theorem Ty.orderable_hashmap {kt vt : Ty} :
    Ty.orderable (.hashmap kt vt) = false := rfl

@[simp, grind =] public theorem Ty.orderable_opaque : Ty.orderable .opaque = false := rfl

/-- An except is ordered by nothing, whatever the two types it relates are, where an option of them
would be: an empty option comes before one that holds a value because there is one thing an option
can hold and either there is one or there is not, while an error and a success carry values of two
unrelated types — so neither "an error comes first" nor the reverse is an ordering the type
suggests, and Lean's own `Except` is given no `Ord` either. -/
@[simp, grind =] public theorem Ty.orderable_except {e t : Ty} :
    Ty.orderable (.except e t) = false := rfl

/-- An array is not ordered: convert it to a list to compare it lexicographically. -/
@[simp, grind =] public theorem Ty.orderable_array {t : Ty} :
    Ty.orderable (.array t) = false := rfl

/-- A declared type is turned down whatever it declares, which is where this parts company with
`Ty.comparable`: there is no walk over the declarations, because no ordering is being claimed for
one. -/
@[simp, grind =] public theorem Ty.orderable_struct {name : String} :
    Ty.orderable (.struct name) = false := rfl

@[simp, grind =] public theorem Ty.orderable_ind {name : String} :
    Ty.orderable (.ind name) = false := rfl

/-- An option is ordered exactly when the type it holds is: the empty one comes first, and the rest
is a comparison of the values two of them hold. -/
@[simp, grind =] public theorem Ty.orderable_option {t : Ty} :
    Ty.orderable (.option t) = Ty.orderable t := rfl

/-- A list is ordered exactly when its elements are, lexicographically. -/
@[simp, grind =] public theorem Ty.orderable_list {t : Ty} :
    Ty.orderable (.list t) = Ty.orderable t := rfl

/-- And a tuple exactly when every type it holds is, which is the list case read positionally: a
lexicographic comparison stops at the first position the two disagree at, and any position may be
that one. -/
@[simp, grind =] public theorem Ty.orderable_tuple {ts : List Ty} :
    Ty.orderable (.tuple ts) = ts.all Ty.orderable := by
  rw [Ty.orderable, Ty.orderableList_eq_all]

/-! ## The budget is enough

`Ty.comparable` cuts its walk off after `TypeDecls.budget` declarations.  What a proof about values
needs is the answer an unbounded walk would give: every declaration reached says its fields are
comparable, however deep.  `Ty.comparableWith_of_comparable` is that.

The argument: more budget only ever turns answers from `true` to `false`; the walk at one budget is
the walk at the one before with its oracles replaced, so once two consecutive budgets agree every
later one agrees too; and an undeclared name is `false` from budget `1` on, so the budgets can only
disagree at declared names — of which there are `budget - 1`, each changing its answer at most once. -/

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
