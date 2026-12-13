module

public import Lgtm.Lang.TypeCheck.TypeDecls

/-! # Uniqueness

Uniqueness conditions for well-formed programs:

- Functions/globals must have unique names
- Structure fields must have unique names within a single structure
- Inductive constructors must have unique names within a single inductive
- Structures must have unique names within a program
- Inductives must have unique names within a program.

Each gives a `_self` lemma: with distinct keys, every entry is the one its key looks up (a repeated
key would shadow later entries).
-/

/-- Converse of `List.mem_of_lookup`, given distinct keys. -/
private theorem List.lookup_of_mem {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)}
    (hu : (l.map Prod.fst).Nodup) {k : α} {b : β} (h : (k, b) ∈ l) : l.lookup k = some b := by
  induction l with
  | nil => simp at h
  | cons p l ih =>
      obtain ⟨k', b'⟩ := p
      rw [List.map_cons, List.nodup_cons] at hu
      rcases List.mem_cons.mp h with heq | hmem
      · obtain ⟨rfl, rfl⟩ : k = k' ∧ b = b' := by grind
        simp
      · have hne : ¬ (k == k') = true := fun hk =>
          hu.1 (List.mem_map.mpr ⟨(k, b), hmem, by grind⟩)
        simpa [List.lookup_cons, hne] using ih hu.2 hmem

/-- Keying a list by a function injective on it resolves every element to itself.  Shared by the
`*.ofDecls` tables. -/
private theorem List.lookup_keyed_self {α β : Type} [BEq α] [LawfulBEq α] {f : β → α} {bs : List β}
    (hu : (bs.map f).Nodup) {b : β} (hb : b ∈ bs) :
    (bs.map fun x => (f x, x)).lookup (f b) = some b := by
  induction bs with
  | nil => simp at hb
  | cons c cs ih =>
      rw [List.map_cons, List.nodup_cons] at hu
      simp only [List.map_cons, List.lookup_cons]
      rcases List.mem_cons.mp hb with rfl | hb'
      · simp
      · have hne : ¬ (f b == f c) = true := fun h =>
          hu.1 (List.mem_map.mpr ⟨b, hb', by grind⟩)
        simpa [hne] using ih hu.2 hb'

private theorem Globals.lookup_ofDecls_self {ds : List FuncDecl} (hu : (ds.map FuncDecl.name).Nodup)
    {d : FuncDecl} (hd : d ∈ ds) : (Globals.ofDecls ds).lookup d.name = some d := by
  simpa [Globals.ofDecls] using List.lookup_keyed_self hu hd

private theorem Structs.lookup_ofDecls_self {sds : List StructDecl}
    (hu : (sds.map StructDecl.name).Nodup) {sd : StructDecl} (hd : sd ∈ sds) :
    (Structs.ofDecls sds).lookup sd.name = some sd := by
  simpa [Structs.ofDecls] using List.lookup_keyed_self hu hd

private theorem Inductives.lookup_ofDecls_self {ids : List InductiveDecl}
    (hu : (ids.map InductiveDecl.name).Nodup) {d : InductiveDecl} (hd : d ∈ ids) :
    (Inductives.ofDecls ids).lookup d.name = some d := by
  simpa [Inductives.ofDecls] using List.lookup_keyed_self hu hd

/-- No two declarations share a name. -/
@[expose] public def Program.NamesUnique (p : Program) : Prop :=
  (p.funcDecls.map FuncDecl.name).Nodup

public instance (p : Program) : Decidable p.NamesUnique :=
  inferInstanceAs (Decidable (p.funcDecls.map FuncDecl.name).Nodup)

/-- Turns "`d` is one of `p`'s declarations" into "`d` is callable by name". -/
public theorem Program.lookup_self {p : Program} (hu : p.NamesUnique) {d : FuncDecl}
    (hd : d ∈ p.funcDecls) : p.lookup d.name = some d :=
  Globals.lookup_ofDecls_self hu hd

/-- No two structure declarations share a name. -/
@[expose] public def Program.StructNamesUnique (p : Program) : Prop :=
  (p.structDecls.map StructDecl.name).Nodup

public instance (p : Program) : Decidable p.StructNamesUnique :=
  inferInstanceAs (Decidable (p.structDecls.map StructDecl.name).Nodup)

public theorem Program.lookupStruct_self {p : Program} (hu : p.StructNamesUnique)
    {sd : StructDecl} (hd : sd ∈ p.structDecls) : p.lookupStruct sd.name = some sd :=
  Structs.lookup_ofDecls_self hu hd

/-- No two inductive declarations share a name. -/
@[expose] public def Program.InductiveNamesUnique (p : Program) : Prop :=
  (p.inductiveDecls.map InductiveDecl.name).Nodup

public instance (p : Program) : Decidable p.InductiveNamesUnique :=
  inferInstanceAs (Decidable (p.inductiveDecls.map InductiveDecl.name).Nodup)

public theorem Program.lookupInductive_self {p : Program} (hu : p.InductiveNamesUnique)
    {d : InductiveDecl} (hd : d ∈ p.inductiveDecls) : p.lookupInductive d.name = some d :=
  Inductives.lookup_ofDecls_self hu hd

/-- `sd` has unique field names; a repeated field would be unreachable.  Checked by
`Program.check`. [tag:struct_field_names_unique] -/
@[expose] public def StructDecl.FieldNamesUnique (sd : StructDecl) : Prop :=
  (sd.fields.map Prod.fst).Nodup

public instance (sd : StructDecl) : Decidable sd.FieldNamesUnique :=
  inferInstanceAs (Decidable (sd.fields.map Prod.fst).Nodup)

/-- Turns field membership into the `lookup` that field rules are stated with. -/
public theorem StructDecl.lookup_field_self {sd : StructDecl} (hu : sd.FieldNamesUnique)
    {f : FieldName} {t : Ty} (hf : (f, t) ∈ sd.fields) : sd.fields.lookup f = some t :=
  List.lookup_of_mem hu hf

/-- `d` has unique constructor names; a repeated constructor would be unreachable.  Checked by
`Program.check`. [tag:inductive_constructor_names_unique] -/
@[expose] public def InductiveDecl.CtorNamesUnique (d : InductiveDecl) : Prop :=
  (d.constructors.map Prod.fst).Nodup

public instance (d : InductiveDecl) : Decidable d.CtorNamesUnique :=
  inferInstanceAs (Decidable (d.constructors.map Prod.fst).Nodup)

/-- Turns constructor membership into the `lookup` that constructor rules are stated with. -/
public theorem InductiveDecl.lookup_ctor_self {d : InductiveDecl} (hu : d.CtorNamesUnique)
    {c : CtorName} {ts : List Ty} (hc : (c, ts) ∈ d.constructors) :
    d.constructors.lookup c = some ts :=
  List.lookup_of_mem hu hc

/-- No structure declaration in `p` declares the same field name twice. -/
@[expose] public def Program.FieldNamesUnique (p : Program) : Prop :=
  ∀ sd ∈ p.structDecls, sd.FieldNamesUnique

public instance (p : Program) : Decidable p.FieldNamesUnique :=
  inferInstanceAs (Decidable (∀ sd ∈ p.structDecls, sd.FieldNamesUnique))

/-- No inductive declaration in `p` declares the same constructor name twice. -/
@[expose] public def Program.CtorNamesUnique (p : Program) : Prop :=
  ∀ d ∈ p.inductiveDecls, d.CtorNamesUnique

public instance (p : Program) : Decidable p.CtorNamesUnique :=
  inferInstanceAs (Decidable (∀ d ∈ p.inductiveDecls, d.CtorNamesUnique))
