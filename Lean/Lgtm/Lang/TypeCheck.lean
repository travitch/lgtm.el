module

public import Lgtm.Lang.IR
public import Lgtm.Lang.TypeCheck.Comparable
public import Lgtm.Lang.TypeCheck.Infer
public import Lgtm.Lang.TypeCheck.TypeDecls
public import Lgtm.Lang.TypeCheck.Uniqueness

/-- Check `e` against the expected type `ty` under `ctx`, or describe why it does not check. -/
@[expose] public def Expression.check (td : TypeDecls) (ctx : Context) (e : Expression) (ty : Ty) :
    Except String Unit :=
  (e.inferE td ctx).expect ty "this expression"

@[simp, grind =] public theorem Expression.check_eq_ok {td : TypeDecls} {ctx : Context}
    {e : Expression} {ty : Ty} {u : Unit} :
    e.check td ctx ty = .ok u ↔ e.infer td ctx = some ty := by
  simp [Expression.check, Expression.inferE_eq_ok_iff]

public def Expression.WellTyped (td : TypeDecls) (ctx : Context) (e : Expression) : Prop :=
  ∃ t, e.check td ctx t = .ok ()

/-- Every form determines its own type, so inference is complete. -/
public theorem Expression.wellTyped_iff_infer_isSome (td : TypeDecls) (ctx : Context)
    (e : Expression) : e.WellTyped td ctx ↔ (e.infer td ctx).isSome := by
  simp [Expression.WellTyped, Option.isSome_iff_exists]

/-! ## Globals

The `Globals` table itself is in `Lgtm.Lang.TypeCheck.TypeDecls`. -/

/-- A nullary declaration gets `.fn [] t` rather than `t`: global variables are calls
[ref:globals_are_declarations]. -/
@[expose] public def FuncDecl.ty (d : FuncDecl) : Ty := .fn (d.parameters.map Prod.snd) d.resultType

/-- The context `gs` supplies to bodies. -/
@[expose] public def Globals.types : Globals → Context
  | [] => []
  | (x, d) :: gs => (x, d.ty) :: Globals.types gs

@[simp] public theorem Globals.types_nil : Globals.types [] = [] := by simp [Globals.types]

@[simp] public theorem Globals.types_cons (x : String) (d : FuncDecl) (gs : Globals) :
    Globals.types ((x, d) :: gs) = (x, d.ty) :: Globals.types gs := by simp [Globals.types]

@[simp, grind =] public theorem Globals.lookup_types {gs : Globals} {x : String} :
    (Globals.types gs).lookup x = (gs.lookup x).map FuncDecl.ty := by
  induction gs with
  | nil => rfl
  | cons p gs ih =>
      obtain ⟨k, d⟩ := p
      by_cases h : x == k <;> simp [Globals.types, List.lookup_cons, h, ih]

@[expose] public def FuncDecl.check (d : FuncDecl) (td : TypeDecls) (gs : Globals) : Except String Unit :=
  (d.body.check td (d.parameters ++ Globals.types gs) d.resultType).mapError
    fun m => s!"in the body of '{d.name}': {m}"

public def FuncDecl.WellTyped (d : FuncDecl) (td : TypeDecls) (gs : Globals) : Prop :=
  d.check td gs = .ok ()

@[simp, grind =] public theorem FuncDecl.wellTyped_iff_infer_eq_some {d : FuncDecl} {td : TypeDecls}
    {gs : Globals} :
    d.WellTyped td gs ↔ d.body.infer td (d.parameters ++ Globals.types gs) = some d.resultType := by
  simp [FuncDecl.WellTyped, FuncDecl.check]

/-- Every declaration in `gs` checks under a context holding all of them, itself included, so
globals may be (mutually) recursive.

This is deliberately a condition on syntax only.  A value-level version would have to type each
global's closure, which carries the globals table, which would need typing again: no inductive
relation survives that regress. -/
@[expose] public def Globals.WellTyped (td : TypeDecls) (gs : Globals) : Prop :=
  ∀ x d, gs.lookup x = some d → d.WellTyped td gs

public theorem Globals.wellTyped_nil {td : TypeDecls} : Globals.WellTyped td [] := by
  intro x d hx; simp at hx

public theorem Globals.mem_of_lookup {gs : Globals} {x : String} {d : FuncDecl}
    (h : gs.lookup x = some d) : (x, d) ∈ gs :=
  List.mem_of_lookup h

/-- Stated over membership so a literal table can be discharged entry by entry. -/
public theorem Globals.wellTyped_of_forall {td : TypeDecls} {gs : Globals}
    (h : ∀ p ∈ gs, FuncDecl.WellTyped p.2 td gs) : Globals.WellTyped td gs :=
  fun x d hx => h (x, d) (Globals.mem_of_lookup hx)

/-- Check each declaration of the unnamed list argument under the full table `gs`, stopping at the
first failure. -/
@[expose] public def Globals.checkEach (td : TypeDecls) (gs : Globals) : Globals → Except String Unit
  | [] => .ok ()
  | (_, d) :: ds => do
    d.check td gs
    Globals.checkEach td gs ds

private theorem Globals.checkEach_eq_ok {td : TypeDecls} {gs ds : Globals} :
    Globals.checkEach td gs ds = .ok () ↔ ∀ p ∈ ds, p.2.WellTyped td gs := by
  induction ds with
  | nil => simp [Globals.checkEach]
  | cons p ds ih =>
      obtain ⟨x, d⟩ := p
      simp [Globals.checkEach, FuncDecl.WellTyped, ih]

/-- Decides `Globals.WellTyped` (via `#guard`) even where the kernel cannot reduce
`Expression.infer`. -/
@[expose] public def Globals.check (td : TypeDecls) (gs : Globals) : Except String Unit :=
  Globals.checkEach td gs gs

/-- Only one direction: `check` covers every entry, `WellTyped` only those a lookup reaches. -/
public theorem Globals.wellTyped_of_check {td : TypeDecls} {gs : Globals}
    (h : Globals.check td gs = .ok ()) : Globals.WellTyped td gs :=
  Globals.wellTyped_of_forall fun p hp => Globals.checkEach_eq_ok.mp h p hp

/-! ## Programs

The program's tables are in `Lgtm.Lang.TypeCheck.TypeDecls`; name uniqueness conditions are in
`Lgtm.Lang.TypeCheck.Uniqueness`. -/

/-- The first name a list repeats, for error messages. -/
public def List.firstRepeat : List String → Option String
  | [] => none
  | n :: ns => if ns.contains n then some n else List.firstRepeat ns

/-- Error message naming the struct and the repeated field. -/
public def Program.fieldNamesProblem (p : Program) : String :=
  match p.structDecls.findSome? fun sd =>
      (List.firstRepeat (sd.fields.map Prod.fst)).map fun f => (sd.name, f) with
  | some (name, f) => s!"struct '{name}' declares the field '{f}' twice"
  | none => "a struct declares a field twice"

/-- Error message naming the inductive and the repeated constructor. -/
public def Program.ctorNamesProblem (p : Program) : String :=
  match p.inductiveDecls.findSome? fun d =>
      (List.firstRepeat (d.constructors.map Prod.fst)).map fun c => (d.name, c) with
  | some (name, c) => s!"inductive '{name}' declares the constructor '{c}' twice"
  | none => "an inductive declares a constructor twice"

/-- Check a whole program: field and constructor names are unique per declaration
([ref:struct_field_names_unique], [ref:inductive_constructor_names_unique]), and every function
declaration checks.  Uniqueness is a condition on declarations, so it is checked here rather than
in `Expression.infer`.  Uniqueness of top-level names is not checked here. -/
@[expose] public def Program.check (p : Program) : Except String Unit :=
  if p.FieldNamesUnique then
    if p.CtorNamesUnique then Globals.check p.typeDecls p.globals
    else .error p.ctorNamesProblem
  else .error p.fieldNamesProblem

@[expose] public def Program.WellTyped (p : Program) : Prop :=
  Globals.WellTyped p.typeDecls p.globals

public theorem Program.wellTyped_of_check {p : Program} (h : p.check = .ok ()) : p.WellTyped := by
  simp only [Program.check] at h
  split at h
  · split at h
    · exact Globals.wellTyped_of_check h
    · simp at h
  · simp at h

public theorem Program.fieldNamesUnique_of_check {p : Program} (h : p.check = .ok ()) :
    p.FieldNamesUnique := by
  simp only [Program.check] at h
  split at h
  · assumption
  · simp at h

public theorem Program.ctorNamesUnique_of_check {p : Program} (h : p.check = .ok ()) :
    p.CtorNamesUnique := by
  simp only [Program.check] at h
  split at h
  · split at h
    · assumption
    · simp at h
  · simp at h

public theorem Program.wellTyped_decl {p : Program} (hp : p.WellTyped) (hu : p.NamesUnique)
    {d : FuncDecl} (hd : d ∈ p.funcDecls) : d.WellTyped p.typeDecls p.globals :=
  hp d.name d (Program.lookup_self hu hd)
