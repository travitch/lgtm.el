module

public import Lgtm.Lang.IR

/-! # Declaration tables

Association lists from names to declarations, one per kind of declaration, and their projections
from a `Program`.  Nothing here checks anything. -/

/-- The structure types in scope, keyed by name. -/
public abbrev Structs := List (String × StructDecl)

@[expose] public def Structs.ofDecls (sds : List StructDecl) : Structs :=
  sds.map fun s => (s.name, s)

@[simp] public theorem Structs.ofDecls_nil : Structs.ofDecls [] = [] := by simp [Structs.ofDecls]

@[simp] public theorem Structs.ofDecls_cons (s : StructDecl) (sds : List StructDecl) :
    Structs.ofDecls (s :: sds) = (s.name, s) :: Structs.ofDecls sds := by simp [Structs.ofDecls]

/-- The inductive types in scope, keyed by name. -/
public abbrev Inductives := List (String × InductiveDecl)

@[expose] public def Inductives.ofDecls (ids : List InductiveDecl) : Inductives :=
  ids.map fun d => (d.name, d)

@[simp] public theorem Inductives.ofDecls_nil : Inductives.ofDecls [] = [] := by
  simp [Inductives.ofDecls]

@[simp] public theorem Inductives.ofDecls_cons (d : InductiveDecl) (ids : List InductiveDecl) :
    Inductives.ofDecls (d :: ids) = (d.name, d) :: Inductives.ofDecls ids := by
  simp [Inductives.ofDecls]

/-- The type declarations in scope in a program. -/
public structure TypeDecls where
  ss : Structs := []
  is : Inductives := []
  deriving Repr

/-! ## Globals

[tag:globals_are_declarations] A `Globals` is a table of *declarations*, not values: every global
is a function, and a global variable is a nullary function called as `g()`.  This is what allows
recursion: a body is checked against a context listing every entry, its own included, whereas a
table of values would have to exist before anything could mention it. -/

/-- The function declarations in scope, keyed by name. -/
public abbrev Globals := List (String × FuncDecl)

@[expose] public def Globals.ofDecls (ds : List FuncDecl) : Globals := ds.map fun d => (d.name, d)

@[simp] public theorem Globals.ofDecls_nil : Globals.ofDecls [] = [] := by simp [Globals.ofDecls]

@[simp] public theorem Globals.ofDecls_cons (d : FuncDecl) (ds : List FuncDecl) :
    Globals.ofDecls (d :: ds) = (d.name, d) :: Globals.ofDecls ds := by simp [Globals.ofDecls]

/-! ## Programs

The tables below are derived from a `Program`'s declaration lists rather than stored, so a
declaration is always keyed by its own name. -/

@[expose] public def Program.globals (p : Program) : Globals := Globals.ofDecls p.funcDecls

@[expose] public def Program.structs (p : Program) : Structs := Structs.ofDecls p.structDecls

@[expose] public def Program.inductives (p : Program) : Inductives :=
  Inductives.ofDecls p.inductiveDecls

/-- The type declarations `p` is checked and evaluated against.  A new kind of type declaration in
`Program` is added here. -/
@[expose] public def Program.typeDecls (p : Program) : TypeDecls where
  ss := p.structs
  is := p.inductives

@[expose] public def Program.lookup (p : Program) (x : String) : Option FuncDecl :=
  p.globals.lookup x

@[expose] public def Program.lookupStruct (p : Program) (name : String) : Option StructDecl :=
  p.structs.lookup name

@[expose] public def Program.lookupInductive (p : Program) (name : String) : Option InductiveDecl :=
  p.inductives.lookup name
