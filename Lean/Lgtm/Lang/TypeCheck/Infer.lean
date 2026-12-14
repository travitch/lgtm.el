module

public import Lgtm.Lang.IR
public import Lgtm.Lang.TypeCheck.Comparable
public import Lgtm.Lang.Prim.Scheme
public import Lgtm.Lang.TypeCheck.TypeDecls

/-! # Inference

`Expression.inferE` infers a type or returns an error message.  `Expression.infer` drops the
message; the rest of the development is stated over it, via one `simp` inversion lemma per form.

The walks are exposed so the kernel can decide literal goals by running them (as
`modelProgram.check_eq_ok` does).  In proofs, use the inversion lemmas rather than unfolding
`inferE`. -/

/-- The types of the variables in scope, innermost binding first. -/
public abbrev Context :=
  List (String × Ty)

public theorem Context.lookup_append {ctx₁ ctx₂ : Context} {x : String} :
    (ctx₁ ++ ctx₂).lookup x =
      match ctx₁.lookup x with
      | some t => some t
      | none => ctx₂.lookup x := by
  induction ctx₁ with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨k, t⟩ := p
    by_cases h : x == k <;> simp [List.lookup_cons, h, ih]

/-- The type shared by every element, or `none` if they differ or the list is empty.  Used for
`indMatch` alternatives. -/
@[expose] public def Ty.common : List Ty → Option Ty
  | [] => none
  | t :: ts => if ts.all (· == t) then some t else none

@[simp, grind =]
public theorem Ty.common_eq_some {ts : List Ty} {t : Ty} :
    Ty.common ts = some t ↔ ts ≠ [] ∧ ∀ t' ∈ ts, t' = t := by
  cases ts with
  | nil => simp [Ty.common]
  | cons t₀ ts =>
    constructor
    · intro h
      simp only [Ty.common] at h
      split at h
      · next hall =>
          obtain rfl : t₀ = t := Option.some.inj h
          refine ⟨by simp, fun t' ht' => ?_⟩
          rcases List.mem_cons.mp ht' with rfl | ht'
          · rfl
          · simpa using List.all_eq_true.mp hall t' ht'
      · simp at h
    · rintro ⟨-, hall⟩
      obtain rfl : t₀ = t := hall t₀ (by simp)
      have hcond : (ts.all (· == t₀)) = true :=
        List.all_eq_true.mpr fun t' ht' => by simp [hall t' (List.mem_cons_of_mem _ ht')]
      simp [Ty.common, hcond]

/-! `List.lookup` facts for association lists with the same key sequence, as a struct's field
types, field expressions and field values are. -/

public theorem List.lookup_isSome_congr {α β γ : Type} [BEq α] {as : List (α × β)}
    {bs : List (α × γ)} (h : as.map Prod.fst = bs.map Prod.fst) (k : α) :
    (as.lookup k).isSome = (bs.lookup k).isSome := by
  induction as generalizing bs with
  | nil => cases bs <;> simp_all
  | cons p as ih =>
    cases bs with
    | nil => simp at h
    | cons q bs =>
      obtain ⟨ka, a⟩ := p
      obtain ⟨kb, b⟩ := q
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      by_cases hk : k == ka <;> simp [List.lookup_cons, hk, ih h]

/-- Bridges `List.Perm` facts on keys (e.g. `Expression.altsExhaustive`) to `lookup`. -/
private theorem List.lookup_isSome_iff_mem_keys {α β : Type} [BEq α] [LawfulBEq α]
    {l : List (α × β)} {k : α} : (l.lookup k).isSome ↔ k ∈ l.map Prod.fst := by
  simp only [List.lookup_isSome_iff, List.mem_map]
  grind

/-- Turns a premise over `List.zip` (as in `Eval`'s struct rules) into one about a `lookup`. -/
public theorem List.mem_zip_of_lookup {α β γ : Type} [BEq α] [LawfulBEq α] {as : List (α × β)}
    {bs : List (α × γ)} {k : α} {b : β} {c : γ} (h : as.map Prod.fst = bs.map Prod.fst)
    (hb : as.lookup k = some b) (hc : bs.lookup k = some c) : ((k, b), (k, c)) ∈ as.zip bs := by
  induction as generalizing bs with
  | nil => simp at hb
  | cons p as ih =>
    cases bs with
    | nil => simp at h
    | cons q bs =>
      obtain ⟨ka, a⟩ := p
      obtain ⟨kb, b'⟩ := q
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      rw [List.lookup_cons] at hb hc
      by_cases hk : k == ka
      · obtain rfl : k = ka := by grind
        simp only [hk] at hb hc
        simp_all
      · simp only [hk] at hb hc
        exact List.mem_cons_of_mem _ (ih h hb hc)

/-- Positional counterpart of `List.mem_zip_of_lookup`, used for `tupleGet`. -/
public theorem List.mem_zip_of_getElem? {α β : Type} {as : List α} {bs : List β} {i : Nat} {a : α}
    {b : β} (ha : as[i]? = some a) (hb : bs[i]? = some b) : (a, b) ∈ as.zip bs :=
  List.mem_of_getElem? (i := i) (by simp [List.zip, List.getElem?_zipWith, ha, hb])

public theorem List.mem_of_lookup {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {k : α}
    {b : β} (h : l.lookup k = some b) : (k, b) ∈ l := by
  induction l with
  | nil => simp at h
  | cons p l ih =>
    obtain ⟨k', b'⟩ := p
    rw [List.lookup_cons] at h
    split at h
    · obtain rfl : k = k' := by grind
      obtain rfl : b = b' := by grind
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h)

/-! ## Exhaustiveness

A condition on the whole alternative list, so it is separate from the per-alternative walk
`Expression.inferAlts`. -/

/-- The alternatives' constructor names are a permutation of the declared ones: exhaustive, with no
duplicates. -/
@[expose]
public def Expression.altsExhaustive (cs : List (CtorName × List Ty))
    (alts : List (CtorName × List String × Expression)) : Bool :=
  (alts.map Prod.fst).isPerm (cs.map Prod.fst)

public theorem Expression.altsExhaustive_eq_true {cs : List (CtorName × List Ty)}
    {alts : List (CtorName × List String × Expression)} :
    Expression.altsExhaustive cs alts = true ↔ (alts.map Prod.fst).Perm (cs.map Prod.fst) := by
  simp [Expression.altsExhaustive, List.isPerm_iff]

/-- Stated over `lookup`, as `Eval.EIndMatch` and `Value.HasType` read both lists. -/
public theorem Expression.lookup_isSome_of_altsExhaustive {cs : List (CtorName × List Ty)}
    {alts : List (CtorName × List String × Expression)}
    (h : Expression.altsExhaustive cs alts = true) {c : CtorName} (hc : (cs.lookup c).isSome) :
    (alts.lookup c).isSome :=
  List.lookup_isSome_iff_mem_keys.mpr
    ((Expression.altsExhaustive_eq_true.mp h).mem_iff.mpr (List.lookup_isSome_iff_mem_keys.mp hc))

public theorem Expression.alts_nodup_of_altsExhaustive {cs : List (CtorName × List Ty)}
    {alts : List (CtorName × List String × Expression)} (hu : (cs.map Prod.fst).Nodup)
    (h : Expression.altsExhaustive cs alts = true) : (alts.map Prod.fst).Nodup :=
  (Expression.altsExhaustive_eq_true.mp h).nodup_iff.mpr hu

/-! ## Completeness

A condition on a `structNew`'s whole field list, separate from `Expression.inferFields` as
exhaustiveness is from `Expression.inferAlts`. -/

/-- The given fields `fts` are the declared fields `fs`, each once, at the declared type, in any
order: the names are a permutation, and each field's type matches by name, not position.  A
repeated field breaks the permutation. -/
@[expose]
public def Expression.fieldsComplete (fs fts : List (FieldName × Ty)) : Bool :=
  (fts.map Prod.fst).isPerm (fs.map Prod.fst) && fts.all fun p => fs.lookup p.1 == some p.2

public theorem Expression.fieldsComplete_eq_true {fs fts : List (FieldName × Ty)} :
    Expression.fieldsComplete fs fts = true ↔
      (fts.map Prod.fst).Perm (fs.map Prod.fst) ∧ ∀ p ∈ fts, fs.lookup p.1 = some p.2 := by
  simp [Expression.fieldsComplete, List.isPerm_iff]

/-- Discharges the name half of `Value.HasType`'s struct case. -/
public theorem Expression.lookup_isSome_of_fieldsComplete {fs fts : List (FieldName × Ty)}
    (h : Expression.fieldsComplete fs fts = true) (f : FieldName) :
    (fs.lookup f).isSome = (fts.lookup f).isSome :=
  Bool.eq_iff_iff.mpr <| by
    rw [List.lookup_isSome_iff_mem_keys, List.lookup_isSome_iff_mem_keys]
    exact ((Expression.fieldsComplete_eq_true.mp h).1.mem_iff).symm

/-! ## Combinators

The `expect` combinators take the name of a position and build the message only on failure, so a
well-typed program builds no strings.  A subexpression's error is passed through unchanged, so the
reported error is the innermost one [tag:infer_innermost_error]. -/

/-- The message is a thunk so the success path builds no string. -/
@[expose] public def Except.ofOption {α : Type} (o : Option α) (err : Unit → String) : Except String α :=
  match o with
  | some a => .ok a
  | none => .error (err ())

/-- Require type `t`.  `what` names the position, e.g. `the left operand of `+``. -/
@[expose] public def Except.expect (r : Except String Ty) (t : Ty) (what : String) : Except String Unit :=
  match r with
  | .error m => .error m
  | .ok t' => if t' == t then .ok () else .error s!"{what} has type {t'} where {t} was expected"

/-- The first index where two type lists differ, with both types there. -/
@[expose] public def Ty.firstMismatch : Nat → List Ty → List Ty → Option (Nat × Ty × Ty)
  | _, [], _ => none
  | _, _, [] => none
  | i, t :: ts, t' :: ts' => if t' == t then Ty.firstMismatch (i + 1) ts ts' else some (i, t, t')

private theorem Ty.firstMismatch_eq_none {ts ts' : List Ty} (h : ts'.length = ts.length) (i : Nat) :
    Ty.firstMismatch i ts ts' = none ↔ ts' = ts := by
  induction ts generalizing ts' i with
  | nil => cases ts' <;> simp_all [Ty.firstMismatch]
  | cons t ts ih =>
    cases ts' with
    | nil => simp at h
    | cons t' ts' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      by_cases ht : t' == t <;> simp [Ty.firstMismatch, ht, ih h] <;> grind

/-- Require types `ts`, in order.  Arity is checked first since there is no partial application
[ref:no_partial_application], then the first mismatching argument. -/
@[expose] public def Except.expectAll (r : Except String (List Ty)) (ts : List Ty) (what : String) :
    Except String Unit :=
  match r with
  | .error m => .error m
  | .ok ts' =>
    if ts'.length != ts.length then
      .error s!"{what} takes {ts.length} argument(s), but was given {ts'.length}"
    else
      match Ty.firstMismatch 0 ts ts' with
      | some (i, t, t') =>
        .error s!"argument {i + 1} of {what} has type {t'} where {t} was expected"
      | none => .ok ()

/-! Success lemmas for the combinators, used by the inversion lemmas. -/

@[simp, grind =]
public theorem Except.toOption_eq_some_iff {ε α : Type} {x : Except ε α} {a : α} :
    x.toOption = some a ↔ x = .ok a := by cases x <;> simp [Except.toOption]

@[simp, grind =]
public theorem Except.toOption_ok {ε α : Type} {a : α} :
    (Except.ok a : Except ε α).toOption = some a :=
  rfl

@[simp, grind =]
public theorem Except.toOption_error {ε α : Type} {err : ε} :
    (Except.error err : Except ε α).toOption = (none : Option α) :=
  rfl

@[simp, grind =]
public theorem Except.toOption_ofOption {α : Type} {o : Option α} {err : Unit → String} :
    (Except.ofOption o err).toOption = o := by cases o <;> rfl

@[simp, grind =]
public theorem Except.ofOption_eq_ok {α : Type} {o : Option α} {err : Unit → String} {a : α} :
    Except.ofOption o err = .ok a ↔ o = some a := by cases o <;> simp [Except.ofOption]

@[simp, grind =]
public theorem Except.mapError_eq_ok {ε ε' α : Type} {f : ε → ε'} {x : Except ε α} {a : α} :
    x.mapError f = .ok a ↔ x = .ok a := by cases x <;> simp [Except.mapError]

@[simp, grind =]
public theorem Except.bind_eq_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by cases x <;> simp [Bind.bind, Except.bind]

/-- Collapses the `∃` left by a `do` over the combinators. -/
@[simp]
public theorem Except.exists_eq_ok_unit {ε : Type} {x : Except ε Unit} :
    (∃ u, x = .ok u) ↔ x = .ok () := by grind

@[simp, grind =]
public theorem Except.expect_eq_ok {r : Except String Ty} {t : Ty} {what : String} {u : Unit} :
    r.expect t what = .ok u ↔ r = .ok t := by cases r <;> simp [Except.expect]

@[simp, grind =]
public theorem Except.expectAll_eq_ok {r : Except String (List Ty)} {ts : List Ty} {what : String}
    {u : Unit} : r.expectAll ts what = .ok u ↔ r = .ok ts := by
  cases r with
  | error m => simp [Except.expectAll]
  | ok ts' =>
    simp only [Except.expectAll, Except.ok.injEq]
    split
    · grind
    · next h =>
        have hlen : ts'.length = ts.length := by grind
        split <;> grind [Ty.firstMismatch_eq_none]

/-! ## Error messages

Messages for list-level conditions.  They run only after the condition has failed and decide
nothing; each is total, with a generic fallback. -/

/-- The first given field the declaration lacks, or has at a different type. -/
public def Expression.fieldProblem (name : String) (fs fts : List (FieldName × Ty)) : String :=
  match fts.find? fun p => fs.lookup p.1 != some p.2 with
  | some (f, t) =>
    match fs.lookup f with
    | some t' => s!"field '{f}' of struct '{name}' has type {t'}, but was given {t}"
    | none => s!"struct '{name}' has no field named '{f}'"
  | none => s!"the fields given are not the fields of struct '{name}'"

/-- Why `Expression.fieldsComplete` failed: a wrong, missing or repeated field. -/
public def Expression.fieldsProblem (name : String) (fs fts : List (FieldName × Ty)) : String :=
  if fts.any fun p => fs.lookup p.1 != some p.2 then Expression.fieldProblem name fs fts
  else
    match fs.find? fun p => !(fts.map Prod.fst).contains p.1 with
    | some (f, _) => s!"struct '{name}' is missing field '{f}'"
    | none => s!"a field of struct '{name}' is given more than once"

/-- Why `Expression.altsExhaustive` failed: an unknown, missing or repeated constructor. -/
public def Expression.altsProblem (name : String) (cs : List (CtorName × List Ty))
    (alts : List (CtorName × List String × Expression)) : String :=
  match alts.find? fun a => !(cs.map Prod.fst).contains a.1 with
  | some a => s!"'{a.1}' is not a constructor of inductive '{name}'"
  | none =>
    match cs.find? fun c => !(alts.map Prod.fst).contains c.1 with
    | some c => s!"this match has no alternative for constructor '{c.1}' of inductive '{name}'"
    | none => s!"this match has two alternatives for one constructor of inductive '{name}'"

/-- Why `Ty.common` failed on a match's alternative types. -/
public def Expression.commonProblem (rs : List Ty) : String :=
  match rs with
  | [] => "this match has no alternatives, so there is no type for it to have"
  | _ => s!"the alternatives of this match have types {Ty.renderGroup rs}, which differ"

mutual
/-- Infer the type of `e` under `ctx`, or describe why it has none [ref:infer_innermost_error]. -/
@[expose] public def Expression.inferE (td : TypeDecls) (ctx : Context) : Expression → Except String Ty
  | .lam ps body => do
    let r ← body.inferE td (ps ++ ctx)
    .ok (.fn (ps.map Prod.snd) r)
  | .app f args =>
    match f.inferE td ctx with
    | .ok (.fn ps r) => do
      (Expression.inferListE td ctx args).expectAll ps "this call"
      .ok r
    | .ok t => .error s!"a call needs a function, but what is applied here has type {t}"
    | .error m => .error m
  | .boolLit _ => .ok .bool
  | .ite c thn els => do
    (c.inferE td ctx).expect .bool "the condition of an `if`"
    let t ← thn.inferE td ctx
    (els.inferE td ctx).expect t "the `else` branch of an `if`"
    .ok t
  | .boolAnd l r => do
    (l.inferE td ctx).expect .bool "the left operand of `&&`"
    (r.inferE td ctx).expect .bool "the right operand of `&&`"
    .ok .bool
  | .boolOr l r => do
    (l.inferE td ctx).expect .bool "the left operand of `||`"
    (r.inferE td ctx).expect .bool "the right operand of `||`"
    .ok .bool
  | .boolNot e => do
    (e.inferE td ctx).expect .bool "the operand of `not`"
    .ok .bool
  | .equals l r => do
    let t ← l.inferE td ctx
    (r.inferE td ctx).expect t "the right operand of `==`"
    if Ty.comparable td t then
      .ok .bool
    else
      .error s!"values of type {t} cannot be compared, so `==` does not apply to them"
  | .lt l r => do
    let t ← l.inferE td ctx
    (r.inferE td ctx).expect t "the right operand of `<`"
    if Ty.orderable t then
      .ok .bool
    else
      .error s!"values of type {t} cannot be ordered, so `<` does not apply to them"
  | .le l r => do
    let t ← l.inferE td ctx
    (r.inferE td ctx).expect t "the right operand of `<=`"
    if Ty.orderable t then
      .ok .bool
    else
      .error s!"values of type {t} cannot be ordered, so `<=` does not apply to them"
  | .let_ x e body => do
    let t ← e.inferE td ctx
    body.inferE td ((x, t) :: ctx)
  | .varRef x => Except.ofOption (ctx.lookup x) fun _ => s!"no variable named '{x}' is in scope"
  | .structNew name fes => do
    let sd ← Except.ofOption (td.ss.lookup name) fun _ => s!"no struct named '{name}' is declared"
    let fts ← Expression.inferFieldsE td ctx fes
    if Expression.fieldsComplete sd.fields fts then
      .ok (.struct name)
    else
      .error (Expression.fieldsProblem name sd.fields fts)
  | .structGet e f =>
    match e.inferE td ctx with
    | .ok (.struct name) => do
      let sd ← Except.ofOption (td.ss.lookup name) fun _ => s!"no struct named '{name}' is declared"
      Except.ofOption (sd.fields.lookup f) fun _ => s!"struct '{name}' has no field named '{f}'"
    | .ok t => .error s!"a field read needs a struct, but what is read here has type {t}"
    | .error m => .error m
  | .structUpdate e fes =>
    match e.inferE td ctx with
    | .ok (.struct name) => do
      let sd ← Except.ofOption (td.ss.lookup name) fun _ => s!"no struct named '{name}' is declared"
      let fts ← Expression.inferFieldsE td ctx fes
      if fts.isEmpty then
        .error s!"a struct update must rebind at least one field of struct '{name}'"
      else if fts.all fun p => sd.fields.lookup p.1 == some p.2 then
        .ok (.struct name)
      else
        .error (Expression.fieldProblem name sd.fields fts)
    | .ok t => .error s!"a struct update needs a struct, but what is updated here has type {t}"
    | .error m => .error m
  | .indNew name c args => do
    let d ← Except.ofOption (td.is.lookup name) fun _ => s!"no inductive named '{name}' is declared"
    let ts ←
      Except.ofOption (d.constructors.lookup c) fun _ =>
          s!"inductive '{name}' has no constructor named '{c}'"
    (Expression.inferListE td ctx args).expectAll ts s!"constructor '{c}' of inductive '{name}'"
    .ok (.ind name)
  | .indMatch scrut alts =>
    match scrut.inferE td ctx with
    | .ok (.ind name) => do
      let d ←
        Except.ofOption (td.is.lookup name) fun _ => s!"no inductive named '{name}' is declared"
      if !Expression.altsExhaustive d.constructors alts then
        .error (Expression.altsProblem name d.constructors alts)
      else
        do
          let rs ← Expression.inferAltsE td ctx d.constructors alts
          Except.ofOption (Ty.common rs) fun _ => Expression.commonProblem rs
    | .ok t => .error s!"a match needs a value of an inductive type, but its scrutinee has type {t}"
    | .error m => .error m
  | .intLit _ => .ok .int
  | .plus l r => do
    (l.inferE td ctx).expect .int "the left operand of `+`"
    (r.inferE td ctx).expect .int "the right operand of `+`"
    .ok .int
  | .minus l r => do
    (l.inferE td ctx).expect .int "the left operand of `-`"
    (r.inferE td ctx).expect .int "the right operand of `-`"
    .ok .int
  | .stringLit _ => .ok .string
  | .optionNone t => .ok (.option t)
  | .optionSome e => do
    let t ← e.inferE td ctx
    .ok (.option t)
  | .optionMatch scrut nbody x sbody =>
    match scrut.inferE td ctx with
    | .ok (.option t) => do
      let r ← nbody.inferE td ctx
      (sbody.inferE td ((x, t) :: ctx)).expect r "the `some` case of an option match"
      .ok r
    | .ok t => .error s!"an option match needs an option, but its scrutinee has type {t}"
    | .error m => .error m
  | .exceptOk et e => do
    let t ← e.inferE td ctx
    .ok (.except et t)
  | .exceptError ot e => do
    let t ← e.inferE td ctx
    .ok (.except t ot)
  | .exceptMatch scrut x ebody y obody =>
    match scrut.inferE td ctx with
    | .ok (.except et ot) => do
      let r ← ebody.inferE td ((x, et) :: ctx)
      (obody.inferE td ((y, ot) :: ctx)).expect r "the `ok` case of an except match"
      .ok r
    | .ok t => .error s!"an except match needs an except, but its scrutinee has type {t}"
    | .error m => .error m
  | .listNil t => .ok (.list t)
  | .listCons hd tl => do
    let t ← hd.inferE td ctx
    (tl.inferE td ctx).expect (.list t) "the tail of a `::`"
    .ok (.list t)
  | .listMatch scrut nbody hd tl cbody =>
    match scrut.inferE td ctx with
    | .ok (.list t) => do
      let r ← nbody.inferE td ctx
      (cbody.inferE td ((hd, t) :: (tl, .list t) :: ctx)).expect r "the `::` case of a list match"
      .ok r
    | .ok t => .error s!"a list match needs a list, but its scrutinee has type {t}"
    | .error m => .error m
  | .tupleNew es => do
    let ts ← Expression.inferListE td ctx es
    .ok (.tuple ts)
  | .tupleGet e i =>
    match e.inferE td ctx with
    | .ok (.tuple ts) =>
      Except.ofOption ts[i]? fun _ => s!"a tuple of type {Ty.tuple ts} has no element at index {i}"
    | .ok t => .error s!"`t.{i}` needs a tuple, but what is read here has type {t}"
    | .error m => .error m
  | .unreachable t _ => .ok t
  | .prim r tys args => do
    let sig ← Except.ofOption r.sig? fun _ => s!"no primitive named '{r.name}' is declared"
    let ts ← Expression.inferListE td ctx args
    sig.scheme.apply td sig.name tys ts
@[expose] public def Expression.inferListE (td : TypeDecls) (ctx : Context) :
    List Expression → Except String (List Ty)
  | [] => .ok []
  | e :: es => do
    let t ← e.inferE td ctx
    let ts ← Expression.inferListE td ctx es
    .ok (t :: ts)
/-- Infer each field's type, as an association list in the order given. -/
@[expose] public def Expression.inferFieldsE (td : TypeDecls) (ctx : Context) :
    List (FieldName × Expression) → Except String (List (FieldName × Ty))
  | [] => .ok []
  | (f, e) :: fes => do
    let t ← (e.inferE td ctx).mapError fun m => s!"in field '{f}': {m}"
    let fts ← Expression.inferFieldsE td ctx fes
    .ok ((f, t) :: fts)
/-- Infer each alternative's type, in order.  Each alternative must name a constructor in `cs` and
bind one name per value it carries. -/
@[expose] public def Expression.inferAltsE (td : TypeDecls) (ctx : Context) (cs : List (CtorName × List Ty)) :
    List (CtorName × List String × Expression) → Except String (List Ty)
  | [] => .ok []
  | (c, xs, body) :: alts => do
    let ts ←
      Except.ofOption (cs.lookup c) fun _ =>
          s!"'{c}' is not a constructor of the type being matched on"
    if xs.length != ts.length then
      .error
          s!"the alternative for '{c}' binds {xs.length} name(s), but '{c}' carries \
        {ts.length} value(s)"
    else
      do
        let t ←
          (body.inferE td (xs.zip ts ++ ctx)).mapError fun m =>
              s!"in the alternative for '{c}': {m}"
        let rs ← Expression.inferAltsE td ctx cs alts
        .ok (t :: rs)
end

/-! ## Inference without messages

The `Option`-valued forms the rest of the development is stated over. -/

@[expose] public def Expression.infer (td : TypeDecls) (ctx : Context) (e : Expression) : Option Ty :=
  (e.inferE td ctx).toOption

public def Expression.inferList (td : TypeDecls) (ctx : Context) (es : List Expression) :
    Option (List Ty) :=
  (Expression.inferListE td ctx es).toOption

public def Expression.inferFields (td : TypeDecls) (ctx : Context)
    (fes : List (FieldName × Expression)) : Option (List (FieldName × Ty)) :=
  (Expression.inferFieldsE td ctx fes).toOption

public def Expression.inferAlts (td : TypeDecls) (ctx : Context) (cs : List (CtorName × List Ty))
    (alts : List (CtorName × List String × Expression)) : Option (List Ty) :=
  (Expression.inferAltsE td ctx cs alts).toOption

public theorem Expression.inferE_eq_ok_iff {td : TypeDecls} {ctx : Context} {e : Expression}
    {t : Ty} : e.inferE td ctx = .ok t ↔ e.infer td ctx = some t := by simp [Expression.infer]

/-! Inversion lemmas for `infer`, one per form.  As `simp` lemmas they decompose a typing
hypothesis into premises about subterms, which unfolding `infer` would not. -/

@[simp, grind =]
public theorem Expression.infer_varRef {td : TypeDecls} {ctx : Context} {x : String} :
    (Expression.varRef x).infer td ctx = ctx.lookup x := by
  cases h : ctx.lookup x <;> simp [Expression.infer, Expression.inferE, h]

@[simp, grind =]
public theorem Expression.infer_boolLit {td : TypeDecls} {ctx : Context} {b : Bool} :
    (Expression.boolLit b).infer td ctx = some .bool := by
  simp [Expression.infer, Expression.inferE]

@[simp, grind =]
public theorem Expression.infer_intLit {td : TypeDecls} {ctx : Context} {i : Int} :
    (Expression.intLit i).infer td ctx = some .int := by simp [Expression.infer, Expression.inferE]

@[simp, grind =]
public theorem Expression.infer_stringLit {td : TypeDecls} {ctx : Context} {s : String} :
    (Expression.stringLit s).infer td ctx = some .string := by
  simp [Expression.infer, Expression.inferE]

/-- [tag:annotations_unchecked] Type annotations (here and on `optionNone`, `exceptOk`, etc.) are not
checked against `td`: an undeclared name is accepted.  Only forms that build a declared type's value
consult the table. -/
@[simp, grind =]
public theorem Expression.infer_listNil {td : TypeDecls} {ctx : Context} {t : Ty} :
    (Expression.listNil t).infer td ctx = some (.list t) := by
  simp [Expression.infer, Expression.inferE]

@[simp, grind =]
public theorem Expression.infer_optionNone {td : TypeDecls} {ctx : Context} {t : Ty} :
    (Expression.optionNone t).infer td ctx = some (.option t) := by
  simp [Expression.infer, Expression.inferE]

@[simp, grind =]
public theorem Expression.infer_plus_eq_some {td : TypeDecls} {ctx : Context} {l r : Expression}
    {t : Ty} :
    (Expression.plus l r).infer td ctx = some t ↔
      l.infer td ctx = some .int ∧ r.infer td ctx = some .int ∧ t = .int := by
  simp [Expression.infer, Expression.inferE]
  grind

@[simp, grind =]
public theorem Expression.infer_minus_eq_some {td : TypeDecls} {ctx : Context} {l r : Expression}
    {t : Ty} :
    (Expression.minus l r).infer td ctx = some t ↔
      l.infer td ctx = some .int ∧ r.infer td ctx = some .int ∧ t = .int := by
  simp [Expression.infer, Expression.inferE]
  grind

@[simp, grind =]
public theorem Expression.infer_listCons_eq_some {td : TypeDecls} {ctx : Context} {hd tl : Expression}
    {t : Ty} :
    (Expression.listCons hd tl).infer td ctx = some t ↔
      ∃ t', hd.infer td ctx = some t' ∧ tl.infer td ctx = some (.list t') ∧ t = .list t' := by
  simp [Expression.infer, Expression.inferE]
  grind

/-- The head is bound in front of the tail, so if `hd = tl` the name refers to the head. -/
@[simp, grind =]
public theorem Expression.infer_listMatch_eq_some {td : TypeDecls} {ctx : Context}
    {scrut nbody cbody : Expression} {hd tl : String} {t : Ty} :
    (Expression.listMatch scrut nbody hd tl cbody).infer td ctx = some t ↔
      ∃ t',
        scrut.infer td ctx = some (.list t') ∧
          nbody.infer td ctx = some t ∧
            cbody.infer td ((hd, t') :: (tl, .list t') :: ctx) = some t := by
  simp only [Expression.infer, Expression.inferE, Except.toOption_eq_some_iff]
  split <;> simp_all

@[simp, grind =]
public theorem Expression.infer_optionSome_eq_some {td : TypeDecls} {ctx : Context} {e : Expression}
    {t : Ty} :
    (Expression.optionSome e).infer td ctx = some t ↔
      ∃ t', e.infer td ctx = some t' ∧ t = .option t' := by
  simp [Expression.infer, Expression.inferE]
  grind

@[simp, grind =]
public theorem Expression.infer_optionMatch_eq_some {td : TypeDecls} {ctx : Context}
    {scrut nbody sbody : Expression} {x : String} {t : Ty} :
    (Expression.optionMatch scrut nbody x sbody).infer td ctx = some t ↔
      ∃ t',
        scrut.infer td ctx = some (.option t') ∧
          nbody.infer td ctx = some t ∧ sbody.infer td ((x, t') :: ctx) = some t := by
  simp only [Expression.infer, Expression.inferE, Except.toOption_eq_some_iff]
  split <;> simp_all

/-- The annotation gives the error type. -/
@[simp, grind =]
public theorem Expression.infer_exceptOk_eq_some {td : TypeDecls} {ctx : Context} {et : Ty}
    {e : Expression} {t : Ty} :
    (Expression.exceptOk et e).infer td ctx = some t ↔
      ∃ t', e.infer td ctx = some t' ∧ t = .except et t' := by
  simp [Expression.infer, Expression.inferE]
  grind

/-- The annotation gives the success type. -/
@[simp, grind =]
public theorem Expression.infer_exceptError_eq_some {td : TypeDecls} {ctx : Context} {ot : Ty}
    {e : Expression} {t : Ty} :
    (Expression.exceptError ot e).infer td ctx = some t ↔
      ∃ e', e.infer td ctx = some e' ∧ t = .except e' ot := by
  simp [Expression.infer, Expression.inferE]
  grind

@[simp, grind =]
public theorem Expression.infer_exceptMatch_eq_some {td : TypeDecls} {ctx : Context}
    {scrut ebody obody : Expression} {x y : String} {t : Ty} :
    (Expression.exceptMatch scrut x ebody y obody).infer td ctx = some t ↔
      ∃ et ot,
        scrut.infer td ctx = some (.except et ot) ∧
          ebody.infer td ((x, et) :: ctx) = some t ∧ obody.infer td ((y, ot) :: ctx) = some t := by
  simp only [Expression.infer, Expression.inferE, Except.toOption_eq_some_iff]
  split <;> simp_all <;> grind

/-- Parameters shadow outer bindings; a repeated parameter name refers to its leftmost occurrence,
as in `FuncDecl.callEnv`. -/
@[simp, grind =]
public theorem Expression.infer_lam_eq_some {td : TypeDecls} {ctx : Context}
    {ps : List (String × Ty)} {body : Expression} {t : Ty} :
    (Expression.lam ps body).infer td ctx = some t ↔
      ∃ r, body.infer td (ps ++ ctx) = some r ∧ t = .fn (ps.map Prod.snd) r := by
  simp [Expression.infer, Expression.inferE]
  grind

/-- [tag:no_partial_application] `Ty.fn` records all parameters at once, so a call with too few
arguments is ill typed rather than partially applied. -/
@[simp, grind =]
public theorem Expression.infer_app_eq_some {td : TypeDecls} {ctx : Context} {f : Expression}
    {args : List Expression} {t : Ty} :
    (Expression.app f args).infer td ctx = some t ↔
      ∃ ps, f.infer td ctx = some (.fn ps t) ∧ Expression.inferList td ctx args = some ps := by
  simp only [Expression.infer, Expression.inferE, Expression.inferList]
  split <;> (try split) <;>
    first
    | grind
    | (simp_all <;> grind)

@[simp, grind =]
public theorem Expression.infer_ite_eq_some {td : TypeDecls} {ctx : Context}
    {c thn els : Expression} {t : Ty} :
    (Expression.ite c thn els).infer td ctx = some t ↔
      c.infer td ctx = some .bool ∧ thn.infer td ctx = some t ∧ els.infer td ctx = some t := by
  simp [Expression.infer, Expression.inferE]

@[simp, grind =]
public theorem Expression.infer_boolAnd_eq_some {td : TypeDecls} {ctx : Context} {l r : Expression}
    {t : Ty} :
    (Expression.boolAnd l r).infer td ctx = some t ↔
      l.infer td ctx = some .bool ∧ r.infer td ctx = some .bool ∧ t = .bool := by
  simp [Expression.infer, Expression.inferE]
  grind

@[simp, grind =]
public theorem Expression.infer_boolOr_eq_some {td : TypeDecls} {ctx : Context} {l r : Expression}
    {t : Ty} :
    (Expression.boolOr l r).infer td ctx = some t ↔
      l.infer td ctx = some .bool ∧ r.infer td ctx = some .bool ∧ t = .bool := by
  simp [Expression.infer, Expression.inferE]
  grind

@[simp, grind =]
public theorem Expression.infer_boolNot_eq_some {td : TypeDecls} {ctx : Context} {e : Expression}
    {t : Ty} :
    (Expression.boolNot e).infer td ctx = some t ↔ e.infer td ctx = some .bool ∧ t = .bool := by
  simp [Expression.infer, Expression.inferE]
  grind

/-- [ref:comparable_types] -/
@[simp, grind =]
public theorem Expression.infer_equals_eq_some {td : TypeDecls} {ctx : Context} {l r : Expression}
    {t : Ty} :
    (Expression.equals l r).infer td ctx = some t ↔
      ∃ t',
        l.infer td ctx = some t' ∧
          r.infer td ctx = some t' ∧ Ty.comparable td t' = true ∧ t = .bool := by
  simp [Expression.infer, Expression.inferE]
  grind

/-- [ref:orderable_types] -/
@[simp, grind =]
public theorem Expression.infer_lt_eq_some {td : TypeDecls} {ctx : Context} {l r : Expression}
    {t : Ty} :
    (Expression.lt l r).infer td ctx = some t ↔
      ∃ t',
        l.infer td ctx = some t' ∧
          r.infer td ctx = some t' ∧ Ty.orderable t' = true ∧ t = .bool := by
  simp [Expression.infer, Expression.inferE]
  grind

/-- [ref:orderable_types] -/
@[simp, grind =]
public theorem Expression.infer_le_eq_some {td : TypeDecls} {ctx : Context} {l r : Expression}
    {t : Ty} :
    (Expression.le l r).infer td ctx = some t ↔
      ∃ t',
        l.infer td ctx = some t' ∧
          r.infer td ctx = some t' ∧ Ty.orderable t' = true ∧ t = .bool := by
  simp [Expression.infer, Expression.inferE]
  grind

@[simp, grind =]
public theorem Expression.infer_let_eq_some {td : TypeDecls} {ctx : Context} {x : String}
    {e body : Expression} {t : Ty} :
    (Expression.let_ x e body).infer td ctx = some t ↔
      ∃ t', e.infer td ctx = some t' ∧ body.infer td ((x, t') :: ctx) = some t := by
  simp [Expression.infer, Expression.inferE]

/-- Fields may be given in any order (`Expression.fieldsComplete`). -/
@[simp, grind =]
public theorem Expression.infer_structNew_eq_some {td : TypeDecls} {ctx : Context} {name : String}
    {fes : List (FieldName × Expression)} {t : Ty} :
    (Expression.structNew name fes).infer td ctx = some t ↔
      ∃ sd fts,
        td.ss.lookup name = some sd ∧
          Expression.inferFields td ctx fes = some fts ∧
          Expression.fieldsComplete sd.fields fts = true ∧ t = .struct name := by
  simp [Expression.infer, Expression.inferE, Expression.inferFields]
  grind

@[simp, grind =]
public theorem Expression.infer_structGet_eq_some {td : TypeDecls} {ctx : Context} {e : Expression}
    {f : FieldName} {t : Ty} :
    (Expression.structGet e f).infer td ctx = some t ↔
      ∃ name sd,
        e.infer td ctx = some (.struct name) ∧
          td.ss.lookup name = some sd ∧ sd.fields.lookup f = some t := by
  simp only [Expression.infer, Expression.inferE, Except.toOption_eq_some_iff]
  split <;> grind

/-- At least one field must be rebound. -/
@[simp, grind =]
public theorem Expression.infer_structUpdate_eq_some {td : TypeDecls} {ctx : Context}
    {e : Expression} {fes : List (FieldName × Expression)} {t : Ty} :
    (Expression.structUpdate e fes).infer td ctx = some t ↔
      ∃ name sd fts,
        e.infer td ctx = some (.struct name) ∧
          td.ss.lookup name = some sd ∧
          Expression.inferFields td ctx fes = some fts ∧
          fts ≠ [] ∧ (∀ p ∈ fts, sd.fields.lookup p.1 = some p.2) ∧ t = .struct name := by
  simp only [Expression.infer, Expression.inferE, Expression.inferFields]
  split <;> (try split) <;>
    first
    | grind
    | (simp_all <;> grind)

@[simp, grind =]
public theorem Expression.infer_indNew_eq_some {td : TypeDecls} {ctx : Context} {name : String}
    {c : CtorName} {args : List Expression} {t : Ty} :
    (Expression.indNew name c args).infer td ctx = some t ↔
      ∃ d ts,
        td.is.lookup name = some d ∧
          d.constructors.lookup c = some ts ∧
          Expression.inferList td ctx args = some ts ∧ t = .ind name := by
  simp [Expression.infer, Expression.inferE, Expression.inferList]
  grind

@[simp, grind =]
public theorem Expression.infer_indMatch_eq_some {td : TypeDecls} {ctx : Context}
    {scrut : Expression} {alts : List (CtorName × List String × Expression)} {t : Ty} :
    (Expression.indMatch scrut alts).infer td ctx = some t ↔
      ∃ name d rs,
        scrut.infer td ctx = some (.ind name) ∧
          td.is.lookup name = some d ∧
          Expression.altsExhaustive d.constructors alts = true ∧
          Expression.inferAlts td ctx d.constructors alts = some rs ∧
          rs ≠ [] ∧ ∀ t' ∈ rs, t' = t := by
  simp only [Expression.infer, Expression.inferE, Expression.inferAlts]
  repeat' split
  all_goals
    first
    | grind
    | (simp_all <;> grind)

@[simp, grind =]
public theorem Expression.infer_tupleNew_eq_some {td : TypeDecls} {ctx : Context}
    {es : List Expression} {t : Ty} :
    (Expression.tupleNew es).infer td ctx = some t ↔
      ∃ ts, Expression.inferList td ctx es = some ts ∧ t = .tuple ts := by
  simp [Expression.infer, Expression.inferE, Expression.inferList]
  grind

/-- The index is static, so an out-of-range index is a type error, not a runtime failure. -/
@[simp, grind =]
public theorem Expression.infer_tupleGet_eq_some {td : TypeDecls} {ctx : Context} {e : Expression}
    {i : Nat} {t : Ty} :
    (Expression.tupleGet e i).infer td ctx = some t ↔
      ∃ ts, e.infer td ctx = some (.tuple ts) ∧ ts[i]? = some t := by
  simp only [Expression.infer, Expression.inferE, Except.toOption_eq_some_iff]
  split <;> grind

/-- Any annotation is accepted.  `Eval` has no rule for this form (`Eval.not_unreachable`), so the
annotation is never checked against a value. -/
@[simp, grind =]
public theorem Expression.infer_unreachable {td : TypeDecls} {ctx : Context} {t : Ty}
    {why : String} : (Expression.unreachable t why).infer td ctx = some t := by
  simp [Expression.infer, Expression.inferE]

/-- `Scheme.apply_sound` reads the result as a substitution. -/
@[simp, grind =]
public theorem Expression.infer_prim_eq_some {td : TypeDecls} {ctx : Context} {r : PrimRef}
    {tys : List Ty} {args : List Expression} {t : Ty} :
    (Expression.prim r tys args).infer td ctx = some t ↔
      ∃ sig ts, r.sig? = some sig ∧ Expression.inferList td ctx args = some ts ∧
        sig.scheme.apply td sig.name tys ts = .ok t := by
  simp only [Expression.infer, Expression.inferE, Expression.inferList,
    Except.toOption_eq_some_iff, Except.bind_eq_ok, Except.ofOption_eq_ok]
  constructor
  · rintro ⟨sig, h₁, ts, h₂, h₃⟩
    exact ⟨sig, ts, h₁, h₂, h₃⟩
  · rintro ⟨sig, ts, h₁, h₂, h₃⟩
    exact ⟨sig, h₁, ts, h₂, h₃⟩

@[simp, grind =]
public theorem Expression.inferList_nil {td : TypeDecls} {ctx : Context} :
    Expression.inferList td ctx [] = some [] := by
  simp [Expression.inferList, Expression.inferListE]

@[simp, grind =]
public theorem Expression.inferList_cons_eq_some {td : TypeDecls} {ctx : Context} {e : Expression}
    {es : List Expression} {ts : List Ty} :
    Expression.inferList td ctx (e :: es) = some ts ↔
      ∃ t ts',
        e.infer td ctx = some t ∧ Expression.inferList td ctx es = some ts' ∧ ts = t :: ts' := by
  simp [Expression.inferList, Expression.inferListE, Expression.infer]
  grind

@[simp, grind =]
public theorem Expression.inferFields_nil {td : TypeDecls} {ctx : Context} :
    Expression.inferFields td ctx [] = some [] := by
  simp [Expression.inferFields, Expression.inferFieldsE]

@[simp, grind =]
public theorem Expression.inferFields_cons_eq_some {td : TypeDecls} {ctx : Context} {f : FieldName}
    {e : Expression} {fes : List (FieldName × Expression)} {fts : List (FieldName × Ty)} :
    Expression.inferFields td ctx ((f, e) :: fes) = some fts ↔
      ∃ t fts',
        e.infer td ctx = some t ∧
          Expression.inferFields td ctx fes = some fts' ∧ fts = (f, t) :: fts' := by
  simp [Expression.inferFields, Expression.inferFieldsE, Expression.infer]
  grind

/-- Field expressions, inferred field types and field values share one key sequence. -/
public theorem Expression.map_fst_of_inferFields {td : TypeDecls} {ctx : Context}
    {fes : List (FieldName × Expression)} {fts : List (FieldName × Ty)}
    (h : Expression.inferFields td ctx fes = some fts) : fts.map Prod.fst = fes.map Prod.fst := by
  induction fes generalizing fts with
  | nil => simp_all
  | cons p fes ih =>
    obtain ⟨f, e⟩ := p
    obtain ⟨t, fts', -, hfts, rfl⟩ := Expression.inferFields_cons_eq_some.mp h
    simp [ih hfts]

/-- Stated over `lookup`, as the struct rules read fields by name. -/
public theorem Expression.lookup_of_inferFields {td : TypeDecls} {ctx : Context}
    {fes : List (FieldName × Expression)} {fts : List (FieldName × Ty)}
    (h : Expression.inferFields td ctx fes = some fts) {f : FieldName} {e : Expression}
    (hf : fes.lookup f = some e) : ∃ t, fts.lookup f = some t ∧ e.infer td ctx = some t := by
  induction fes generalizing fts with
  | nil => simp at hf
  | cons p fes ih =>
    obtain ⟨g, e'⟩ := p
    obtain ⟨t, fts', he', hfts, rfl⟩ := Expression.inferFields_cons_eq_some.mp h
    rw [List.lookup_cons] at hf ⊢
    split at hf
    · exact ⟨t, by simp_all, by grind⟩
    · exact ih hfts hf

@[simp, grind =]
public theorem Expression.inferAlts_nil {td : TypeDecls} {ctx : Context}
    {cs : List (CtorName × List Ty)} : Expression.inferAlts td ctx cs [] = some [] := by
  simp [Expression.inferAlts, Expression.inferAltsE]

@[simp, grind =]
public theorem Expression.inferAlts_cons_eq_some {td : TypeDecls} {ctx : Context}
    {cs : List (CtorName × List Ty)} {c : CtorName} {xs : List String} {body : Expression}
    {alts : List (CtorName × List String × Expression)} {rs : List Ty} :
    Expression.inferAlts td ctx cs ((c, xs, body) :: alts) = some rs ↔
      ∃ ts t rs',
        cs.lookup c = some ts ∧
          xs.length = ts.length ∧
          body.infer td (xs.zip ts ++ ctx) = some t ∧
          Expression.inferAlts td ctx cs alts = some rs' ∧ rs = t :: rs' := by
  simp [Expression.inferAlts, Expression.inferAltsE, Expression.infer]
  grind

/-- The alternative `c` resolves to was checked against `c`'s data types. -/
public theorem Expression.lookup_of_inferAlts {td : TypeDecls} {ctx : Context}
    {cs : List (CtorName × List Ty)} {alts : List (CtorName × List String × Expression)}
    {rs : List Ty} (h : Expression.inferAlts td ctx cs alts = some rs) {c : CtorName} {ts : List Ty}
    {xs : List String} {body : Expression} (hc : cs.lookup c = some ts)
    (ha : alts.lookup c = some (xs, body)) :
    ∃ t, t ∈ rs ∧ xs.length = ts.length ∧ body.infer td (xs.zip ts ++ ctx) = some t := by
  induction alts generalizing rs with
  | nil => simp at ha
  | cons q alts ih =>
    obtain ⟨c₀, xs₀, body₀⟩ := q
    obtain ⟨ts₀, t₀, rs', hc₀, hlen, hbody, halts, rfl⟩ := Expression.inferAlts_cons_eq_some.mp h
    rw [List.lookup_cons] at ha
    by_cases hcc : c == c₀
    · obtain rfl : c = c₀ := by grind
      simp only [hcc] at ha
      obtain ⟨rfl, rfl⟩ : xs = xs₀ ∧ body = body₀ := by grind
      obtain rfl : ts = ts₀ := by grind
      exact ⟨t₀, by simp, hlen, hbody⟩
    · simp only [hcc] at ha
      obtain ⟨t, htmem, htlen, htbody⟩ := ih halts ha
      exact ⟨t, List.mem_cons_of_mem _ htmem, htlen, htbody⟩
