module

public import Lgtm.Lang.Eval.Unique
public import Lgtm.Lang.Eval.Builtins

/-! # Forward evaluation lemmas

[tag:yields_purpose] `Eval.Yields` lemmas build derivations forwards, one per form, taking the facts
a form consumes (lookups, field reads, `= some _` answers of partial operations) instead of
subexpression derivations.  Compared with the raw constructors:

* each hypothesis carries its value, so intermediate values (e.g. `Eval.ELet`'s `v₁`) never need to
  be supplied by hand;
* `Eval.YieldsAll` / `Eval.YieldsFields` replace `List.zip` premises with `cons` lists;
* `Eval.Yields.forall_eval` discharges `∀ v, Eval td env e v → P v` hypotheses
  [ref:stuck_lemma_forall_hyps]. -/

/-- `e` evaluates under `env` to `v` (uniquely, by `Eval.unique`).

A `def` rather than an `abbrev` so that goals keep `Eval.Yields` as head and take dot notation
(`.let_`, `.varRef`, ...); exposed so these lemmas still unify with plain `Eval` goals. -/
@[expose] public def Eval.Yields (td : TypeDecls) (env : Env) (e : Expression) (v : Value) : Prop :=
  Eval td env e v

namespace Eval.Yields

public theorem unique {td : TypeDecls} {env : Env} {e : Expression} {v w : Value}
    (h : Yields td env e v) (h' : Eval td env e w) : w = v :=
  Eval.unique h' h

/-- Usage: `fun u hu => by rw [h.forall_eval u hu]; exact ...` [ref:stuck_lemma_forall_hyps]. -/
public theorem forall_eval {td : TypeDecls} {env : Env} {e : Expression} {v : Value}
    (h : Yields td env e v) : ∀ u, Eval td env e u → u = v := fun _ hu => Eval.unique hu h

/-! ## Argument and field lists

`cons`-list forms of the `List.zip` premises [ref:zip_premise_lengths], built as
`.cons h₁ (.cons h₂ .nil)` for concrete argument lists; lengths come for free. -/

/-- Pointwise `Yields` over equal-length lists. -/
public inductive _root_.Eval.YieldsAll (td : TypeDecls) (env : Env) :
    List Expression → List Value → Prop where
  | nil : YieldsAll td env [] []
  |
  cons {e : Expression} {v : Value} {es : List Expression} {vs : List Value} :
    Yields td env e v → YieldsAll td env es vs → YieldsAll td env (e :: es) (v :: vs)

/-- Pointwise `Yields` over field lists with the same names in the same order. -/
public inductive _root_.Eval.YieldsFields (td : TypeDecls) (env : Env) :
    List (FieldName × Expression) → FieldValues → Prop where
  | nil : YieldsFields td env [] []
  |
  cons (f : FieldName) {e : Expression} {v : Value} {fes : List (FieldName × Expression)}
      {fvs : FieldValues} :
    Yields td env e v → YieldsFields td env fes fvs →
      YieldsFields td env ((f, e) :: fes) ((f, v) :: fvs)

end Eval.Yields

namespace Eval.YieldsAll

public theorem length_eq {td : TypeDecls} {env : Env} {es : List Expression} {vs : List Value}
    (h : YieldsAll td env es vs) : es.length = vs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simpa using ih

public theorem forall_zip {td : TypeDecls} {env : Env} {es : List Expression} {vs : List Value}
    (h : YieldsAll td env es vs) : ∀ p ∈ es.zip vs, Eval td env p.1 p.2 := by
  induction h with
  | nil => simp
  | cons he _ ih =>
    intro p hp
    rcases List.mem_cons.mp (by simpa using hp) with rfl | hp'
    · exact he
    · exact ih p hp'

end Eval.YieldsAll

namespace Eval.YieldsFields

public theorem map_fst_eq {td : TypeDecls} {env : Env} {fes : List (FieldName × Expression)}
    {fvs : FieldValues} (h : YieldsFields td env fes fvs) :
    fes.map Prod.fst = fvs.map Prod.fst := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => simpa using ih

public theorem forall_zip {td : TypeDecls} {env : Env} {fes : List (FieldName × Expression)}
    {fvs : FieldValues} (h : YieldsFields td env fes fvs) :
    ∀ p ∈ fes.zip fvs, Eval td env p.1.2 p.2.2 := by
  induction h with
  | nil => simp
  | cons _ he _ ih =>
    intro p hp
    rcases List.mem_cons.mp (by simpa using hp) with rfl | hp'
    · exact he
    · exact ih p hp'

end Eval.YieldsFields

namespace Eval.Yields

/-! ## The forms

Partial operations appear as `= some _` hypotheses (`Value.index?`, `KeyValues.lookup?`,
`Value.beq?`, ...), discharged by the caller from the model's invariants. -/

public theorem varRef {td : TypeDecls} {env : Env} {x : String} {v : Value}
    (hx : env.lookup x = some v) : Yields td env (.varRef x) v := Eval.EVarRef _ hx

public theorem lam {td : TypeDecls} {env : Env} {ps : List (String × Ty)} {body : Expression} :
    Yields td env (.lam ps body) (env.closure ps body) := Eval.ELam _ _

public theorem intLit {td : TypeDecls} {env : Env} {i : Int} :
    Yields td env (.intLit i) (.int i) := Eval.EIntLit _

public theorem stringLit {td : TypeDecls} {env : Env} {s : String} :
    Yields td env (.stringLit s) (.string s) := Eval.EStringLit _

public theorem let_ {td : TypeDecls} {env : Env} {x : String} {e body : Expression} {w v : Value}
    (he : Yields td env e w)
    (hbody : Yields td ⟨(x, w) :: env.bindings, env.globals⟩ body v) :
    Yields td env (.let_ x e body) v := Eval.ELet _ _ _ he hbody

public theorem structNew {td : TypeDecls} {env : Env} {name : String}
    {fes : List (FieldName × Expression)} {fvs : FieldValues}
    (h : YieldsFields td env fes fvs) : Yields td env (.structNew name fes) (.struct name fvs) :=
  Eval.EStructNew _ _ h.map_fst_eq h.forall_zip

/-- Stated with `Value.field?`, matching the model's hypotheses, so the struct's name and fields
are not left as metavariables. -/
public theorem structGet {td : TypeDecls} {env : Env} {e : Expression} {v : Value} {f : FieldName}
    {w : Value} (he : Yields td env e v) (hf : v.field? f = some w) :
    Yields td env (.structGet e f) w := by
  obtain ⟨name, fvs, rfl⟩ := Value.isStruct_of_field? hf
  exact Eval.EStructGet _ _ he (by simpa [Value.field?] using hf)

public theorem structUpdate {td : TypeDecls} {env : Env} {e : Expression} {name : String}
    {fvs : FieldValues} {fes : List (FieldName × Expression)} {us : FieldValues}
    (he : Yields td env e (.struct name fvs)) (h : YieldsFields td env fes us) :
    Yields td env (.structUpdate e fes) (.struct name (FieldValues.update fvs us)) :=
  Eval.EStructUpdate _ _ he h.map_fst_eq h.forall_zip

public theorem indNew {td : TypeDecls} {env : Env} {name : String} {c : CtorName}
    {args : List Expression} {vs : List Value} (h : YieldsAll td env args vs) :
    Yields td env (.indNew name c args) (.ind name c vs) :=
  Eval.EIndNew _ _ _ h.length_eq h.forall_zip

/-- `halt` is `rfl` for literal alternatives. -/
public theorem indMatch {td : TypeDecls} {env : Env} {scrut : Expression}
    {alts : List (CtorName × List String × Expression)} {name : String} {c : CtorName}
    {vs : List Value} {xs : List String} {body : Expression} {v : Value}
    (hscrut : Yields td env scrut (.ind name c vs)) (halt : alts.lookup c = some (xs, body))
    (hbody : Yields td ⟨xs.zip vs ++ env.bindings, env.globals⟩ body v) :
    Yields td env (.indMatch scrut alts) v :=
  Eval.EIndMatch _ _ hscrut halt hbody

public theorem plus {td : TypeDecls} {env : Env} {e₁ e₂ : Expression} {n₁ n₂ : Int}
    (h₁ : Yields td env e₁ (.int n₁)) (h₂ : Yields td env e₂ (.int n₂)) :
    Yields td env (.plus e₁ e₂) (.int (n₁ + n₂)) := Eval.EPlus _ _ h₁ h₂

public theorem minus {td : TypeDecls} {env : Env} {e₁ e₂ : Expression} {n₁ n₂ : Int}
    (h₁ : Yields td env e₁ (.int n₁)) (h₂ : Yields td env e₂ (.int n₂)) :
    Yields td env (.minus e₁ e₂) (.int (n₁ - n₂)) := Eval.EMinus _ _ h₁ h₂

public theorem min {td : TypeDecls} {env : Env} {e₁ e₂ : Expression} {n₁ n₂ : Int}
    (h₁ : Yields td env e₁ (.int n₁)) (h₂ : Yields td env e₂ (.int n₂)) :
    Yields td env (.prim (.builtin .intMin) [] [e₁, e₂]) (.int (Min.min n₁ n₂)) :=
  Eval.min_intro h₁ h₂

public theorem max {td : TypeDecls} {env : Env} {e₁ e₂ : Expression} {n₁ n₂ : Int}
    (h₁ : Yields td env e₁ (.int n₁)) (h₂ : Yields td env e₂ (.int n₂)) :
    Yields td env (.prim (.builtin .intMax) [] [e₁, e₂]) (.int (Max.max n₁ n₂)) :=
  Eval.max_intro h₁ h₂

public theorem equals {td : TypeDecls} {env : Env} {l r : Expression} {v₁ v₂ : Value} {b : Bool}
    (hl : Yields td env l v₁) (hr : Yields td env r v₂) (hb : Value.beq? v₁ v₂ = some b) :
    Yields td env (.equals l r) (.bool b) := Eval.EEquals _ _ hl hr hb

public theorem le {td : TypeDecls} {env : Env} {l r : Expression} {v₁ v₂ : Value} {b : Bool}
    (hl : Yields td env l v₁) (hr : Yields td env r v₂) (hb : Value.le? v₁ v₂ = some b) :
    Yields td env (.le l r) (.bool b) := Eval.ELe _ _ hl hr hb

public theorem listCons {td : TypeDecls} {env : Env} {e₁ e₂ : Expression} {v : Value}
    {vs : List Value} (h₁ : Yields td env e₁ v) (h₂ : Yields td env e₂ (.list vs)) :
    Yields td env (.listCons e₁ e₂) (.list (v :: vs)) := Eval.ECons _ _ h₁ h₂

public theorem listNil {td : TypeDecls} {env : Env} {ty : Ty} :
    Yields td env (.listNil ty) (.list []) := Eval.ENil _

/-! Neither `listMatch` lemma is a `yields_step` default: the scrutinee's value decides which
applies. -/

public theorem listMatch_nil {td : TypeDecls} {env : Env} {scrut nbody : Expression}
    {hd tl : String} {cbody : Expression} {v : Value}
    (hscrut : Yields td env scrut (.list [])) (hbody : Yields td env nbody v) :
    Yields td env (.listMatch scrut nbody hd tl cbody) v :=
  Eval.EListMatchNil _ _ _ _ _ hscrut hbody

public theorem listMatch_cons {td : TypeDecls} {env : Env} {scrut nbody : Expression}
    {hd tl : String} {cbody : Expression} {w : Value} {ws : List Value} {v : Value}
    (hscrut : Yields td env scrut (.list (w :: ws)))
    (hbody : Yields td ⟨(hd, w) :: (tl, .list ws) :: env.bindings, env.globals⟩ cbody v) :
    Yields td env (.listMatch scrut nbody hd tl cbody) v :=
  Eval.EListMatchCons _ _ _ _ _ hscrut hbody

public theorem optionMatch_some {td : TypeDecls} {env : Env} {scrut nbody : Expression}
    {x : String} {sbody : Expression} {w v : Value}
    (hscrut : Yields td env scrut (.option (some w)))
    (hbody : Yields td ⟨(x, w) :: env.bindings, env.globals⟩ sbody v) :
    Yields td env (.optionMatch scrut nbody x sbody) v :=
  Eval.EOptionMatchSome _ _ _ _ hscrut hbody

public theorem optionMatch_none {td : TypeDecls} {env : Env} {scrut nbody : Expression}
    {x : String} {sbody : Expression} {v : Value} (hscrut : Yields td env scrut (.option none))
    (hbody : Yields td env nbody v) : Yields td env (.optionMatch scrut nbody x sbody) v :=
  Eval.EOptionMatchNone _ _ _ _ hscrut hbody

public theorem exceptOk {td : TypeDecls} {env : Env} {ty : Ty} {e : Expression} {v : Value}
    (he : Yields td env e v) : Yields td env (.exceptOk ty e) (.except (.ok v)) :=
  Eval.EOk _ _ he

public theorem exceptError {td : TypeDecls} {env : Env} {ty : Ty} {e : Expression} {v : Value}
    (he : Yields td env e v) : Yields td env (.exceptError ty e) (.except (.error v)) :=
  Eval.EError _ _ he

public theorem exceptMatch_error {td : TypeDecls} {env : Env} {scrut : Expression} {x : String}
    {ebody : Expression} {y : String} {obody : Expression} {w v : Value}
    (hscrut : Yields td env scrut (.except (.error w)))
    (hbody : Yields td ⟨(x, w) :: env.bindings, env.globals⟩ ebody v) :
    Yields td env (.exceptMatch scrut x ebody y obody) v :=
  Eval.EExceptMatchError _ _ _ _ _ hscrut hbody

public theorem exceptMatch_ok {td : TypeDecls} {env : Env} {scrut : Expression} {x : String}
    {ebody : Expression} {y : String} {obody : Expression} {w v : Value}
    (hscrut : Yields td env scrut (.except (.ok w)))
    (hbody : Yields td ⟨(y, w) :: env.bindings, env.globals⟩ obody v) :
    Yields td env (.exceptMatch scrut x ebody y obody) v :=
  Eval.EExceptMatchOk _ _ _ _ _ hscrut hbody

public theorem listLength {td : TypeDecls} {env : Env} {e : Expression} {vs : List Value}
    (he : Yields td env e (.list vs)) :
    Yields td env (.prim (.builtin .listLength) [] [e]) (.int (vs.length : Int)) :=
  Eval.listLength_intro he

public theorem listReverse {td : TypeDecls} {env : Env} {e : Expression} {vs : List Value}
    (he : Yields td env e (.list vs)) :
    Yields td env (.prim (.builtin .listReverse) [] [e]) (.list vs.reverse) :=
  Eval.listReverse_intro he

public theorem stringLength {td : TypeDecls} {env : Env} {e : Expression} {s : String}
    (he : Yields td env e (.string s)) :
    Yields td env (.prim (.builtin .stringLength) [] [e]) (.int (s.length : Int)) :=
  Eval.stringLength_intro he

public theorem filePathFileName {td : TypeDecls} {env : Env} {e : Expression} {s : String}
    (he : Yields td env e (.string s)) :
    Yields td env (.prim (.builtin .filePathFileName) [] [e])
      (.option (s.posixFileName.map .string)) :=
  Eval.filePathFileName_intro he

/-- Takes the in-range element `w` so the result is `.option (some w)`, ready for the enclosing
`optionMatch`. -/
public theorem listIndex {td : TypeDecls} {env : Env} {l i : Expression} {vs : List Value}
    {n : Int} {w : Value} (hl : Yields td env l (.list vs)) (hi : Yields td env i (.int n))
    (hw : Value.index? vs n = some w) :
    Yields td env (.prim (.builtin .listIndex) [] [l, i]) (.option (some w)) :=
  hw ▸ Eval.listIndex_intro hl hi

/-- `Eval.Yields.listIndex` over an array. -/
public theorem arrayIndex {td : TypeDecls} {env : Env} {a i : Expression} {vs : Array Value}
    {n : Int} {w : Value} (ha : Yields td env a (.array vs)) (hi : Yields td env i (.int n))
    (hw : Value.arrayIndex? vs n = some w) :
    Yields td env (.prim (.builtin .arrayIndex) [] [a, i]) (.option (some w)) :=
  hw ▸ Eval.arrayIndex_intro ha hi

public theorem arrayToList {td : TypeDecls} {env : Env} {a : Expression} {vs : Array Value}
    (ha : Yields td env a (.array vs)) :
    Yields td env (.prim (.builtin .arrayToList) [] [a]) (.list vs.toList) :=
  Eval.arrayToList_intro ha

public theorem arrayFromList {td : TypeDecls} {env : Env} {l : Expression} {vs : List Value}
    (hl : Yields td env l (.list vs)) :
    Yields td env (.prim (.builtin .arrayFromList) [] [l]) (.array vs.toArray) :=
  Eval.arrayFromList_intro hl

public theorem hashmapEmpty {td : TypeDecls} {env : Env} {kt vt : Ty} :
    Yields td env (.prim (.builtin .hashmapEmpty) [kt, vt] []) (.hashmap []) :=
  Eval.hashmapEmpty_intro

public theorem hashmapPut {td : TypeDecls} {env : Env} {m k v : Expression} {kvs kvs' : KeyValues}
    {vk vv : Value} (hm : Yields td env m (.hashmap kvs)) (hk : Yields td env k vk)
    (hv : Yields td env v vv) (herase : KeyValues.erase? kvs vk = some kvs') :
    Yields td env (.prim (.builtin .hashmapPut) [] [m, k, v]) (.hashmap ((vk, vv) :: kvs')) :=
  Eval.hashmapPut_intro hm hk hv herase

public theorem hashmapGet {td : TypeDecls} {env : Env} {m k : Expression} {kvs : KeyValues}
    {vk : Value} {o : Option Value} (hm : Yields td env m (.hashmap kvs))
    (hk : Yields td env k vk) (hlookup : KeyValues.lookup? kvs vk = some o) :
    Yields td env (.prim (.builtin .hashmapGet) [] [m, k]) (.option o) :=
  Eval.hashmapGet_intro hm hk hlookup

/-! ### Forms that call a function

Each call's `ArgsHaveType` and `Yields` are bundled in one hypothesis, as in `Stuck.not_*`, since
both follow from the same facts about the element. -/

public theorem listFilter {td : TypeDecls} {env : Env} {e f : Expression} {vs : List Value}
    {p : Value → Bool} {cb : Bindings} {cg : Globals} {ps : Context} {body : Expression}
    (he : Yields td env e (.list vs)) (hf : Yields td env f (.closure cb cg ps body))
    (hcall : ∀ u ∈ vs,
      ArgsHaveType td ps [u] ∧ Yields td (Env.extend ⟨cb, cg⟩ ps [u]) body (.bool (p u))) :
    Yields td env (.prim (.builtin .listFilter) [] [e, f]) (.list (vs.filter p)) :=
  Eval.listFilter_intro he hf (fun u hu => (hcall u hu).1) (fun u hu => (hcall u hu).2)

public theorem listMap {td : TypeDecls} {env : Env} {e f : Expression} {vs vs' : List Value}
    {cb : Bindings} {cg : Globals} {ps : Context} {body : Expression}
    (he : Yields td env e (.list vs)) (hf : Yields td env f (.closure cb cg ps body))
    (hlen : vs.length = vs'.length)
    (hcall : ∀ p ∈ vs.zip vs',
      ArgsHaveType td ps [p.1] ∧ Yields td (Env.extend ⟨cb, cg⟩ ps [p.1]) body p.2) :
    Yields td env (.prim (.builtin .listMap) [] [e, f]) (.list vs') :=
  Eval.listMap_intro he hf hlen (fun p hp => (hcall p hp).1) (fun p hp => (hcall p hp).2)

public theorem listFlatMap {td : TypeDecls} {env : Env} {e f : Expression} {vs : List Value}
    {vss : List (List Value)} {cb : Bindings} {cg : Globals} {ps : Context} {body : Expression}
    (he : Yields td env e (.list vs)) (hf : Yields td env f (.closure cb cg ps body))
    (hlen : vs.length = vss.length)
    (hcall : ∀ p ∈ vs.zip vss,
      ArgsHaveType td ps [p.1] ∧ Yields td (Env.extend ⟨cb, cg⟩ ps [p.1]) body (.list p.2)) :
    Yields td env (.prim (.builtin .listFlatMap) [] [e, f]) (.list vss.flatten) :=
  Eval.listFlatMap_intro he hf hlen (fun p hp => (hcall p hp).1) (fun p hp => (hcall p hp).2)

/-- Short-circuits: `post` is never passed to the predicate. -/
public theorem listFindIndex_found {td : TypeDecls} {env : Env} {e f : Expression}
    {pre post : List Value} {w : Value} {cb : Bindings} {cg : Globals} {ps : Context}
    {body : Expression} (he : Yields td env e (.list (pre ++ w :: post)))
    (hf : Yields td env f (.closure cb cg ps body))
    (hpre : ∀ u ∈ pre,
      ArgsHaveType td ps [u] ∧ Yields td (Env.extend ⟨cb, cg⟩ ps [u]) body (.bool false))
    (hat : ArgsHaveType td ps [w])
    (hw : Yields td (Env.extend ⟨cb, cg⟩ ps [w]) body (.bool true)) :
    Yields td env (.prim (.builtin .listFindIndex) [] [e, f])
      (.option (some (.int (pre.length : Int)))) :=
  Eval.listFindIndex_some_intro he hf (fun u hu => (hpre u hu).1) (fun u hu => (hpre u hu).2) hat
    hw

public theorem listFindIndex_notFound {td : TypeDecls} {env : Env} {e f : Expression}
    {vs : List Value} {cb : Bindings} {cg : Globals} {ps : Context} {body : Expression}
    (he : Yields td env e (.list vs)) (hf : Yields td env f (.closure cb cg ps body))
    (hall : ∀ u ∈ vs,
      ArgsHaveType td ps [u] ∧ Yields td (Env.extend ⟨cb, cg⟩ ps [u]) body (.bool false)) :
    Yields td env (.prim (.builtin .listFindIndex) [] [e, f]) (.option none) :=
  Eval.listFindIndex_none_intro he hf (fun u hu => (hall u hu).1) (fun u hu => (hall u hu).2)

public theorem listSortBy {td : TypeDecls} {env : Env} {e f : Expression} {vs : List Value}
    {cmp : Value → Value → Bool} {cb : Bindings} {cg : Globals} {ps : Context} {body : Expression}
    (he : Yields td env e (.list vs)) (hf : Yields td env f (.closure cb cg ps body))
    (hcall : ∀ a ∈ vs, ∀ b ∈ vs, ArgsHaveType td ps [a, b] ∧
      Yields td (Env.extend ⟨cb, cg⟩ ps [a, b]) body (.bool (cmp a b))) :
    Yields td env (.prim (.builtin .listSortBy) [] [e, f]) (.list (Value.sortWith cmp vs)) :=
  Eval.listSortBy_intro he hf (fun a ha b hb => (hcall a ha b hb).1)
    (fun a ha b hb => (hcall a ha b hb).2)

/-! ### Calls and remaining forms -/

public theorem tupleGet {td : TypeDecls} {env : Env} {e : Expression} {vs : List Value} {i : Nat}
    {v : Value} (h : Yields td env e (.tuple vs)) (hi : vs[i]? = some v) :
    Yields td env (.tupleGet e i) v := Eval.ETupleGet _ _ h hi

public theorem hashmapToList {td : TypeDecls} {env : Env} {m : Expression} {kvs : KeyValues}
    (h : Yields td env m (.hashmap kvs)) :
    Yields td env (.prim (.builtin .hashmapToList) [] [m])
      (.list (kvs.map fun p => .tuple [p.1, p.2])) :=
  Eval.hashmapToList_intro h

public theorem boolAnd {td : TypeDecls} {env : Env} {l r : Expression} {b₁ b₂ : Bool}
    (hl : Yields td env l (.bool b₁)) (hr : b₁ = true → Yields td env r (.bool b₂)) :
    Yields td env (.boolAnd l r) (.bool (b₁ && b₂)) := by
  cases b₁ with
  | false => exact Eval.EBoolAndFalse _ _ hl
  | true => exact Eval.EBoolAndTrue _ _ hl (hr rfl)

public theorem app_closure {td : TypeDecls} {env cenv : Env} {x : String} {ps : Context}
    {fbody : Expression} {args : List Expression} {vs : List Value} {v : Value}
    (hx : env.lookup x = some (cenv.closure ps fbody)) (hargs : YieldsAll td env args vs)
    (hat : ArgsHaveType td ps vs) (hbody : Yields td (Env.extend cenv ps vs) fbody v) :
    Yields td env (.app (.varRef x) args) v :=
  Eval.EApp _ _ (Eval.EVarRef _ hx) hargs.length_eq hargs.forall_zip hat hbody

/-- A call whose function is an arbitrary expression, e.g. a struct field. -/
public theorem app {td : TypeDecls} {env : Env} {f : Expression} {cb : Bindings} {cg : Globals}
    {ps : Context} {fbody : Expression} {args : List Expression} {vs : List Value} {v : Value}
    (hf : Yields td env f (.closure cb cg ps fbody)) (hargs : YieldsAll td env args vs)
    (hat : ArgsHaveType td ps vs) (hbody : Yields td (Env.extend ⟨cb, cg⟩ ps vs) fbody v) :
    Yields td env (.app f args) v :=
  Eval.EApp _ _ hf hargs.length_eq hargs.forall_zip hat hbody

public theorem tupleNew {td : TypeDecls} {env : Env} {es : List Expression} {vs : List Value}
    (h : YieldsAll td env es vs) : Yields td env (.tupleNew es) (.tuple vs) :=
  Eval.ETupleNew _ h.length_eq h.forall_zip

/-- `FuncDecl.eval_app_of_apply` with a `YieldsAll` argument list [ref:global_call_lookup]. -/
public theorem app_global {td : TypeDecls} {env : Env} {x : String} {d : FuncDecl}
    {args : List Expression} {vs : List Value} {v : Value}
    (hd : env.globals.lookup x = some d) (hb : env.bindings.lookup x = none)
    (hargs : YieldsAll td env args vs) (happly : d.Apply td env.globals vs v) :
    Yields td env (.app (.varRef x) args) v :=
  FuncDecl.eval_app_of_apply hd hb hargs.length_eq hargs.forall_zip happly

/-! ## Argument lists

`args_varRef` builds a `YieldsAll` for all-`varRef` arguments from one lookup fact; for per-name
lookups, `.cons (varRef h₁) (.cons (varRef h₂) .nil)` is shorter. -/

public theorem args_varRef {td : TypeDecls} {env : Env} {xs : List String} {ws : List Value}
    (hb : ∀ p ∈ xs.zip ws, env.lookup p.1 = some p.2) (hlen : xs.length = ws.length) :
    YieldsAll td env (xs.map Expression.varRef) ws := by
  induction xs generalizing ws with
  | nil =>
    obtain rfl : ws = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen.symm)
    exact .nil
  | cons x xs ih =>
    cases ws with
    | nil => simp at hlen
    | cons w ws =>
      exact .cons (varRef (hb (x, w) (by simp)))
        (ih (fun p hp => hb p (by simp [List.zip_cons_cons, hp])) (by simpa using hlen))

/-- For inversion proofs: identifies the unknown value list from `FuncDecl.apply_of_eval_app`,
`Eval.tupleNew_inv` or an `EApp` case with the list the arguments yield.  Stated over `Eval` and
`Yields` directly [ref:zip_unique_no_relation]. -/
public theorem eq_of_args {td : TypeDecls} {env : Env} {es : List Expression}
    {vs ws : List Value} (hev : ∀ p ∈ es.zip vs, Eval td env p.1 p.2)
    (hlen : es.length = vs.length) (hws : YieldsAll td env es ws) : vs = ws := by
  induction es generalizing vs ws with
  | nil =>
    cases hws
    exact List.eq_nil_of_length_eq_zero (by simpa using hlen.symm)
  | cons e es ih =>
    cases hws with
    | cons hw hrest =>
      cases vs with
      | nil => simp at hlen
      | cons v vs =>
        obtain rfl := hw.unique (hev (e, v) (by simp))
        exact congrArg (v :: ·)
          (ih (fun p hp => hev p (by simp [List.zip_cons_cons, hp])) (by simpa using hlen) hrest)

/-! ## Existential values

Lift `∃ v` proved per branch out through a branching form. -/

public theorem exists_let_ {td : TypeDecls} {env : Env} {x : String} {e body : Expression}
    {w : Value} (he : Yields td env e w)
    (h : ∃ v, Yields td ⟨(x, w) :: env.bindings, env.globals⟩ body v) :
    ∃ v, Yields td env (.let_ x e body) v :=
  let ⟨v, hv⟩ := h; ⟨v, let_ he hv⟩

public theorem exists_optionMatch_some {td : TypeDecls} {env : Env} {scrut nbody : Expression}
    {x : String} {sbody : Expression} {w : Value}
    (hscrut : Yields td env scrut (.option (some w)))
    (h : ∃ v, Yields td ⟨(x, w) :: env.bindings, env.globals⟩ sbody v) :
    ∃ v, Yields td env (.optionMatch scrut nbody x sbody) v :=
  let ⟨v, hv⟩ := h; ⟨v, optionMatch_some hscrut hv⟩

public theorem exists_ite_false {td : TypeDecls} {env : Env} {c thn els : Expression}
    (hc : Yields td env c (.bool false)) (h : ∃ v, Yields td env els v) :
    ∃ v, Yields td env (.ite c thn els) v :=
  let ⟨v, hv⟩ := h; ⟨v, Eval.EIteFalse _ _ _ hc hv⟩

public theorem exists_indMatch {td : TypeDecls} {env : Env} {scrut : Expression}
    {alts : List (CtorName × List String × Expression)} {name : String} {c : CtorName}
    {vs : List Value} {xs : List String} {body : Expression}
    (hscrut : Yields td env scrut (.ind name c vs)) (halt : alts.lookup c = some (xs, body))
    (h : ∃ v, Yields td ⟨xs.zip vs ++ env.bindings, env.globals⟩ body v) :
    ∃ v, Yields td env (.indMatch scrut alts) v :=
  let ⟨v, hv⟩ := h; ⟨v, indMatch hscrut halt hv⟩

end Eval.Yields

/-! ## Tactics

`yields_step` applies the lemma matching the goal expression's head constructor; `yields` repeats
it, leaving side goals (lookups, `= some _` facts, per-element call obligations). -/

section
open Lean.Parser.Tactic

/-- Discharges environment goals (lookups, globals, or `using h` to transport a fact).  Tries `rfl`
(works when the environment is built from exposed definitions), then `simp [lgtm_env, ...]` with the
bracketed extra facts.  The single place the `lgtm_env` simp set is used. -/
syntax "yields_lookup" ("[" simpLemma,* "]")? (" using " term)? : tactic

macro_rules
  | `(tactic| yields_lookup) => `(tactic| yields_lookup [])
  | `(tactic| yields_lookup [$ts,*]) =>
    `(tactic| first
      | rfl
      | (simp [lgtm_env, $ts,*] <;> try rfl))
  | `(tactic| yields_lookup using $h) => `(tactic| yields_lookup [] using $h)
  | `(tactic| yields_lookup [$ts,*] using $h) => `(tactic| simpa [lgtm_env, $ts,*] using $h)

/-- One step of `yields`, chosen by the head constructor.

Deliberately excluded: calls (the caller supplies the callee's theorem), forms that call a function
per element (the caller supplies the result list), and both `exceptMatch` cases (either may be
intended).  `optionMatch` defaults to the `some` case, matching the model's `unreachable`-on-none
shape. -/
syntax "yields_step" ("[" simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| yields_step) => `(tactic| yields_step [])
  | `(tactic| yields_step [$ts,*]) =>
    `(tactic| first
      | exact Eval.Yields.varRef (by yields_lookup [$ts,*])
      | exact Eval.Yields.lam
      | exact Eval.Yields.intLit
      | exact Eval.Yields.stringLit
      | exact Eval.Yields.listNil
      | apply Eval.Yields.let_
      | apply Eval.Yields.structGet
      | apply Eval.Yields.structNew
      | apply Eval.Yields.listCons
      | apply Eval.Yields.equals
      | apply Eval.Yields.le
      | apply Eval.Yields.plus
      | apply Eval.Yields.minus
      | apply Eval.Yields.min
      | apply Eval.Yields.max
      | apply Eval.Yields.listLength
      | apply Eval.Yields.listReverse
      | apply Eval.Yields.stringLength
      | apply Eval.Yields.filePathFileName
      | apply Eval.Yields.listIndex
      | apply Eval.Yields.arrayIndex
      | apply Eval.Yields.arrayToList
      | apply Eval.Yields.arrayFromList
      | apply Eval.Yields.hashmapGet
      | apply Eval.Yields.optionMatch_some
      | apply Eval.Yields.exceptOk
      | apply Eval.Yields.exceptError
      | apply Eval.YieldsFields.cons
      | exact Eval.YieldsFields.nil
      | apply Eval.YieldsAll.cons
      | exact Eval.YieldsAll.nil)

/-- `yields_step` repeatedly, depth first, so lookups fix values before later goals use them.
Undetermined values remain as `⊢ Value` goals; write out a `let` whose bound expression is a call
rather than running this over it. -/
syntax "yields" ("[" simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| yields) => `(tactic| yields [])
  | `(tactic| yields [$ts,*]) => `(tactic| repeat' yields_step [$ts,*])

end
