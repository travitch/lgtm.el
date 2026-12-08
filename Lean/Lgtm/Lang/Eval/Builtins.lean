module

public import LgtmDeepLean.Lang.Eval.Unique

/-! # The builtins, one by one

`Eval.EPrim` read at each builtin: what a derivation of one is built from, and what one taken apart
hands back, stated over the operands and the calls rather than over a trace and a replay.  These are
the rules the builtins had as forms of their own, recovered from the generic one through each
implementation's replay (`Builtin.replays_*`, Lang/Prim.lean). -/

/-- A builtin's `EPrim`, with the calls given one fact apiece. -/
public theorem Eval.prim_builtin {td : TypeDecls} {env : Env} {b : Builtin} {tys : List Ty}
    {args : List Expression} {vs : List Value} {tr : List CallRec} {v : Value}
    (hlen : args.length = vs.length) (hargs : ∀ p ∈ args.zip vs, Eval td env p.1 p.2)
    (hcalls : ∀ c ∈ tr, ArgsHaveType td c.ps c.args ∧
      Eval td (Env.extend ⟨c.cb, c.cg⟩ c.ps c.args) c.body c.res)
    (hrep : (b.spec.impl vs).Replays tr v) : Eval td env (.prim (.builtin b) tys args) v :=
  .EPrim _ _ _ rfl hlen hargs (fun c hc => (hcalls c hc).1) (fun c hc => (hcalls c hc).2) hrep

/-- And a builtin's `EPrim` taken apart. -/
public theorem Eval.prim_builtin_inv {td : TypeDecls} {env : Env} {b : Builtin} {tys : List Ty}
    {args : List Expression} {v : Value} (h : Eval td env (.prim (.builtin b) tys args) v) :
    ∃ vs tr, args.length = vs.length ∧ (∀ p ∈ args.zip vs, Eval td env p.1 p.2) ∧
      (∀ c ∈ tr, ArgsHaveType td c.ps c.args ∧
        Eval td (Env.extend ⟨c.cb, c.cg⟩ c.ps c.args) c.body c.res) ∧
      (b.spec.impl vs).Replays tr v := by
  cases h with
  | EPrim _ _ _ hs hlen hargs hat hcalls hrep =>
    simp only [PrimRef.spec?, Option.some.injEq] at hs
    subst hs
    exact ⟨_, _, hlen, hargs, fun c hc => ⟨hat c hc, hcalls c hc⟩, hrep⟩

private theorem Eval.args_one {td : TypeDecls} {env : Env} {e : Expression} {vs : List Value}
    (hlen : [e].length = vs.length) (hargs : ∀ p ∈ [e].zip vs, Eval td env p.1 p.2) :
    ∃ a, vs = [a] ∧ Eval td env e a := by
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hlen.symm
  exact ⟨a, rfl, hargs (e, a) (by simp)⟩

private theorem Eval.args_two {td : TypeDecls} {env : Env} {e f : Expression} {vs : List Value}
    (hlen : [e, f].length = vs.length) (hargs : ∀ p ∈ [e, f].zip vs, Eval td env p.1 p.2) :
    ∃ a b, vs = [a, b] ∧ Eval td env e a ∧ Eval td env f b := by
  obtain ⟨a, b, rfl⟩ := List.length_eq_two_iff.mp hlen.symm
  exact ⟨a, b, rfl, hargs (e, a) (by simp), hargs (f, b) (by simp)⟩

private theorem Eval.zip_one {td : TypeDecls} {env : Env} {e : Expression} {a : Value}
    (he : Eval td env e a) : ∀ p ∈ [e].zip [a], Eval td env p.1 p.2 := by
  simpa using he

private theorem Eval.zip_two {td : TypeDecls} {env : Env} {e f : Expression} {a b : Value}
    (he : Eval td env e a) (hf : Eval td env f b) : ∀ p ∈ [e, f].zip [a, b], Eval td env p.1 p.2 := by
  simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false]
  rintro p (rfl | rfl)
  · exact he
  · exact hf

/-! ## `List.reverse` and `List.length`

A rule each whose result is read off the list and nothing else, so neither makes a call. -/

public theorem Eval.listReverse_intro {td : TypeDecls} {env : Env} {e : Expression}
    {vs : List Value} (he : Eval td env e (.list vs)) :
    Eval td env (.prim (.builtin .listReverse) [] [e]) (.list vs.reverse) :=
  Eval.prim_builtin rfl (Eval.zip_one he) (by simp) (Builtin.replays_reverseImpl.mpr ⟨_, rfl, rfl, rfl⟩)

/-- A reversal inverted: the list its operand produced, reversed. -/
@[grind →] public theorem Eval.listReverse_inv {td : TypeDecls} {env : Env} {e : Expression}
    {v : Value} (h : Eval td env (.prim (.builtin .listReverse) [] [e]) v) :
    ∃ vs, Eval td env e (.list vs) ∧ v = .list vs.reverse := by
  obtain ⟨ws, tr, hlen, hargs, -, hrep⟩ := Eval.prim_builtin_inv h
  obtain ⟨a, rfl, ha⟩ := Eval.args_one hlen hargs
  obtain ⟨vs, hvs, -, rfl⟩ := Builtin.replays_reverseImpl.mp hrep
  simp only [List.cons.injEq, and_true] at hvs
  subst hvs
  exact ⟨vs, ha, rfl⟩

public theorem Eval.listLength_intro {td : TypeDecls} {env : Env} {e : Expression}
    {vs : List Value} (he : Eval td env e (.list vs)) :
    Eval td env (.prim (.builtin .listLength) [] [e]) (.int (vs.length : Int)) :=
  Eval.prim_builtin rfl (Eval.zip_one he) (by simp) (Builtin.replays_lengthImpl.mpr ⟨_, rfl, rfl, rfl⟩)

/-- A length inverted: the list its operand produced, and how many elements it had.  The cast to the
`Int` a `Value.int` holds is the implementation's own, so what this hands back is the `Nat` the list
has and the equation it stands in. -/
@[grind →] public theorem Eval.listLength_inv {td : TypeDecls} {env : Env} {e : Expression}
    {v : Value} (h : Eval td env (.prim (.builtin .listLength) [] [e]) v) :
    ∃ vs, Eval td env e (.list vs) ∧ v = .int (vs.length : Int) := by
  obtain ⟨ws, tr, hlen, hargs, -, hrep⟩ := Eval.prim_builtin_inv h
  obtain ⟨a, rfl, ha⟩ := Eval.args_one hlen hargs
  obtain ⟨vs, hvs, -, rfl⟩ := Builtin.replays_lengthImpl.mp hrep
  simp only [List.cons.injEq, and_true] at hvs
  subst hvs
  exact ⟨vs, ha, rfl⟩

/-! ## `List.map`

One call per element, in order: the element is the one argument, `ArgsHaveType` holds it to the
closure's parameter, and the body is evaluated in the environment the closure captured.  The result
is as long as the list, which is what the lengths agreeing says. -/

public theorem Eval.listMap_intro {td : TypeDecls} {env : Env} {e f : Expression}
    {vs vs' : List Value} {cb : Bindings} {cg : Globals} {ps : Context} {body : Expression}
    (he : Eval td env e (.list vs)) (hf : Eval td env f (.closure cb cg ps body))
    (hlen : vs.length = vs'.length)
    (hat : ∀ p ∈ vs.zip vs', ArgsHaveType td ps [p.1])
    (hev : ∀ p ∈ vs.zip vs', Eval td (Env.extend ⟨cb, cg⟩ ps [p.1]) body p.2) :
    Eval td env (.prim (.builtin .listMap) [] [e, f]) (.list vs') := by
  refine Eval.prim_builtin rfl (Eval.zip_two he hf) (fun c hc => ?_)
    (Builtin.replays_mapImpl.mpr ⟨_, _, _, _, _, _, rfl, hlen, rfl, rfl⟩)
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
  exact ⟨hat p hp, hev p hp⟩

@[grind →] public theorem Eval.listMap_inv {td : TypeDecls} {env : Env} {e f : Expression}
    {v : Value} (h : Eval td env (.prim (.builtin .listMap) [] [e, f]) v) :
    ∃ vs vs' cb cg ps body, Eval td env e (.list vs) ∧ Eval td env f (.closure cb cg ps body) ∧
      vs.length = vs'.length ∧
      (∀ p ∈ vs.zip vs', Eval td (Env.extend ⟨cb, cg⟩ ps [p.1]) body p.2) ∧ v = .list vs' := by
  obtain ⟨ws, tr, hlen, hargs, hcalls, hrep⟩ := Eval.prim_builtin_inv h
  obtain ⟨a, b, rfl, ha, hb⟩ := Eval.args_two hlen hargs
  obtain ⟨vs, vs', cb, cg, ps, body, hws, hlen', rfl, rfl⟩ := Builtin.replays_mapImpl.mp hrep
  simp only [List.cons.injEq, and_true] at hws
  obtain ⟨rfl, rfl⟩ := hws
  exact ⟨vs, vs', cb, cg, ps, body, ha, hb, hlen', fun p hp =>
    (hcalls _ (List.mem_map_of_mem hp)).2, rfl⟩

/-- A mapping's calls, with their `ArgsHaveType` premises kept. -/
public theorem Eval.listMap_inv_args {td : TypeDecls} {env : Env} {e f : Expression}
    {v : Value} (h : Eval td env (.prim (.builtin .listMap) [] [e, f]) v) :
    ∃ vs vs' : List Value, ∃ cb cg ps body, Eval td env e (.list vs) ∧
      Eval td env f (.closure cb cg ps body) ∧ vs.length = vs'.length ∧
      (∀ p ∈ vs.zip vs', ArgsHaveType td ps [p.1]) := by
  obtain ⟨ws, tr, hlen, hargs, hcalls, hrep⟩ := Eval.prim_builtin_inv h
  obtain ⟨a, b, rfl, ha, hb⟩ := Eval.args_two hlen hargs
  obtain ⟨vs, vs', cb, cg, ps, body, hws, hlen', rfl, rfl⟩ := Builtin.replays_mapImpl.mp hrep
  simp only [List.cons.injEq, and_true] at hws
  obtain ⟨rfl, rfl⟩ := hws
  exact ⟨vs, vs', cb, cg, ps, body, ha, hb, hlen', fun p hp =>
    (hcalls _ (List.mem_map_of_mem hp)).1⟩

/-! ## `List.sortBy`

A call per ordered pair of elements, all of them made before anything is sorted.  `cmp` is a Lean
function held to the DSL one at every pair drawn from the list, which is all `mergeSort` ever asks
about — so a sort taken apart hands back *some* such function, enough for every fact about which
elements the result holds and for nothing about their order beyond what the calls answered. -/

public theorem Eval.listSortBy_intro {td : TypeDecls} {env : Env} {e f : Expression}
    {vs : List Value} {cmp : Value → Value → Bool} {cb : Bindings} {cg : Globals} {ps : Context}
    {body : Expression} (he : Eval td env e (.list vs))
    (hf : Eval td env f (.closure cb cg ps body))
    (hat : ∀ a ∈ vs, ∀ b ∈ vs, ArgsHaveType td ps [a, b])
    (hev : ∀ a ∈ vs, ∀ b ∈ vs,
      Eval td (Env.extend ⟨cb, cg⟩ ps [a, b]) body (.bool (cmp a b))) :
    Eval td env (.prim (.builtin .listSortBy) [] [e, f]) (.list (Value.sortWith cmp vs)) := by
  refine Eval.prim_builtin rfl (Eval.zip_two he hf) (fun c hc => ?_)
    (Builtin.replays_sortByImpl_of cmp)
  obtain ⟨a, ha, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
  exact ⟨hat a ha b hb, hev a ha b hb⟩

/-- A sort by a comparison taken apart, with the comparison's answers: the closure, and a `cmp` it
answered at every pair of elements. -/
public theorem Eval.listSortBy_inv_calls {td : TypeDecls} {env : Env} {e f : Expression}
    {v : Value} (h : Eval td env (.prim (.builtin .listSortBy) [] [e, f]) v) :
    ∃ vs cmp cb cg ps body, Eval td env e (.list vs) ∧ Eval td env f (.closure cb cg ps body) ∧
      (∀ a ∈ vs, ∀ b ∈ vs, ArgsHaveType td ps [a, b] ∧
        Eval td (Env.extend ⟨cb, cg⟩ ps [a, b]) body (.bool (cmp a b))) ∧
      v = .list (Value.sortWith cmp vs) := by
  obtain ⟨ws, tr, hlen, hargs, hcalls, hrep⟩ := Eval.prim_builtin_inv h
  obtain ⟨a, b, rfl, ha, hb⟩ := Eval.args_two hlen hargs
  obtain ⟨vs, cb, cg, ps, body, rows, hws, rfl, hpairs⟩ := Builtin.replays_sortByImpl hrep
  simp only [List.cons.injEq, and_true] at hws
  obtain ⟨rfl, rfl⟩ := hws
  -- The call at a pair of positions evaluated the body at the values there, so equal values at two
  -- pairs of positions are one call, and the table is a function of the values.
  have hcall : ∀ i j (hi : i < vs.length) (hj : j < vs.length),
      ArgsHaveType td ps [vs[i], vs[j]] ∧ Eval td (Env.extend ⟨cb, cg⟩ ps [vs[i], vs[j]]) body
        (.bool (Value.tableAt rows i j)) := by
    intro i j hi hj
    obtain ⟨c, hc, hfn, hcargs, hres⟩ := hpairs i j hi hj
    obtain ⟨rfl, rfl, rfl, rfl⟩ := Value.closure.inj hfn
    rw [← hcargs, ← hres]
    exact hcalls c hc
  obtain ⟨cmp, hcmp⟩ := Value.exists_cmp_of_table (T := Value.tableAt rows)
    fun i j i' j' hi hj hi' hj' heqi heqj => by
      have h₁ := (hcall i j hi hj).2
      have h₂ := (hcall i' j' hi' hj').2
      rw [heqi, heqj] at h₁
      exact Value.bool.inj (Eval.unique h₁ h₂)
  refine ⟨vs, cmp, cb, cg, ps, body, ha, hb, fun x hx y hy => ?_,
    congrArg Value.list (Value.sortWithTable_eq hcmp)⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  rw [← hcmp i j hi hj]
  exact hcall i j hi hj

/-- Sorting by a comparison rearranges and nothing else, which is all this says: the `cmp` is
existential, so what is left is that the value is *some* stable sort of the elements.  A proof that
needs the order works from `Eval.listSortBy_inv_calls`, which has the comparison's answers. -/
@[grind →] public theorem Eval.listSortBy_inv {td : TypeDecls} {env : Env} {e f : Expression}
    {v : Value} (h : Eval td env (.prim (.builtin .listSortBy) [] [e, f]) v) :
    ∃ vs cmp, Eval td env e (.list vs) ∧ v = .list (Value.sortWith cmp vs) :=
  let ⟨vs, cmp, _, _, _, _, he, _, _, hv⟩ := Eval.listSortBy_inv_calls h
  ⟨vs, cmp, he, hv⟩

private theorem Eval.args_three {td : TypeDecls} {env : Env} {e f g : Expression} {vs : List Value}
    (hlen : [e, f, g].length = vs.length) (hargs : ∀ p ∈ [e, f, g].zip vs, Eval td env p.1 p.2) :
    ∃ a b c, vs = [a, b, c] ∧ Eval td env e a ∧ Eval td env f b ∧ Eval td env g c := by
  rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, vs⟩⟩⟩⟩ <;> simp at hlen
  exact ⟨a, b, c, rfl, hargs (e, a) (by simp), hargs (f, b) (by simp), hargs (g, c) (by simp)⟩

private theorem Eval.zip_three {td : TypeDecls} {env : Env} {e f g : Expression} {a b c : Value}
    (he : Eval td env e a) (hf : Eval td env f b) (hg : Eval td env g c) :
    ∀ p ∈ [e, f, g].zip [a, b, c], Eval td env p.1 p.2 := by
  simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false]
  rintro p (rfl | rfl | rfl)
  · exact he
  · exact hf
  · exact hg

/-! ## The builtins that make no call

Each is its operands' values and a function of them, as the forms they replace were. -/

public theorem Eval.stringLength_intro {td : TypeDecls} {env : Env} {e : Expression} {s : String}
    (he : Eval td env e (.string s)) :
    Eval td env (.prim (.builtin .stringLength) [] [e]) (.int (s.length : Int)) :=
  Eval.prim_builtin rfl (Eval.zip_one he) (by simp)
    (Builtin.replays_stringLengthImpl.mpr ⟨_, rfl, rfl, rfl⟩)

/-- A string length inverted: the string its operand produced, and its length. -/
@[grind →] public theorem Eval.stringLength_inv {td : TypeDecls} {env : Env} {e : Expression}
    {v : Value} (h : Eval td env (.prim (.builtin .stringLength) [] [e]) v) :
    ∃ s : String, Eval td env e (.string s) ∧ v = .int (s.length : Int) := by
  obtain ⟨ws, tr, hlen, hargs, -, hrep⟩ := Eval.prim_builtin_inv h
  obtain ⟨a, rfl, ha⟩ := Eval.args_one hlen hargs
  obtain ⟨s, hws, -, rfl⟩ := Builtin.replays_stringLengthImpl.mp hrep
  simp only [List.cons.injEq, and_true] at hws
  subst hws
  exact ⟨s, ha, rfl⟩

public theorem Eval.filePathFileName_intro {td : TypeDecls} {env : Env} {e : Expression}
    {s : String} (he : Eval td env e (.string s)) :
    Eval td env (.prim (.builtin .filePathFileName) [] [e]) (.option (s.posixFileName.map .string)) :=
  Eval.prim_builtin rfl (Eval.zip_one he) (by simp)
    (Builtin.replays_filePathFileNameImpl.mpr ⟨_, rfl, rfl, rfl⟩)

/-- A file name inverted: the string its operand produced, and its file name. -/
@[grind →] public theorem Eval.filePathFileName_inv {td : TypeDecls} {env : Env} {e : Expression}
    {v : Value} (h : Eval td env (.prim (.builtin .filePathFileName) [] [e]) v) :
    ∃ s : String, Eval td env e (.string s) ∧ v = .option (s.posixFileName.map .string) := by
  obtain ⟨ws, tr, hlen, hargs, -, hrep⟩ := Eval.prim_builtin_inv h
  obtain ⟨a, rfl, ha⟩ := Eval.args_one hlen hargs
  obtain ⟨s, hws, -, rfl⟩ := Builtin.replays_filePathFileNameImpl.mp hrep
  simp only [List.cons.injEq, and_true] at hws
  subst hws
  exact ⟨s, ha, rfl⟩

public theorem Eval.arrayToList_intro {td : TypeDecls} {env : Env} {a : Expression}
    {vs : Array Value} (ha : Eval td env a (.array vs)) :
    Eval td env (.prim (.builtin .arrayToList) [] [a]) (.list vs.toList) :=
  Eval.prim_builtin rfl (Eval.zip_one ha) (by simp)
    (Builtin.replays_arrayToListImpl.mpr ⟨_, rfl, rfl, rfl⟩)

@[grind →] public theorem Eval.arrayToList_inv {td : TypeDecls} {env : Env} {a : Expression}
    {v : Value} (h : Eval td env (.prim (.builtin .arrayToList) [] [a]) v) :
    ∃ vs, Eval td env a (.array vs) ∧ v = .list vs.toList := by
  obtain ⟨ws, tr, hlen, hargs, -, hrep⟩ := Eval.prim_builtin_inv h
  obtain ⟨x, rfl, hx⟩ := Eval.args_one hlen hargs
  obtain ⟨vs, hws, -, rfl⟩ := Builtin.replays_arrayToListImpl.mp hrep
  simp only [List.cons.injEq, and_true] at hws
  subst hws
  exact ⟨vs, hx, rfl⟩

public theorem Eval.arrayFromList_intro {td : TypeDecls} {env : Env} {l : Expression}
    {vs : List Value} (hl : Eval td env l (.list vs)) :
    Eval td env (.prim (.builtin .arrayFromList) [] [l]) (.array vs.toArray) :=
  Eval.prim_builtin rfl (Eval.zip_one hl) (by simp)
    (Builtin.replays_arrayFromListImpl.mpr ⟨_, rfl, rfl, rfl⟩)

@[grind →] public theorem Eval.arrayFromList_inv {td : TypeDecls} {env : Env} {l : Expression}
    {v : Value} (h : Eval td env (.prim (.builtin .arrayFromList) [] [l]) v) :
    ∃ vs, Eval td env l (.list vs) ∧ v = .array vs.toArray := by
  obtain ⟨ws, tr, hlen, hargs, -, hrep⟩ := Eval.prim_builtin_inv h
  obtain ⟨x, rfl, hx⟩ := Eval.args_one hlen hargs
  obtain ⟨vs, hws, -, rfl⟩ := Builtin.replays_arrayFromListImpl.mp hrep
  simp only [List.cons.injEq, and_true] at hws
  subst hws
  exact ⟨vs, hx, rfl⟩

public theorem Eval.hashmapToList_intro {td : TypeDecls} {env : Env} {m : Expression}
    {kvs : KeyValues} (hm : Eval td env m (.hashmap kvs)) :
    Eval td env (.prim (.builtin .hashmapToList) [] [m])
      (.list (kvs.map fun p => .tuple [p.1, p.2])) :=
  Eval.prim_builtin rfl (Eval.zip_one hm) (by simp)
    (Builtin.replays_hashmapToListImpl.mpr ⟨_, rfl, rfl, rfl⟩)

@[grind →] public theorem Eval.hashmapToList_inv {td : TypeDecls} {env : Env} {m : Expression}
    {vs : List Value} (h : Eval td env (.prim (.builtin .hashmapToList) [] [m]) (.list vs)) :
    ∃ kvs, Eval td env m (.hashmap kvs) ∧ vs = kvs.map fun p => .tuple [p.1, p.2] := by
  obtain ⟨ws, tr, hlen, hargs, -, hrep⟩ := Eval.prim_builtin_inv h
  obtain ⟨x, rfl, hx⟩ := Eval.args_one hlen hargs
  obtain ⟨kvs, hws, -, hv⟩ := Builtin.replays_hashmapToListImpl.mp hrep
  simp only [List.cons.injEq, and_true] at hws
  subst hws
  exact ⟨kvs, hx, Value.list.inj hv⟩

public theorem Eval.min_intro {td : TypeDecls} {env : Env} {e₁ e₂ : Expression} {n₁ n₂ : Int}
    (h₁ : Eval td env e₁ (.int n₁)) (h₂ : Eval td env e₂ (.int n₂)) :
    Eval td env (.prim (.builtin .intMin) [] [e₁, e₂]) (.int (Min.min n₁ n₂)) :=
  Eval.prim_builtin rfl (Eval.zip_two h₁ h₂) (by simp)
    (Builtin.replays_intMinImpl.mpr ⟨_, _, rfl, rfl, rfl⟩)

@[grind →] public theorem Eval.min_inv {td : TypeDecls} {env : Env} {e₁ e₂ : Expression}
    {v : Value} (h : Eval td env (.prim (.builtin .intMin) [] [e₁, e₂]) v) :
    ∃ n₁ n₂ : Int, Eval td env e₁ (.int n₁) ∧ Eval td env e₂ (.int n₂) ∧
      v = .int (Min.min n₁ n₂) := by
  obtain ⟨ws, tr, hlen, hargs, -, hrep⟩ := Eval.prim_builtin_inv h
  obtain ⟨a, b, rfl, ha, hb⟩ := Eval.args_two hlen hargs
  obtain ⟨n₁, n₂, hws, -, rfl⟩ := Builtin.replays_intMinImpl.mp hrep
  simp only [List.cons.injEq, and_true] at hws
  obtain ⟨rfl, rfl⟩ := hws
  exact ⟨n₁, n₂, ha, hb, rfl⟩

public theorem Eval.max_intro {td : TypeDecls} {env : Env} {e₁ e₂ : Expression} {n₁ n₂ : Int}
    (h₁ : Eval td env e₁ (.int n₁)) (h₂ : Eval td env e₂ (.int n₂)) :
    Eval td env (.prim (.builtin .intMax) [] [e₁, e₂]) (.int (Max.max n₁ n₂)) :=
  Eval.prim_builtin rfl (Eval.zip_two h₁ h₂) (by simp)
    (Builtin.replays_intMaxImpl.mpr ⟨_, _, rfl, rfl, rfl⟩)

@[grind →] public theorem Eval.max_inv {td : TypeDecls} {env : Env} {e₁ e₂ : Expression}
    {v : Value} (h : Eval td env (.prim (.builtin .intMax) [] [e₁, e₂]) v) :
    ∃ n₁ n₂ : Int, Eval td env e₁ (.int n₁) ∧ Eval td env e₂ (.int n₂) ∧
      v = .int (Max.max n₁ n₂) := by
  obtain ⟨ws, tr, hlen, hargs, -, hrep⟩ := Eval.prim_builtin_inv h
  obtain ⟨a, b, rfl, ha, hb⟩ := Eval.args_two hlen hargs
  obtain ⟨n₁, n₂, hws, -, rfl⟩ := Builtin.replays_intMaxImpl.mp hrep
  simp only [List.cons.injEq, and_true] at hws
  obtain ⟨rfl, rfl⟩ := hws
  exact ⟨n₁, n₂, ha, hb, rfl⟩

public theorem Eval.listIndex_intro {td : TypeDecls} {env : Env} {l i : Expression}
    {vs : List Value} {n : Int} (hl : Eval td env l (.list vs)) (hi : Eval td env i (.int n)) :
    Eval td env (.prim (.builtin .listIndex) [] [l, i]) (.option (Value.index? vs n)) :=
  Eval.prim_builtin rfl (Eval.zip_two hl hi) (by simp)
    (Builtin.replays_listIndexImpl.mpr ⟨_, _, rfl, rfl, rfl⟩)

/-- An index inverted: the list, the position, and the option `Value.index?` made of the two. -/
@[grind →] public theorem Eval.listIndex_inv {td : TypeDecls} {env : Env} {l i : Expression}
    {v : Value} (h : Eval td env (.prim (.builtin .listIndex) [] [l, i]) v) :
    ∃ vs n, Eval td env l (.list vs) ∧ Eval td env i (.int n) ∧
      v = .option (Value.index? vs n) := by
  obtain ⟨ws, tr, hlen, hargs, -, hrep⟩ := Eval.prim_builtin_inv h
  obtain ⟨a, b, rfl, ha, hb⟩ := Eval.args_two hlen hargs
  obtain ⟨vs, n, hws, -, rfl⟩ := Builtin.replays_listIndexImpl.mp hrep
  simp only [List.cons.injEq, and_true] at hws
  obtain ⟨rfl, rfl⟩ := hws
  exact ⟨vs, n, ha, hb, rfl⟩

public theorem Eval.arrayIndex_intro {td : TypeDecls} {env : Env} {a i : Expression}
    {vs : Array Value} {n : Int} (ha : Eval td env a (.array vs)) (hi : Eval td env i (.int n)) :
    Eval td env (.prim (.builtin .arrayIndex) [] [a, i]) (.option (Value.arrayIndex? vs n)) :=
  Eval.prim_builtin rfl (Eval.zip_two ha hi) (by simp)
    (Builtin.replays_arrayIndexImpl.mpr ⟨_, _, rfl, rfl, rfl⟩)

/-- An array index inverted: the array, the position, and what `Value.arrayIndex?` read there. -/
@[grind →] public theorem Eval.arrayIndex_inv {td : TypeDecls} {env : Env} {a i : Expression}
    {v : Value} (h : Eval td env (.prim (.builtin .arrayIndex) [] [a, i]) v) :
    ∃ vs n, Eval td env a (.array vs) ∧ Eval td env i (.int n) ∧
      v = .option (Value.arrayIndex? vs n) := by
  obtain ⟨ws, tr, hlen, hargs, -, hrep⟩ := Eval.prim_builtin_inv h
  obtain ⟨x, y, rfl, hx, hy⟩ := Eval.args_two hlen hargs
  obtain ⟨vs, n, hws, -, rfl⟩ := Builtin.replays_arrayIndexImpl.mp hrep
  simp only [List.cons.injEq, and_true] at hws
  obtain ⟨rfl, rfl⟩ := hws
  exact ⟨vs, n, hx, hy, rfl⟩

/-! ## Hashmaps

The empty map takes its two types as type arguments and no operand.  A put and a get compare keys
along the map, and a key it cannot be compared with leaves them stuck, which is the `KeyValues`
premise each carries. -/

public theorem Eval.hashmapEmpty_intro {td : TypeDecls} {env : Env} {kt vt : Ty} :
    Eval td env (.prim (.builtin .hashmapEmpty) [kt, vt] []) (.hashmap []) :=
  Eval.prim_builtin rfl (by simp) (by simp) (Builtin.replays_hashmapEmptyImpl.mpr ⟨rfl, rfl, rfl⟩)

@[grind →] public theorem Eval.hashmapEmpty_inv {td : TypeDecls} {env : Env} {tys : List Ty}
    {v : Value} (h : Eval td env (.prim (.builtin .hashmapEmpty) tys []) v) : v = .hashmap [] := by
  obtain ⟨ws, tr, hlen, -, -, hrep⟩ := Eval.prim_builtin_inv h
  obtain ⟨-, -, rfl⟩ := Builtin.replays_hashmapEmptyImpl.mp hrep
  rfl

public theorem Eval.hashmapPut_intro {td : TypeDecls} {env : Env} {m k v : Expression}
    {kvs kvs' : KeyValues} {vk vv : Value} (hm : Eval td env m (.hashmap kvs))
    (hk : Eval td env k vk) (hv : Eval td env v vv) (herase : KeyValues.erase? kvs vk = some kvs') :
    Eval td env (.prim (.builtin .hashmapPut) [] [m, k, v]) (.hashmap ((vk, vv) :: kvs')) :=
  Eval.prim_builtin rfl (Eval.zip_three hm hk hv) (by simp)
    (Builtin.replays_hashmapPutImpl.mpr ⟨_, _, _, _, rfl, herase, rfl, rfl⟩)

/-- A put inverted: the map, the key, the value, and the erase the new binding went in front of. -/
@[grind →] public theorem Eval.hashmapPut_inv {td : TypeDecls} {env : Env} {m k v : Expression}
    {w : Value} (h : Eval td env (.prim (.builtin .hashmapPut) [] [m, k, v]) w) :
    ∃ kvs vk vv kvs', Eval td env m (.hashmap kvs) ∧ Eval td env k vk ∧ Eval td env v vv ∧
      KeyValues.erase? kvs vk = some kvs' ∧ w = .hashmap ((vk, vv) :: kvs') := by
  obtain ⟨ws, tr, hlen, hargs, -, hrep⟩ := Eval.prim_builtin_inv h
  obtain ⟨a, b, c, rfl, ha, hb, hc⟩ := Eval.args_three hlen hargs
  obtain ⟨kvs, vk, vv, kvs', hws, herase, -, rfl⟩ := Builtin.replays_hashmapPutImpl.mp hrep
  simp only [List.cons.injEq, and_true] at hws
  obtain ⟨rfl, rfl, rfl⟩ := hws
  exact ⟨_, _, _, _, ha, hb, hc, herase, rfl⟩

public theorem Eval.hashmapGet_intro {td : TypeDecls} {env : Env} {m k : Expression}
    {kvs : KeyValues} {vk : Value} {o : Option Value} (hm : Eval td env m (.hashmap kvs))
    (hk : Eval td env k vk) (hlookup : KeyValues.lookup? kvs vk = some o) :
    Eval td env (.prim (.builtin .hashmapGet) [] [m, k]) (.option o) :=
  Eval.prim_builtin rfl (Eval.zip_two hm hk) (by simp)
    (Builtin.replays_hashmapGetImpl.mpr ⟨_, _, _, rfl, hlookup, rfl, rfl⟩)

/-- A get inverted, at the option it answered with: the map, the key, and the lookup. -/
@[grind →] public theorem Eval.hashmapGet_inv {td : TypeDecls} {env : Env} {m k : Expression}
    {o : Option Value} (h : Eval td env (.prim (.builtin .hashmapGet) [] [m, k]) (.option o)) :
    ∃ kvs vk, Eval td env m (.hashmap kvs) ∧ Eval td env k vk ∧
      KeyValues.lookup? kvs vk = some o := by
  obtain ⟨ws, tr, hlen, hargs, -, hrep⟩ := Eval.prim_builtin_inv h
  obtain ⟨a, b, rfl, ha, hb⟩ := Eval.args_two hlen hargs
  obtain ⟨kvs, vk, o', hws, hl, -, hv⟩ := Builtin.replays_hashmapGetImpl.mp hrep
  simp only [List.cons.injEq, and_true] at hws
  obtain ⟨rfl, rfl⟩ := hws
  obtain rfl := Value.option.inj hv
  exact ⟨_, _, ha, hb, hl⟩

private theorem List.zip_keys {kvs kvs' : List (Value × Value)}
    (h : kvs.map Prod.fst = kvs'.map Prod.fst) :
    (kvs.zip (kvs'.map Prod.snd)).map (fun q => (q.1.1, q.2)) = kvs' := by
  induction kvs generalizing kvs' with
  | nil => cases kvs' <;> simp_all
  | cons p kvs ih =>
    cases kvs' with
    | nil => simp at h
    | cons p' kvs' =>
      simp only [List.map_cons, List.cons.injEq] at h
      simp [ih h.2, h.1]

/-- A mapping over a hashmap: one call per binding, with the key and the value, binding the key to
what it answered.  The keys are the map's own, which is what the first premise over `kvs'` says. -/
public theorem Eval.hashmapMap_intro {td : TypeDecls} {env : Env} {m f : Expression}
    {kvs kvs' : KeyValues} {cb : Bindings} {cg : Globals} {ps : Context} {body : Expression}
    (hm : Eval td env m (.hashmap kvs)) (hf : Eval td env f (.closure cb cg ps body))
    (hkeys : kvs.map Prod.fst = kvs'.map Prod.fst)
    (hat : ∀ p ∈ kvs.zip kvs', ArgsHaveType td ps [p.1.1, p.1.2])
    (hev : ∀ p ∈ kvs.zip kvs', Eval td (Env.extend ⟨cb, cg⟩ ps [p.1.1, p.1.2]) body p.2.2) :
    Eval td env (.prim (.builtin .hashmapMap) [] [m, f]) (.hashmap kvs') := by
  have hlen : kvs.length = (kvs'.map Prod.snd).length := by
    simpa using congrArg List.length hkeys
  refine Eval.prim_builtin rfl (Eval.zip_two hm hf) (fun c hc => ?_)
    (Builtin.replays_hashmapMapImpl.mpr ⟨_, _, _, _, _, _, rfl, hlen, rfl, by
      rw [List.zip_keys hkeys]⟩)
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  rw [List.zip_map_right] at hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  exact ⟨hat p hp, hev p hp⟩

/-! ## The list operations that call a function

A filter and a search hold their predicate to a `bool` at each element they ask about, a flat
mapping its function to a list, a sort by a key reads one key per element, and a fold threads its
accumulator through one call per element. -/

private theorem List.eq_map_of_forall_zip {α β : Type} {f : α → β} :
    ∀ {xs : List α} {ys : List β}, xs.length = ys.length → (∀ q ∈ xs.zip ys, q.2 = f q.1) →
      ys = xs.map f
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp at h
  | x :: xs, y :: ys, hlen, h => by
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨h (x, y) (by simp),
      List.eq_map_of_forall_zip (by simpa using hlen) fun q hq => h q (by simp [hq])⟩

private theorem List.filter_zip_map {α : Type} {p : α → Bool} :
    ∀ {xs : List α}, ((xs.zip (xs.map p)).filter (·.2)).map (·.1) = xs.filter p
  | [] => rfl
  | x :: xs => by
    cases hx : p x <;> simp [hx, List.filter_zip_map (xs := xs)]

private theorem List.mem_zip_map_self {α β : Type} {f : α → β} {xs : List α} {q : α × β}
    (h : q ∈ xs.zip (xs.map f)) : q.1 ∈ xs ∧ q.2 = f q.1 := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · exact ⟨List.mem_cons_of_mem _ (ih h).1, (ih h).2⟩

private theorem List.mem_zip_map_self_of_mem {α β : Type} {f : α → β} {xs : List α} {u : α}
    (h : u ∈ xs) : (u, f u) ∈ xs.zip (xs.map f) := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at h ⊢
    rcases h with rfl | h
    · exact .inl rfl
    · exact .inr (ih h)

public theorem Eval.listFilter_intro {td : TypeDecls} {env : Env} {e f : Expression}
    {vs : List Value} {p : Value → Bool} {cb : Bindings} {cg : Globals} {ps : Context}
    {body : Expression} (he : Eval td env e (.list vs))
    (hf : Eval td env f (.closure cb cg ps body)) (hat : ∀ u ∈ vs, ArgsHaveType td ps [u])
    (hev : ∀ u ∈ vs, Eval td (Env.extend ⟨cb, cg⟩ ps [u]) body (.bool (p u))) :
    Eval td env (.prim (.builtin .listFilter) [] [e, f]) (.list (vs.filter p)) := by
  have hrep := Builtin.replays_filterImpl.mpr
    ⟨vs, vs.map p, cb, cg, ps, body, rfl, by simp, rfl, rfl⟩
  rw [List.filter_zip_map] at hrep
  refine Eval.prim_builtin rfl (Eval.zip_two he hf) (fun c hc => ?_) hrep
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  obtain ⟨hu, hq2⟩ := List.mem_zip_map_self hq
  rw [hq2]
  exact ⟨hat _ hu, hev _ hu⟩

/-- A filter inverted: the list, the predicate's answer at every element, and the value as the
filtering of the one by the other.  `p` is *some* Lean predicate agreeing with the DSL one on the
elements of the list. -/
@[grind →] public theorem Eval.listFilter_inv {td : TypeDecls} {env : Env} {e f : Expression}
    {v : Value} (h : Eval td env (.prim (.builtin .listFilter) [] [e, f]) v) :
    ∃ vs p cb cg ps body, Eval td env e (.list vs) ∧ Eval td env f (.closure cb cg ps body) ∧
      (∀ u ∈ vs, Eval td (Env.extend ⟨cb, cg⟩ ps [u]) body (.bool (p u))) ∧
        v = .list (vs.filter p) := by
  classical
  obtain ⟨ws, tr, hlen, hargs, hcalls, hrep⟩ := Eval.prim_builtin_inv h
  obtain ⟨a, b, rfl, ha, hb⟩ := Eval.args_two hlen hargs
  obtain ⟨vs, bs, cb, cg, ps, body, hws, hlen', rfl, rfl⟩ := Builtin.replays_filterImpl.mp hrep
  simp only [List.cons.injEq, and_true] at hws
  obtain ⟨rfl, rfl⟩ := hws
  have hev : ∀ q ∈ vs.zip bs, Eval td (Env.extend ⟨cb, cg⟩ ps [q.1]) body (.bool q.2) :=
    fun q hq => (hcalls _ (List.mem_map_of_mem hq)).2
  -- What the body answered at an element, read off the one evaluation it has there.
  let p : Value → Bool := fun u => decide (Eval td (Env.extend ⟨cb, cg⟩ ps [u]) body (.bool true))
  have hp : ∀ q ∈ vs.zip bs, q.2 = p q.1 := by
    rintro ⟨u, b⟩ hq
    have hu := hev _ hq
    simp only [p] at hu ⊢
    cases b with
    | true => simp [hu]
    | false =>
      simp only [Bool.false_eq, decide_eq_false_iff_not]
      intro ht
      exact absurd (Eval.unique hu ht) (by simp)
  obtain rfl := List.eq_map_of_forall_zip hlen' hp
  refine ⟨vs, p, cb, cg, ps, body, ha, hb, fun u hu => ?_, by rw [List.filter_zip_map]⟩
  exact hev (u, p u) (List.mem_zip_map_self_of_mem hu)

public theorem Eval.listFlatMap_intro {td : TypeDecls} {env : Env} {e f : Expression}
    {vs : List Value} {vss : List (List Value)} {cb : Bindings} {cg : Globals} {ps : Context}
    {body : Expression} (he : Eval td env e (.list vs))
    (hf : Eval td env f (.closure cb cg ps body)) (hlen : vs.length = vss.length)
    (hat : ∀ p ∈ vs.zip vss, ArgsHaveType td ps [p.1])
    (hev : ∀ p ∈ vs.zip vss, Eval td (Env.extend ⟨cb, cg⟩ ps [p.1]) body (.list p.2)) :
    Eval td env (.prim (.builtin .listFlatMap) [] [e, f]) (.list vss.flatten) := by
  refine Eval.prim_builtin rfl (Eval.zip_two he hf) (fun c hc => ?_)
    (Builtin.replays_flatMapImpl.mpr ⟨_, _, _, _, _, _, rfl, hlen, rfl, rfl⟩)
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
  exact ⟨hat p hp, hev p hp⟩

@[grind →] public theorem Eval.listFlatMap_inv {td : TypeDecls} {env : Env} {e f : Expression}
    {v : Value} (h : Eval td env (.prim (.builtin .listFlatMap) [] [e, f]) v) :
    ∃ vs vss cb cg ps body, Eval td env e (.list vs) ∧ Eval td env f (.closure cb cg ps body) ∧
      vs.length = vss.length ∧
      (∀ p ∈ vs.zip vss, Eval td (Env.extend ⟨cb, cg⟩ ps [p.1]) body (.list p.2)) ∧
      v = .list vss.flatten := by
  obtain ⟨ws, tr, hlen, hargs, hcalls, hrep⟩ := Eval.prim_builtin_inv h
  obtain ⟨a, b, rfl, ha, hb⟩ := Eval.args_two hlen hargs
  obtain ⟨vs, vss, cb, cg, ps, body, hws, hlen', rfl, rfl⟩ := Builtin.replays_flatMapImpl.mp hrep
  simp only [List.cons.injEq, and_true] at hws
  obtain ⟨rfl, rfl⟩ := hws
  exact ⟨vs, vss, cb, cg, ps, body, ha, hb, hlen', fun p hp =>
    (hcalls _ (List.mem_map_of_mem hp)).2, rfl⟩

/-- A search that found something: every element before `w` answered `false`, and `w` answered
`true`.  The elements after it are never handed to the predicate. -/
public theorem Eval.listFindIndex_some_intro {td : TypeDecls} {env : Env} {e f : Expression}
    {pre post : List Value} {w : Value} {cb : Bindings} {cg : Globals} {ps : Context}
    {body : Expression} (he : Eval td env e (.list (pre ++ w :: post)))
    (hf : Eval td env f (.closure cb cg ps body)) (hatpre : ∀ u ∈ pre, ArgsHaveType td ps [u])
    (hpre : ∀ u ∈ pre, Eval td (Env.extend ⟨cb, cg⟩ ps [u]) body (.bool false))
    (hatw : ArgsHaveType td ps [w])
    (hw : Eval td (Env.extend ⟨cb, cg⟩ ps [w]) body (.bool true)) :
    Eval td env (.prim (.builtin .listFindIndex) [] [e, f])
      (.option (some (.int (pre.length : Int)))) := by
  refine Eval.prim_builtin rfl (Eval.zip_two he hf) (fun c hc => ?_)
    (Builtin.replays_findIndexImpl.mpr
      ⟨_, _, _, _, _, _, rfl, Builtin.replays_findIdx_found, rfl⟩)
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hc
    exact ⟨hatpre u hu, hpre u hu⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc
    exact ⟨hatw, hw⟩

/-- And a search that found nothing, having asked about every element. -/
public theorem Eval.listFindIndex_none_intro {td : TypeDecls} {env : Env} {e f : Expression}
    {vs : List Value} {cb : Bindings} {cg : Globals} {ps : Context} {body : Expression}
    (he : Eval td env e (.list vs)) (hf : Eval td env f (.closure cb cg ps body))
    (hat : ∀ u ∈ vs, ArgsHaveType td ps [u])
    (hall : ∀ u ∈ vs, Eval td (Env.extend ⟨cb, cg⟩ ps [u]) body (.bool false)) :
    Eval td env (.prim (.builtin .listFindIndex) [] [e, f]) (.option none) := by
  refine Eval.prim_builtin rfl (Eval.zip_two he hf) (fun c hc => ?_)
    (Builtin.replays_findIndexImpl.mpr ⟨_, _, _, _, _, _, rfl, Builtin.replays_findIdx_none, rfl⟩)
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hc
  exact ⟨hat u hu, hall u hu⟩

/-- A search inverted: an index, with every element before it turned down and the one at it
accepted, or the empty option with every element turned down.  `post` is never asked about. -/
@[grind →] public theorem Eval.listFindIndex_inv {td : TypeDecls} {env : Env} {e f : Expression}
    {v : Value} (h : Eval td env (.prim (.builtin .listFindIndex) [] [e, f]) v) :
    ∃ vs cb cg ps body, Eval td env e (.list vs) ∧ Eval td env f (.closure cb cg ps body) ∧
      ((∃ pre w post,
            vs = pre ++ w :: post ∧
              (∀ u ∈ pre, Eval td (Env.extend ⟨cb, cg⟩ ps [u]) body (.bool false)) ∧
                Eval td (Env.extend ⟨cb, cg⟩ ps [w]) body (.bool true) ∧
                  v = .option (some (.int (pre.length : Int)))) ∨
        (∀ u ∈ vs, Eval td (Env.extend ⟨cb, cg⟩ ps [u]) body (.bool false)) ∧ v = .option none) := by
  obtain ⟨ws, tr, hlen, hargs, hcalls, hrep⟩ := Eval.prim_builtin_inv h
  obtain ⟨a, b, rfl, ha, hb⟩ := Eval.args_two hlen hargs
  obtain ⟨vs, cb, cg, ps, body, r, hws, hr, rfl⟩ := Builtin.replays_findIndexImpl.mp hrep
  simp only [List.cons.injEq, and_true] at hws
  obtain ⟨rfl, rfl⟩ := hws
  refine ⟨vs, cb, cg, ps, body, ha, hb, ?_⟩
  rcases Builtin.replays_findIdx hr with ⟨pre, w, post, rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inl ⟨pre, w, post, rfl,
      fun u hu => (hcalls _ (List.mem_append_left _ (List.mem_map_of_mem hu))).2,
      (hcalls _ (List.mem_append_right _ (List.mem_singleton_self _))).2, rfl⟩
  · exact .inr ⟨fun u hu => (hcalls _ (List.mem_map_of_mem hu)).2, rfl⟩

public theorem Eval.listSortOn_intro {td : TypeDecls} {env : Env} {e f : Expression}
    {vs ks : List Value} {cb : Bindings} {cg : Globals} {ps : Context} {body : Expression}
    (he : Eval td env e (.list vs)) (hf : Eval td env f (.closure cb cg ps body))
    (hlen : vs.length = ks.length) (hat : ∀ p ∈ vs.zip ks, ArgsHaveType td ps [p.1])
    (hev : ∀ p ∈ vs.zip ks, Eval td (Env.extend ⟨cb, cg⟩ ps [p.1]) body p.2)
    (hcmp : ∀ k ∈ ks, ∀ k' ∈ ks, (Value.cmp? k k').isSome) :
    Eval td env (.prim (.builtin .listSortOn) [] [e, f])
      (.list ((Value.sortByKey (vs.zip ks)).map Prod.fst)) := by
  refine Eval.prim_builtin rfl (Eval.zip_two he hf) (fun c hc => ?_)
    (Builtin.replays_sortOnImpl.mpr ⟨_, _, _, _, _, _, rfl, hlen, rfl, hcmp, rfl⟩)
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
  exact ⟨hat p hp, hev p hp⟩

/-- The keys are what the order is read off, so they are what this hands back beside the elements.
The comparability of the keys is dropped with the `ArgsHaveType` premises. -/
@[grind →] public theorem Eval.listSortOn_inv {td : TypeDecls} {env : Env} {e f : Expression}
    {v : Value} (h : Eval td env (.prim (.builtin .listSortOn) [] [e, f]) v) :
    ∃ vs ks cb cg ps body, Eval td env e (.list vs) ∧ Eval td env f (.closure cb cg ps body) ∧
      vs.length = ks.length ∧
      (∀ p ∈ vs.zip ks, Eval td (Env.extend ⟨cb, cg⟩ ps [p.1]) body p.2) ∧
      v = .list ((Value.sortByKey (vs.zip ks)).map Prod.fst) := by
  obtain ⟨ws, tr, hlen, hargs, hcalls, hrep⟩ := Eval.prim_builtin_inv h
  obtain ⟨a, b, rfl, ha, hb⟩ := Eval.args_two hlen hargs
  obtain ⟨vs, ks, cb, cg, ps, body, hws, hlen', rfl, -, rfl⟩ := Builtin.replays_sortOnImpl.mp hrep
  simp only [List.cons.injEq, and_true] at hws
  obtain ⟨rfl, rfl⟩ := hws
  exact ⟨vs, ks, cb, cg, ps, body, ha, hb, hlen', fun p hp =>
    (hcalls _ (List.mem_map_of_mem hp)).2, rfl⟩

/-- A left fold: `accs` are the accumulators after each step, and `List.foldSteps` pairs each call's
arguments with what it answered. -/
public theorem Eval.listFoldl_intro {td : TypeDecls} {env : Env} {e i f : Expression}
    {vs accs : List Value} {a v : Value} {cb : Bindings} {cg : Globals} {ps : Context}
    {body : Expression} (he : Eval td env e (.list vs)) (hi : Eval td env i a)
    (hf : Eval td env f (.closure cb cg ps body)) (hlen : vs.length = accs.length)
    (hat : ∀ p ∈ List.foldSteps a vs accs, ArgsHaveType td ps [p.1.1, p.1.2])
    (hev : ∀ p ∈ List.foldSteps a vs accs,
      Eval td (Env.extend ⟨cb, cg⟩ ps [p.1.1, p.1.2]) body p.2)
    (hlast : accs.getLastD a = v) :
    Eval td env (.prim (.builtin .listFoldl) [] [e, i, f]) v := by
  subst hlast
  refine Eval.prim_builtin rfl (Eval.zip_three he hi hf) (fun c hc => ?_)
    (Builtin.replays_foldlImpl.mpr ⟨_, _, _, _, _, _, _, rfl, hlen, rfl, rfl⟩)
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
  exact ⟨hat p hp, hev p hp⟩

/-- A fold inverted: the list, the initial accumulator, the closure, and the run of calls ending at
the value. -/
@[grind →] public theorem Eval.listFoldl_inv {td : TypeDecls} {env : Env} {e i f : Expression}
    {v : Value} (h : Eval td env (.prim (.builtin .listFoldl) [] [e, i, f]) v) :
    ∃ vs a accs cb cg ps body, Eval td env e (.list vs) ∧ Eval td env i a ∧
      Eval td env f (.closure cb cg ps body) ∧ vs.length = accs.length ∧
      (∀ p ∈ List.foldSteps a vs accs,
        Eval td (Env.extend ⟨cb, cg⟩ ps [p.1.1, p.1.2]) body p.2) ∧ v = accs.getLastD a := by
  obtain ⟨ws, tr, hlen, hargs, hcalls, hrep⟩ := Eval.prim_builtin_inv h
  obtain ⟨x, y, z, rfl, hx, hy, hz⟩ := Eval.args_three hlen hargs
  obtain ⟨vs, a, accs, cb, cg, ps, body, hws, hlen', rfl, rfl⟩ :=
    Builtin.replays_foldlImpl.mp hrep
  simp only [List.cons.injEq, and_true] at hws
  obtain ⟨rfl, rfl, rfl⟩ := hws
  exact ⟨_, _, accs, cb, cg, ps, body, hx, hy, hz, hlen', fun p hp =>
    (hcalls _ (List.mem_map_of_mem hp)).2, rfl⟩

/-- `Eval.listSortOn_inv` with the comparability of the keys kept. -/
public theorem Eval.listSortOn_inv_cmp {td : TypeDecls} {env : Env} {e f : Expression}
    {v : Value} (h : Eval td env (.prim (.builtin .listSortOn) [] [e, f]) v) :
    ∃ vs ks cb cg ps body, Eval td env e (.list vs) ∧ Eval td env f (.closure cb cg ps body) ∧
      vs.length = ks.length ∧
      (∀ p ∈ vs.zip ks, Eval td (Env.extend ⟨cb, cg⟩ ps [p.1]) body p.2) ∧
      (∀ k ∈ ks, ∀ k' ∈ ks, (Value.cmp? k k').isSome) ∧
      v = .list ((Value.sortByKey (vs.zip ks)).map Prod.fst) := by
  obtain ⟨ws, tr, hlen, hargs, hcalls, hrep⟩ := Eval.prim_builtin_inv h
  obtain ⟨a, b, rfl, ha, hb⟩ := Eval.args_two hlen hargs
  obtain ⟨vs, ks, cb, cg, ps, body, hws, hlen', rfl, hcmp, rfl⟩ :=
    Builtin.replays_sortOnImpl.mp hrep
  simp only [List.cons.injEq, and_true] at hws
  obtain ⟨rfl, rfl⟩ := hws
  exact ⟨vs, ks, cb, cg, ps, body, ha, hb, hlen', fun p hp =>
    (hcalls _ (List.mem_map_of_mem hp)).2, hcmp, rfl⟩

private theorem List.zip_keyed {kvs : List (Value × Value)} :
    ∀ {ws : List Value}, kvs.length = ws.length →
      kvs.zip ((kvs.zip ws).map fun q => (q.1.1, q.2)) =
        (kvs.zip ws).map fun q => (q.1, (q.1.1, q.2)) := by
  induction kvs with
  | nil => intro ws _; simp
  | cons p kvs ih =>
    intro ws hlen
    cases ws with
    | nil => simp at hlen
    | cons w ws => simp [ih (by simpa using hlen)]

/-- A mapping over a hashmap inverted: the map, the closure, the bindings it produced with the keys
kept, and each call's arguments fitting and its body answering. -/
public theorem Eval.hashmapMap_inv {td : TypeDecls} {env : Env} {m f : Expression} {v : Value}
    (h : Eval td env (.prim (.builtin .hashmapMap) [] [m, f]) v) :
    ∃ kvs kvs' cb cg ps body, Eval td env m (.hashmap kvs) ∧
      Eval td env f (.closure cb cg ps body) ∧ kvs.map Prod.fst = kvs'.map Prod.fst ∧
      (∀ p ∈ kvs.zip kvs', ArgsHaveType td ps [p.1.1, p.1.2]) ∧
      (∀ p ∈ kvs.zip kvs', Eval td (Env.extend ⟨cb, cg⟩ ps [p.1.1, p.1.2]) body p.2.2) ∧
      v = .hashmap kvs' := by
  obtain ⟨ws, tr, hlen, hargs, hcalls, hrep⟩ := Eval.prim_builtin_inv h
  obtain ⟨a, b, rfl, ha, hb⟩ := Eval.args_two hlen hargs
  obtain ⟨kvs, ws', cb, cg, ps, body, hws, hlen', rfl, rfl⟩ := Builtin.replays_hashmapMapImpl.mp hrep
  simp only [List.cons.injEq, and_true] at hws
  obtain ⟨rfl, rfl⟩ := hws
  have hkeys : kvs.map Prod.fst = ((kvs.zip ws').map fun q => (q.1.1, q.2)).map Prod.fst := by
    have := congrArg (List.map Prod.fst) (List.map_fst_zip (Nat.le_of_eq hlen'))
    simpa [List.map_map, Function.comp_def] using this.symm
  refine ⟨kvs, _, cb, cg, ps, body, ha, hb, hkeys, fun p hp => ?_, fun p hp => ?_, rfl⟩ <;>
  · rw [List.zip_keyed hlen'] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    first
    | exact (hcalls _ (List.mem_map_of_mem hq)).1
    | exact (hcalls _ (List.mem_map_of_mem hq)).2
