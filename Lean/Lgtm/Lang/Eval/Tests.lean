module

import Lgtm.Lang.Eval
import Lgtm.Lang.Eval.Builtins
import Lgtm.Lang.Syntax
meta import Lgtm.Lang.Eval
meta import Lgtm.Lang.Syntax

/-! # Tests for the relational semantics

Examples of `Eval`, `FuncDecl.Apply` and `Program.Apply`: what each form evaluates to, where it
gets stuck, and proofs about declarations carried out through the relation. Examples concluding
`v.HasType` exercise type soundness (`Eval.hasType` and friends). -/

/-- Add `x` to one less than `y`. -/
@[lgtm] private def addPred as"add-pred"(x : int)(y : int) : int := x + (y - 1)

-- A simple proof by inverting `Eval`.
private theorem addPred.trivial_positive (x y res : Value) (hXPos : ∀ xv, .int xv = x → xv >= 1)
    (hYPos : ∀ yv, .int yv = y → yv >= 1) (hRes : FuncDecl.Apply addPred {} [] [x, y] res) :
    ∃ resv, res = .int resv ∧ resv > 0 := by
  obtain ⟨-, -, hbody⟩ := hRes
  cases hbody with
  | EPlus _ _ h₁ h₂ =>
    cases h₁ with
    | EVarRef _ hlx =>
      cases h₂ with
      | EMinus _ _ h₃ h₄ =>
        cases h₃ with
        | EVarRef _ hly =>
          cases h₄ with
          | EIntLit
            _ =>
            simp [addPred, FuncDecl.callEnv, Env.extend, Globals.env, Env.lookup,
              List.lookup] at hlx hly
            grind

example : FuncDecl.Apply addPred {} [] [.int 2, .int 5] (.int 6) :=
  .EApply _ (.cons "x" (.int 2) (.cons "y" (.int 5) .nil))
    (.EPlus (n₁ := 2) (n₂ := 5 - 1) _ _ (.EVarRef "x" rfl)
      (.EMinus _ _ (.EVarRef "y" rfl) (.EIntLit 1)))

-- The result type follows from `addPred` being well typed, not from these arguments.
example (v : Value) (h : FuncDecl.Apply addPred {} [] [.int 2, .int 5] v) : v.HasType {} .int :=
  h.hasType Globals.wellTyped_nil (by simp [addPred, List.lookup])

-- Wrong arity is stuck, even if the body would not use the missing argument.
example (v : Value) : ¬FuncDecl.Apply addPred {} [] [.int 2] v := by
  rintro ⟨-, hargs, -⟩
  cases hargs with
  | cons _ _ hrest => cases hrest

/-- Put `x` on the front of `xs`. -/
@[lgtm] private def cons(x : int)(xs : list int) : list int := x :: xs

/-- A one-element list has the list type of its element. -/
private theorem hasType_singleton {v : Value} {t : Ty} (h : v.HasType td t) :
    Value.HasType td (.list [v]) (.list t) :=
  .list (by simpa using h)

example : FuncDecl.Apply cons {} [] [.int 1, .list [.int 2]] (.list [.int 1, .int 2]) :=
  .EApply _ (.cons "x" (.int 1) (.cons "xs" (hasType_singleton (.int 2)) .nil))
    (.ECons _ _ (.EVarRef "x" rfl) (.EVarRef "xs" rfl))

-- An ill-typed argument is rejected at the call, not when the body reads it.
example (v : Value) : ¬FuncDecl.Apply cons {} [] [.int 1, .int 2] v := by
  rintro ⟨-, hargs, -⟩
  cases hargs with
  | cons _ _ hrest =>
    cases hrest with
    | cons _ hv _ => cases hv

/-- Reverse `xs` with `x` on the front. -/
@[lgtm] private def revCons as"rev-cons"(x : int)(xs : list int) : list int := List.reverse(x :: xs)

/-- A list of `int`s has type `.list .int`. -/
private theorem hasType_intList {is : List Int} :
    Value.HasType td (.list (is.map .int)) (.list .int) :=
  .list (by simp)

example :
    FuncDecl.Apply revCons {} [] [.int 1, .list [.int 2, .int 3]]
      (.list [.int 3, .int 2, .int 1]) :=
  .EApply _ (.cons "x" (.int 1) (.cons "xs" (hasType_intList (is := [2, 3])) .nil))
    (Eval.listReverse_intro (vs := [.int 1, .int 2, .int 3])
      (.ECons _ _ (.EVarRef "x" rfl) (.EVarRef "xs" rfl)))

-- Reversing an `int` does not type check.
example : ¬({ revCons with body := [lgtm| List.reverse(x)] } : FuncDecl).WellTyped {} [] := by
  simp [revCons, List.lookup]

/-- Reverse `xs` twice. -/
@[lgtm] private def reverseTwice as"reverse-twice"(xs : list int) : list int :=
  List.reverse(List.reverse(xs))

/-- Reversing twice is the identity, for every input. Inversion reduces it to
`List.reverse_reverse`. -/
private theorem reverseTwice.eq_self {vs : List Value} {res : Value}
    (h : FuncDecl.Apply reverseTwice {} [] [.list vs] res) : res = .list vs := by
  obtain ⟨-, -, hbody⟩ := h
  obtain ⟨vs₁, h₁, rfl⟩ := Eval.listReverse_inv hbody
  obtain ⟨vs₂, h₂, hv⟩ := Eval.listReverse_inv h₁
  cases h₂ with
  | EVarRef _
    hlx =>
    simp [reverseTwice, FuncDecl.callEnv, Env.extend, Globals.env, Env.lookup] at hlx
    grind

/-- The length of `xs` with `x` on the front. -/
@[lgtm] private def lengthCons as"length-cons"(x : int)(xs : list int) : int := List.length(x :: xs)

example : FuncDecl.Apply lengthCons {} [] [.int 1, .list [.int 2, .int 3]] (.int 3) :=
  .EApply _ (.cons "x" (.int 1) (.cons "xs" (hasType_intList (is := [2, 3])) .nil))
    (Eval.listLength_intro (vs := [.int 1, .int 2, .int 3])
      (.ECons _ _ (.EVarRef "x" rfl) (.EVarRef "xs" rfl)))

/-! ## `List.map`

[tag:eval_tests_call_per_element] Higher-order builtins make one call per element: `ArgsHaveType`
checks the element against the closure's parameter and the body runs in the closure's captured
environment. They get stuck when the function operand is not a closure or the element does not fit
its parameter. On an empty list the per-element premises are vacuous. -/

example : Eval {} ∅ [lgtm| List.map([1 : int], fun (x : int) => x + 1)] (.list [.int 2]) :=
  Eval.listMap_intro (vs' := [.int 2]) (.ECons _ _ (.EIntLit 1) (.ENil _)) (.ELam _ _) rfl
    (by rintro p hp
        simp at hp
        obtain ⟨rfl, rfl⟩ := hp
        exact .cons "x" (.int 1) .nil)
    (by rintro p hp
        simp at hp
        obtain ⟨rfl, rfl⟩ := hp
        exact .EPlus (n₁ := 1) (n₂ := 1) _ _ (.EVarRef "x" rfl) (.EIntLit 1))

-- Stuck: the function operand is not a closure.
example (v : Value) : ¬Eval {} ∅ [lgtm| List.map([ : int], 1)] v := by
  intro h
  obtain ⟨_, _, _, _, _, _, _, hf, _⟩ := Eval.listMap_inv h
  cases hf

/-- Every element of `xs` plus one. -/
@[lgtm] private def bumpAll as "bump-all" (xs : list int) : list int :=
  List.map(xs, fun (x : int) => x + 1)

#guard (bumpAll.check {} []).isOk

-- Stuck: the element does not fit the parameter.
example (v : Value) :
    ¬ Eval {} ⟨[("xs", .list [.int 1])], []⟩ [lgtm| List.map(xs, fun (x : string) => x)] v := by
  intro h
  obtain ⟨_, vs', _, _, _, _, hl, hf, hlen, hat⟩ := Eval.listMap_inv_args h
  · cases hl with
      | EVarRef _ hlx =>
          cases hf with
          | ELam _ _ =>
              simp [Env.lookup, List.lookup] at hlx
              subst hlx
              -- The result has one element, passed as an `int` to a `string` parameter.
              obtain ⟨w, rfl⟩ : ∃ w, vs' = [w] := by
                cases vs' with
                | nil => simp at hlen
                | cons w rest =>
                    cases rest with
                    | nil => exact ⟨w, rfl⟩
                    | cons _ _ => simp at hlen
              cases hat (.int 1, w) (by simp) with
              | cons _ hv _ => cases hv

/-- Mapping preserves length, for every list. The list counterpart of `bump.keys_of_eval`. -/
private theorem bumpAll.length_of_eval {vs vs' : List Value}
    (h : Eval {} ⟨[("xs", .list vs)], []⟩
      [lgtm| List.map(xs, fun (x : int) => x + 1)] (.list vs')) :
    vs.length = vs'.length := by
  obtain ⟨_, _, _, _, _, _, hl, _, hlen, _, hv⟩ := Eval.listMap_inv h
  cases hl with
  | EVarRef _ hlx =>
      simp [Env.lookup, List.lookup] at hlx
      subst hlx
      rw [Value.list.inj hv]
      exact hlen

/-! ## `List.flatMap`

Like `List.map` [ref:eval_tests_call_per_element], but each call yields a list and the results are
flattened, so the result length is not fixed by the operand's. -/

-- The result can be longer than the operand.
example :
    Eval {} ∅ [lgtm| List.flatMap([1 : int], fun (x : int) => [x, x : int])]
      (.list [.int 1, .int 1]) :=
  Eval.listFlatMap_intro (vss := [[.int 1, .int 1]]) (.ECons _ _ (.EIntLit 1) (.ENil _)) (.ELam _ _) rfl
    (by rintro p hp
        simp at hp
        obtain ⟨rfl, rfl⟩ := hp
        exact .cons "x" (.int 1) .nil)
    (by rintro p hp
        simp at hp
        obtain ⟨rfl, rfl⟩ := hp
        exact .ECons _ _ (.EVarRef "x" rfl) (.ECons _ _ (.EVarRef "x" rfl) (.ENil _)))

/-- Every element of `xs` twice. -/
@[lgtm] private def dupAll as "dup-all" (xs : list int) : list int :=
  List.flatMap(xs, fun (x : int) => [x, x : int])

#guard (dupAll.check {} []).isOk

/-- `dupAll` doubles the length. Unlike `bumpAll.length_of_eval`, this depends on the function, so
the proof inverts each call's body. -/
private theorem dupAll.length_of_eval {vs vs' : List Value}
    (h : Eval {} ⟨[("xs", .list vs)], []⟩
      [lgtm| List.flatMap(xs, fun (x : int) => [x, x : int])] (.list vs')) :
    vs'.length = 2 * vs.length := by
  obtain ⟨_, vss, _, _, _, _, hl, hf, hlen, hev, hv⟩ := Eval.listFlatMap_inv h
  obtain rfl := Value.list.inj hv
  cases hl with
  | EVarRef _ hlx =>
      cases hf with
      | ELam _ _ =>
          simp [Env.lookup, List.lookup] at hlx
          subst hlx
          -- Each call yields a two-element list.
          have hws : ∀ p ∈ vs.zip vss, p.2.length = 2 := by
            rintro ⟨w, ws⟩ hp
            cases hev (w, ws) hp with
            | ECons _ _ _ htl =>
                cases htl with
                | ECons _ _ _ htl' =>
                    cases htl' with
                    | ENil _ => rfl
          rw [List.length_flatten, ← List.map_snd_zip (Nat.le_of_eq hlen.symm), List.map_map]
          simp only [Function.comp_def]
          rw [List.map_congr_left hws]
          simp [List.map_const', List.sum_replicate_nat, List.length_zip, hlen, Nat.mul_comm]

/-! ## `List.sortOn`

One call per element [ref:eval_tests_call_per_element], yielding a key; the elements are returned
ordered by key. The result is `Value.sortByKey` of the pairs (a function, not a sortedness premise,
so equal keys still give one result); the examples below finish with `simp`. Also stuck on a key
`Value.cmp?` cannot order. -/

-- The keys decide the order but are not returned.
example :
    Eval {} ∅ [lgtm| List.sortOn([1, 2 : int], fun (x : int) => 0 - x)]
      (.list [.int 2, .int 1]) := by
  have h : Eval {} ∅ [lgtm| List.sortOn([1, 2 : int], fun (x : int) => 0 - x)]
      (.list
        ((Value.sortByKey ([Value.int 1, .int 2].zip [Value.int (0 - 1), .int (0 - 2)])).map
          Prod.fst)) := by
    refine Eval.listSortOn_intro (ks := [.int (0 - 1), .int (0 - 2)])
      (.ECons _ _ (.EIntLit 1) (.ECons _ _ (.EIntLit 2) (.ENil _))) (.ELam _ _) rfl ?_ ?_ ?_
    · rintro p hp
      simp at hp
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact .cons "x" (by constructor) .nil
    · rintro p hp
      simp at hp
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .EMinus (n₁ := 0) (n₂ := 1) _ _ (.EIntLit 0) (.EVarRef "x" rfl)
      · exact .EMinus (n₁ := 0) (n₂ := 2) _ _ (.EIntLit 0) (.EVarRef "x" rfl)
    · rintro k hk k' hk'
      simp at hk hk'
      rcases hk with rfl | rfl <;> rcases hk' with rfl | rfl <;> simp [Value.cmp?]
  simpa [Value.sortByKey] using h

-- Stable: equal keys keep their original order.
example :
    Eval {} ∅ [lgtm| List.sortOn([2, 1 : int], fun (x : int) => 0)] (.list [.int 2, .int 1]) := by
  have h : Eval {} ∅ [lgtm| List.sortOn([2, 1 : int], fun (x : int) => 0)]
      (.list ((Value.sortByKey ([Value.int 2, .int 1].zip [Value.int 0, .int 0])).map Prod.fst)) := by
    refine Eval.listSortOn_intro (ks := [.int 0, .int 0])
      (.ECons _ _ (.EIntLit 2) (.ECons _ _ (.EIntLit 1) (.ENil _))) (.ELam _ _) rfl ?_ ?_ ?_
    · rintro p hp
      simp at hp
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact .cons "x" (by constructor) .nil
    · rintro p hp
      simp at hp
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact .EIntLit 0
    · rintro k hk k' hk'
      simp at hk hk'
      subst hk
      subst hk'
      simp [Value.cmp?]
  simpa [Value.sortByKey] using h

-- Stuck: `Value.cmp?` cannot order `bool` keys (`Ty.orderable` rules this out).
example (v : Value) : ¬Eval {} ∅ [lgtm| List.sortOn([1 : int], fun (x : int) => true)] v := by
  intro h
  obtain ⟨_, ks, _, _, _, _, hl, hf, hlen, hev, hcmp, -⟩ := Eval.listSortOn_inv_cmp h
  cases hl with
  | ECons _ _ h₁ h₂ =>
      cases h₁ with
      | EIntLit _ =>
      cases h₂ with
      | ENil _ =>
          cases hf with
          | ELam _ _ =>
              obtain ⟨k, rfl⟩ : ∃ k, ks = [k] := by
                cases ks with
                | nil => simp at hlen
                | cons k rest =>
                    cases rest with
                    | nil => exact ⟨k, rfl⟩
                    | cons _ _ => simp at hlen
              cases hev (.int 1, k) (by simp) with
              | EBoolLit _ =>
                simpa [Value.cmp?] using
                  hcmp (.bool true) (by simp) (.bool true) (by simp)

/-- `xs` largest first. -/
@[lgtm] private def sortDesc as "sort-desc" (xs : list int) : list int :=
  List.sortOn(xs, fun (x : int) => 0 - x)

#guard (sortDesc.check {} []).isOk

/-- Sorting preserves length, via `Value.length_sortByKey`. -/
private theorem sortDesc.length_of_eval {vs vs' : List Value}
    (h : Eval {} ⟨[("xs", .list vs)], []⟩ [lgtm| List.sortOn(xs, fun (x : int) => 0 - x)]
      (.list vs')) :
    vs.length = vs'.length := by
  obtain ⟨_, ks, _, _, _, _, hl, _, hlen, _, hv⟩ := Eval.listSortOn_inv h
  obtain rfl := Value.list.inj hv
  cases hl with
  | EVarRef _ hlx =>
      simp [Env.lookup, List.lookup] at hlx
      subst hlx
      simp [hlen]

/-! ## `List.sortBy`

One call per *pair* of elements [ref:eval_tests_call_per_element]. `Value.sortWith` takes a Lean
`Value → Value → Bool`, so the rule takes such a `cmp` and requires it to agree with the DSL
function on every pair. Also stuck when the comparison does not return a `bool`, since then no
`cmp` agrees. -/

/-- The DSL's `a <= b` as a `cmp` for `Value.sortWith`. -/
private def leValues (x y : Value) : Bool :=
  Value.le? x y == some true

example : Eval {} ∅ [lgtm| List.sortBy([2, 1 : int], fun (a : int) (b : int) => a <= b)]
    (.list [.int 1, .int 2]) := by
  have h : Eval {} ∅ [lgtm| List.sortBy([2, 1 : int], fun (a : int) (b : int) => a <= b)]
      (.list (Value.sortWith leValues [.int 2, .int 1])) := by
    refine Eval.listSortBy_intro (cmp := leValues)
      (.ECons _ _ (.EIntLit 2) (.ECons _ _ (.EIntLit 1) (.ENil _))) (.ELam _ _) ?_ ?_
    · rintro a ha b hb
      simp at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        exact .cons "a" (by constructor) (.cons "b" (by constructor) .nil)
    · rintro a ha b hb
      simp at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        exact .ELe _ _ (.EVarRef "a" rfl) (.EVarRef "b" rfl) (by simp [leValues])
  simpa [Value.sortWith, leValues] using h

-- Stable: a constant comparison keeps the original order.
example : Eval {} ∅ [lgtm| List.sortBy([2, 1 : int], fun (a : int) (b : int) => true)]
    (.list [.int 2, .int 1]) := by
  have h : Eval {} ∅ [lgtm| List.sortBy([2, 1 : int], fun (a : int) (b : int) => true)]
      (.list (Value.sortWith (fun _ _ => true) [.int 2, .int 1])) := by
    refine Eval.listSortBy_intro (cmp := fun _ _ => true)
      (.ECons _ _ (.EIntLit 2) (.ECons _ _ (.EIntLit 1) (.ENil _))) (.ELam _ _) ?_ ?_
    · rintro a ha b hb
      simp at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        exact .cons "a" (by constructor) (.cons "b" (by constructor) .nil)
    · rintro a ha b hb
      simp at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> exact .EBoolLit true
  simpa [Value.sortWith] using h

-- Stuck: the comparison returns an `int`.
example (v : Value) : ¬Eval {} ∅ [lgtm| List.sortBy([1 : int], fun (a : int) (b : int) => 0)] v := by
  intro h
  obtain ⟨_, _, _, _, _, _, hl, hf, hcall, _⟩ := Eval.listSortBy_inv_calls h
  cases hl with
  | ECons _ _ h₁ h₂ =>
      cases h₁ with
      | EIntLit _ =>
      cases h₂ with
      | ENil _ =>
          cases hf with
          | ELam _ _ => cases (hcall (.int 1) (by simp) (.int 1) (by simp)).2

/-- `sortDesc` by a comparison instead of a key. -/
@[lgtm] private def sortDescBy as "sort-desc-by" (xs : list int) : list int :=
  List.sortBy(xs, fun (a : int) (b : int) => b <= a)

#guard (sortDescBy.check {} []).isOk

/-- Sorting preserves length, via `Value.length_sortWith`. -/
private theorem sortDescBy.length_of_eval {vs vs' : List Value}
    (h : Eval {} ⟨[("xs", .list vs)], []⟩
      [lgtm| List.sortBy(xs, fun (a : int) (b : int) => b <= a)] (.list vs')) :
    vs.length = vs'.length := by
  obtain ⟨_, _, hl, hv⟩ := Eval.listSortBy_inv h
  cases hl with
  | EVarRef _ hlx =>
      simp [Env.lookup, List.lookup] at hlx
      subst hlx
      simp [Value.list.inj hv]

/-! ## `List.findIndex`

One `bool` call per element [ref:eval_tests_call_per_element], returning `some(i)` for the first
match or `none`. Two rules: the `some` rule splits the list as `pre ++ w :: post` and says nothing
about `post`, so the search short-circuits. Also stuck when the predicate does not return a
`bool`. -/

example :
    Eval {} ∅ [lgtm| List.findIndex([1, 2 : int], fun (x : int) => x == 2)]
      (.option (some (.int 1))) :=
  Eval.listFindIndex_some_intro (pre := [.int 1]) (w := .int 2) (post := [])
    (.ECons _ _ (.EIntLit 1) (.ECons _ _ (.EIntLit 2) (.ENil _))) (.ELam _ _)
    (by rintro u hu
        simp at hu
        subst hu
        exact .cons "x" (.int 1) .nil)
    (by rintro u hu
        simp at hu
        subst hu
        exact .EEquals _ _ (.EVarRef "x" rfl) (.EIntLit 2) (by simp [Value.beq?]))
    (.cons "x" (.int 2) .nil)
    (.EEquals _ _ (.EVarRef "x" rfl) (.EIntLit 2) (by simp [Value.beq?]))

example : Eval {} ∅ [lgtm| List.findIndex([1 : int], fun (x : int) => x == 2)] (.option none) :=
  Eval.listFindIndex_none_intro (vs := [.int 1]) (.ECons _ _ (.EIntLit 1) (.ENil _)) (.ELam _ _)
    (by rintro u hu
        simp at hu
        subst hu
        exact .cons "x" (.int 1) .nil)
    (by rintro u hu
        simp at hu
        subst hu
        exact .EEquals _ _ (.EVarRef "x" rfl) (.EIntLit 2) (by simp [Value.beq?]))

-- Short circuit: the predicate would hit `unreachable` on the second element, which is never tested.
example :
    Eval {} ∅
      [lgtm| List.findIndex([1, 2 : int],
        fun (x : int) => if x == 1 then ( true ) else ( unreachable "never reached" : bool ))]
      (.option (some (.int 0))) :=
  Eval.listFindIndex_some_intro (pre := []) (w := .int 1) (post := [.int 2])
    (.ECons _ _ (.EIntLit 1) (.ECons _ _ (.EIntLit 2) (.ENil _))) (.ELam _ _) (by simp) (by simp)
    (.cons "x" (.int 1) .nil)
    (.EIteTrue _ _ _ (.EEquals _ _ (.EVarRef "x" rfl) (.EIntLit 1) (by simp [Value.beq?]))
      (.EBoolLit true))

-- Stuck: the predicate returns an `int`, so neither rule applies.
example (v : Value) : ¬Eval {} ∅ [lgtm| List.findIndex([1 : int], fun (x : int) => 0)] v := by
  intro h
  obtain ⟨vs, cb, cg, ps, body, hl, hf, hcase⟩ := h.listFindIndex_inv
  obtain rfl : vs = [.int 1] := by
    cases hl with
    | ECons _ _ h₁ h₂ =>
      cases h₁ with
      | EIntLit _ =>
        cases h₂ with
        | ENil _ => rfl
  cases hf with
  | ELam _ _ =>
    rcases hcase with ⟨pre, w, post, heq, -, hw, -⟩ | ⟨hall, -⟩
    · -- The only element must be the match, but its call answered `0`, not `true`.
      obtain ⟨rfl, rfl⟩ : pre = [] ∧ w = .int 1 := by
        rcases pre with _ | ⟨u, pre'⟩ <;> simp_all
      cases hw
    · -- The `none` rule needs it to answer `false`.
      cases hall (.int 1) (by simp)

/-- Where `xs` first holds a zero, or nothing if it holds none. -/
@[lgtm] private def indexOfZero as "index-of-zero" (xs : list int) : option int :=
  List.findIndex(xs, fun (x : int) => x == 0)

#guard (indexOfZero.check {} []).isOk

/-- A found index is in bounds: it is `pre.length` in `pre ++ w :: post`. -/
private theorem indexOfZero.lt_length {vs : List Value} {i : Int}
    (h : Eval {} ⟨[("xs", .list vs)], []⟩
      [lgtm| List.findIndex(xs, fun (x : int) => x == 0)] (.option (some (.int i)))) :
    i < vs.length := by
  obtain ⟨vs', _cb, _cg, _ps, _body, hl, -, hcase⟩ := h.listFindIndex_inv
  obtain rfl : vs' = vs := by
    cases hl with
    | EVarRef _ hlx =>
      simp [Env.lookup, List.lookup] at hlx
      exact hlx.symm
  rcases hcase with ⟨pre, w, post, rfl, -, -, heq⟩ | ⟨-, heq⟩
  · simp only [Value.option.injEq, Option.some.injEq, Value.int.injEq] at heq
    simp [← heq]
    omega
  · simp at heq

/-! ## `List.filter`

One `bool` call per element [ref:eval_tests_call_per_element], with no short circuit. As with
`List.sortBy`'s `cmp`, the rule takes a Lean predicate `p` that must agree with every call. Also
stuck when the predicate does not return a `bool`. -/

/-- The Lean `p` for the DSL predicate `x == 0`. -/
private def isZero : Value → Bool
  | .int 0 => true
  | _ => false

example : Eval {} ∅ [lgtm| List.filter([0, 1 : int], fun (x : int) => x == 0)] (.list [.int 0]) :=
  Eval.listFilter_intro (vs := [.int 0, .int 1]) (p := isZero)
    (.ECons _ _ (.EIntLit 0) (.ECons _ _ (.EIntLit 1) (.ENil _))) (.ELam _ _)
    (by rintro u hu
        simp at hu
        rcases hu with rfl | rfl <;> exact .cons "x" (by constructor) .nil)
    (by rintro u hu
        simp at hu
        rcases hu with rfl | rfl <;>
          exact .EEquals _ _ (.EVarRef "x" rfl) (.EIntLit 0) (by simp [Value.beq?, isZero]))

-- Stuck: the predicate returns an `int`, so no `p` agrees.
example (v : Value) : ¬Eval {} ∅ [lgtm| List.filter([1 : int], fun (x : int) => 0)] v := by
  intro h
  obtain ⟨vs, p, cb, cg, ps, body, hl, hf, hev, -⟩ := h.listFilter_inv
  obtain rfl : vs = [.int 1] := by
    cases hl with
    | ECons _ _ h₁ h₂ =>
      cases h₁ with
      | EIntLit _ =>
        cases h₂ with
        | ENil _ => rfl
  cases hf with
  | ELam _ _ => cases hev (.int 1) (by simp)

/-- The zeros in `xs`. -/
@[lgtm] private def onlyZeros as "only-zeros" (xs : list int) : list int :=
  List.filter(xs, fun (x : int) => x == 0)

#guard (onlyZeros.check {} []).isOk

/-- Every element of a filter's result is in its input, via `List.mem_filter`. -/
private theorem onlyZeros.mem_of_eval {vs vs' : List Value} {w : Value}
    (h : Eval {} ⟨[("xs", .list vs)], []⟩
      [lgtm| List.filter(xs, fun (x : int) => x == 0)] (.list vs')) (hw : w ∈ vs') : w ∈ vs := by
  obtain ⟨vs'', p, -, -, -, -, hl, -, -, heq⟩ := h.listFilter_inv
  obtain rfl : vs'' = vs := by
    cases hl with
    | EVarRef _ hlx =>
      simp [Env.lookup, List.lookup] at hlx
      exact hlx.symm
  rw [Value.list.inj heq] at hw
  exact (List.mem_filter.mp hw).1

/-! ## List and array indexing

One rule, returning `Value.index?`: `none` out of bounds (including negative positions). Stuck only
on a non-list or a non-`int` position. -/

example : Eval {} ∅ [lgtm| [1, 2 : int][0]] (.option (some (.int 1))) :=
  Eval.listIndex_intro (.ECons _ _ (.EIntLit 1) (.ECons _ _ (.EIntLit 2) (.ENil _))) (.EIntLit 0)

example : Eval {} ∅ [lgtm| [1, 2 : int][2]] (.option none) :=
  Eval.listIndex_intro (.ECons _ _ (.EIntLit 1) (.ECons _ _ (.EIntLit 2) (.ENil _))) (.EIntLit 2)

-- A negative position is `none`, not clamped to `0` by `toNat`.
example : Eval {} ∅ [lgtm| [1, 2 : int][0 - 1]] (.option none) :=
  Eval.listIndex_intro (.ECons _ _ (.EIntLit 1) (.ECons _ _ (.EIntLit 2) (.ENil _)))
    (.EMinus _ _ (.EIntLit 0) (.EIntLit 1))

-- Stuck: indexing a non-list. Written as an `Expression` since surface brackets on a non-list
-- elaborate to a hashmap lookup.
example (v : Value) : ¬Eval {} ∅ (Expression.prim (.builtin .listIndex) []
    [.intLit 1, .intLit 0]) v := by
  intro h
  obtain ⟨_, _, hl, _⟩ := Eval.listIndex_inv h
  cases hl

-- Stuck: a non-`int` position.
example (v : Value) : ¬Eval {} ∅ [lgtm| [1 : int]["a"]] v := by
  intro h
  obtain ⟨_, _, _, hi, _⟩ := Eval.listIndex_inv h
  cases hi

-- Arrays: built from a list, indexed like one, and read back into one.
example : Eval {} ∅ [lgtm| Array.fromList([1, 2 : int])[1]] (.option (some (.int 2))) :=
  Eval.arrayIndex_intro (Eval.arrayFromList_intro (.ECons _ _ (.EIntLit 1) (.ECons _ _ (.EIntLit 2) (.ENil _))))
    (.EIntLit 1)

example :
    Eval {} ∅ [lgtm| Array.toList(Array.fromList([1, 2 : int]))] (.list [.int 1, .int 2]) :=
  Eval.arrayToList_intro (Eval.arrayFromList_intro (.ECons _ _ (.EIntLit 1) (.ECons _ _ (.EIntLit 2) (.ENil _))))

-- Stuck: a list is not an array.
example (v : Value) : ¬Eval {} ∅ [lgtm| Array.toList([1 : int])] v := by
  intro h
  obtain ⟨_, ha, _⟩ := Eval.arrayToList_inv h
  cases ha

/-- The element of `xs` at `i`, or zero. Same brackets as the hashmap `getOr` below. -/
@[lgtm] private def elemOr as "elem-or" (xs : list int) (i : int) : int :=
  match xs[i] with | none => 0 | some(x) => x

#guard (elemOr.check {} []).isOk

-- Brackets on a `list int` elaborate to `listIndex`, not a hashmap lookup.
example : elemOr.body =
    Expression.optionMatch (.prim (.builtin .listIndex) []
        [.varRef "xs", .varRef "i"]) (.intLit 0) "x"
      (.varRef "x") :=
  rfl

/-- An indexed element is in the list, via `Value.mem_of_index?`. -/
private theorem elemOr.mem_of_eval {vs : List Value} {i : Int} {w : Value}
    (h : Eval {} ⟨[("xs", .list vs), ("i", .int i)], []⟩
      (Expression.prim (.builtin .listIndex) [] [.varRef "xs", .varRef "i"]) (.option (some w))) :
    w ∈ vs := by
  obtain ⟨vs', n, hl, hi, heq⟩ := h.listIndex_inv
  cases hl with
  | EVarRef _ hlx =>
    cases hi with
    | EVarRef _ hli =>
      simp only [Env.lookup, List.lookup] at hlx hli
      simp_all
      exact Value.mem_of_index? heq.symm

/-! ## Closures -/

/-- The inner lambda body of `adderExpr`; `n` is free. -/
private def adderInner : Expression :=
  [lgtm| x + n]

/-- A curried adder. Splices `adderInner` so the closures below can name the inner body. -/
private def adderExpr : Expression :=
  [lgtm| fun(n : int) => fun(x : int) => ~(adderInner)]

/-- The empty environment has the empty context. -/
private theorem hasType_nil : Env.HasType {} ∅ [] :=
  ⟨by simpa using Globals.wellTyped_nil, by simp, by simp⟩

/-- Applying the outer lambda yields a closure capturing `n`. -/
private theorem eval_adder10 :
    Eval {} ∅ [lgtm| ~(adderExpr)(10)] (.closure [("n", .int 10)] [] [("x", .int)] adderInner) :=
  .EApp (vs := [.int 10]) _ _ (.ELam _ _) rfl
    (by
      rintro ⟨e, v⟩ hp; simp at hp; obtain ⟨rfl, rfl⟩ := hp; exact .EIntLit 10)
    (.cons "n" (.int 10) .nil) (.ELam _ _)

-- The body runs in the captured environment: `n` is in scope though the caller's is empty.
example : Eval {} ∅ [lgtm| ~(adderExpr)(10)(1)] (.int 11) :=
  .EApp (vs := [.int 1]) _ _ eval_adder10 rfl
    (by
      rintro ⟨e, v⟩ hp; simp at hp; obtain ⟨rfl, rfl⟩ := hp; exact .EIntLit 1)
    (.cons "x" (.int 1) .nil)
    (.EPlus (n₁ := 1) (n₂ := 10) _ _ (.EVarRef "x" rfl) (.EVarRef "n" rfl))

example (v : Value) (h : Eval {} ∅ [lgtm| ~(adderExpr)(10)] v) : v.HasType {} (.fn [.int] .int) :=
  h.hasType hasType_nil (by simp [adderExpr, adderInner, List.lookup])

-- Stuck: wrong arity.
example (v : Value) : ¬Eval {} ∅ [lgtm| ~(adderExpr)(1, 2)] v := by
  intro h
  cases h with
  | EApp f args hf hlen hargs hat hbody =>
    simp only [adderExpr] at hf
    cases hf
    cases hat with
    | cons _ _ hrest =>
      cases hrest; simp at hlen

-- Stuck: ill-typed argument.
example (v : Value) : ¬Eval {} ∅ [lgtm| ~(adderExpr)("a")] v := by
  intro h
  cases h with
  | EApp f args hf hlen hargs hat hbody =>
    simp only [adderExpr] at hf
    cases hf
    cases hat with
    | cons _ hv hrest =>
      cases hrest
      cases hargs _ (List.mem_cons_self ..)
      cases hv

/-! ## Let bindings

A binding is in scope in the body but not in its own right-hand side. -/

example : Eval {} ∅ [lgtm| let x := 1 + 2; x + x] (.int 6) :=
  .ELet _ _ _ (.EPlus (n₁ := 1) (n₂ := 2) _ _ (.EIntLit 1) (.EIntLit 2))
    (.EPlus (n₁ := 3) (n₂ := 3) _ _ (.EVarRef "x" rfl) (.EVarRef "x" rfl))

-- A closure can capture a `let` binding: the same closure as `~(adderExpr)(10)`.
example :
    Eval {} ∅ [lgtm| let n := 10; fun(x : int) => ~(adderInner)]
      (.closure [("n", .int 10)] [] [("x", .int)] adderInner) :=
  .ELet _ _ _ (.EIntLit 10) (.ELam _ _)

-- `let` is not recursive: `x` on the right of `:=` is the outer `x`, and stuck without one.
example : Eval {} ∅ [lgtm| let x := 1; let x := x + 1; x] (.int 2) :=
  .ELet _ _ _ (.EIntLit 1)
    (.ELet _ _ _ (.EPlus (n₁ := 1) (n₂ := 1) _ _ (.EVarRef "x" rfl) (.EIntLit 1))
      (.EVarRef "x" rfl))

example (v : Value) : ¬Eval {} ∅ [lgtm| let x := x + 1; x] v := by
  intro h
  cases h with
  | ELet _ _ _ hx _ =>
    cases hx with
    | EPlus _ _ h₁ _ =>
      cases h₁ with
      | EVarRef _ hlx => simp [Env.lookup] at hlx

/-! ## Booleans and conditionals

The branch not taken is never evaluated and may have no value [ref:eval_one_rule_per_branch]. -/

/-- `x` when `b`, and `y` otherwise. -/
@[lgtm] private def pick(b : bool)(x : int)(y : int) : int := if b then (x) else (y)

#guard (pick.check {} []).isOk

example : FuncDecl.Apply pick {} [] [.bool true, .int 1, .int 2] (.int 1) :=
  .EApply _ (.cons "b" (.bool true) (.cons "x" (.int 1) (.cons "y" (.int 2) .nil)))
    (.EIteTrue _ _ _ (.EVarRef "b" rfl) (.EVarRef "x" rfl))

example : FuncDecl.Apply pick {} [] [.bool false, .int 1, .int 2] (.int 2) :=
  .EApply _ (.cons "b" (.bool false) (.cons "x" (.int 1) (.cons "y" (.int 2) .nil)))
    (.EIteFalse _ _ _ (.EVarRef "b" rfl) (.EVarRef "y" rfl))

/-- `pick` is Lean's `if`, for every `b`. -/
private theorem pick.eq_ite {b : Bool} {x y : Int} {res : Value}
    (h : FuncDecl.Apply pick {} [] [.bool b, .int x, .int y] res) :
    res = .int (if b then x else y) := by
  obtain ⟨-, -, hbody⟩ := h
  cases hbody with
  | EIteTrue _ _ _ hc hthn =>
    cases hc with
    | EVarRef _ hlb =>
      cases hthn with
      | EVarRef _
        hlx =>
        simp [pick, FuncDecl.callEnv, Env.extend, Globals.env, Env.lookup, List.lookup] at hlb hlx
        grind
  | EIteFalse _ _ _ hc hels =>
    cases hc with
    | EVarRef _ hlb =>
      cases hels with
      | EVarRef _
        hly =>
        simp [pick, FuncDecl.callEnv, Env.extend, Globals.env, Env.lookup, List.lookup] at hlb hly
        grind

-- The untaken `else` has no value, yet the call has one [ref:eval_one_rule_per_branch].
#guard !(({ pick with body := [lgtm| if b then (x) else (missing())] } : FuncDecl).check {} []).isOk

example :
    FuncDecl.Apply { pick with body := [lgtm| if b then (x) else (missing())] } {} []
      [.bool true, .int 1, .int 2] (.int 1) :=
  .EApply _ (.cons "b" (.bool true) (.cons "x" (.int 1) (.cons "y" (.int 2) .nil)))
    (.EIteTrue _ _ _ (.EVarRef "b" rfl) (.EVarRef "x" rfl))

/-! `&&` and `||` short-circuit: `EBoolAndFalse` and `EBoolOrTrue` do not mention the second
operand [ref:eval_one_rule_per_branch]. Stuck on a non-`bool` operand. -/

example : Eval {} ∅ [lgtm| false && true] (.bool false) :=
  .EBoolAndFalse _ _ (.EBoolLit false)

example : Eval {} ∅ [lgtm| true && false] (.bool false) :=
  .EBoolAndTrue _ _ (.EBoolLit true) (.EBoolLit false)

example : Eval {} ∅ [lgtm| true || false] (.bool true) :=
  .EBoolOrTrue _ _ (.EBoolLit true)

example : Eval {} ∅ [lgtm| false || true] (.bool true) :=
  .EBoolOrFalse _ _ (.EBoolLit false) (.EBoolLit true)

example (v : Value) : ¬Eval {} ∅ [lgtm| 1 && true] v := by
  intro h
  cases h with
  | EBoolAndFalse _ _ hl => cases hl
  | EBoolAndTrue _ _ hl _ => cases hl

example (v : Value) : ¬Eval {} ∅ [lgtm| true && 1] v := by
  intro h
  cases h with
  | EBoolAndFalse _ _ hl => cases hl
  | EBoolAndTrue _ _ _ hr => cases hr

/-- `b && c`. -/
@[lgtm] private def both(b : bool)(c : bool) : bool := b && c

#guard (both.check {} []).isOk

/-- `both` is Lean's `&&`: short-circuiting agrees with it. -/
private theorem both.eq_and {b c : Bool} {res : Value}
    (h : FuncDecl.Apply both {} [] [.bool b, .bool c] res) : res = .bool (b && c) := by
  obtain ⟨-, -, hbody⟩ := h
  cases hbody with
  | EBoolAndFalse _ _ hl =>
    cases hl with
    | EVarRef _
      hlb =>
      simp [both, FuncDecl.callEnv, Env.extend, Globals.env, Env.lookup] at hlb
      grind
  | EBoolAndTrue _ _ hl hr =>
    cases hl with
    | EVarRef _ hlb =>
      cases hr with
      | EVarRef _
        hlc =>
        simp [both, FuncDecl.callEnv, Env.extend, Globals.env, Env.lookup, List.lookup] at hlb hlc
        grind

/-- `b || c`. -/
@[lgtm] private def either(b : bool)(c : bool) : bool := b || c

#guard (either.check {} []).isOk

-- The unneeded operand `missing()` has no value, yet the call has one
-- [ref:eval_one_rule_per_branch].
#guard !(({ both with body := [lgtm| b && missing()] } : FuncDecl).check {} []).isOk

example :
    FuncDecl.Apply { both with body := [lgtm| b && missing()] } {} [] [.bool false, .bool true]
      (.bool false) :=
  .EApply _ (.cons "b" (.bool false) (.cons "c" (.bool true) .nil))
    (.EBoolAndFalse _ _ (.EVarRef "b" rfl))

example :
    FuncDecl.Apply { either with body := [lgtm| b || missing()] } {} [] [.bool true, .bool false]
      (.bool true) :=
  .EApply _ (.cons "b" (.bool true) (.cons "c" (.bool false) .nil))
    (.EBoolOrTrue _ _ (.EVarRef "b" rfl))

-- The first operand is always evaluated, so `missing()` there is stuck.
example (v : Value) : ¬Eval {} ∅ [lgtm| missing() && true] v := by
  intro h
  cases h with
  | EBoolAndFalse _ _ hl =>
    cases hl with
    | EApp _ _ hf _ _ _ _ =>
      cases hf with
      | EVarRef _ hlf => simp [Env.lookup] at hlf
  | EBoolAndTrue _ _ hl _ =>
    cases hl with
    | EApp _ _ hf _ _ _ _ =>
      cases hf with
      | EVarRef _ hlf => simp [Env.lookup] at hlf

/-! `not`: one rule, stuck on a non-`bool` operand. -/

example : Eval {} ∅ [lgtm| not true] (.bool false) :=
  .EBoolNot _ (.EBoolLit true)

example (v : Value) : ¬Eval {} ∅ [lgtm| not 1] v := by
  intro h
  cases h with
  | EBoolNot _ he => cases he

/-! ## Globals

Calls across a table of declarations. -/

/-- Twice `n`. -/
@[lgtm] private def double(n : int) : int := n + n

/-- Four times `n`. -/
@[lgtm] private def quad(n : int) : int := double(double(n))

/-- One more than twice `n`. -/
@[lgtm] private def doublePlus as"double-plus"(n : int) : int := double(n) + 1

/-- A global constant: its name has type `() -> int`, so it is read as `answer()`. -/
@[lgtm] private def answer : int := 42

/-- One more than `answer()`. -/
@[lgtm] private def answerPlus as"answer-plus" : int := answer() + 1

private def arith : Globals :=
  Globals.ofDecls [double, quad, doublePlus, answer, answerPlus]

#guard (Globals.check {} arith).isOk

-- Without the table, `double` is free.
#guard !(quad.check {} []).isOk

-- Arity is checked, and a nullary global must be called, not just named.
#guard !(({ quad with body := [lgtm| double(1, 2)] } : FuncDecl).check {} arith).isOk

#guard !(({ answerPlus with body := [lgtm| answer + 1] } : FuncDecl).check {} arith).isOk

-- A parameter shadows a global of the same name, in the checker and in `Env.lookup` alike.
#guard
  (({ quad with
            parameters := [("double", .int)], body := [lgtm| double] } :
          FuncDecl).check
      {} arith).isOk

#guard
  !(({ quad with
              parameters := [("double", .int)], body := [lgtm| double(1)] } :
            FuncDecl).check
        {} arith).isOk

-- So does a `let`.
example :
    FuncDecl.Apply { quad with body := [lgtm| let double := n; double] } {} arith [.int 3]
      (.int 3) :=
  .EApply _ (.cons "n" (.int 3) .nil) (.ELet _ _ _ (.EVarRef "n" rfl) (.EVarRef "double" rfl))

/-- Every declaration in `arith` checks. -/
private theorem arith.wellTyped : Globals.WellTyped {} arith := by
  refine Globals.wellTyped_of_forall fun p hp => ?_
  simp only [arith, Globals.ofDecls, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;>
    simp [double, quad, doublePlus, answer, answerPlus, arith, Globals.ofDecls, FuncDecl.ty,
      List.lookup]

/-- `Env.lookup` resolves `double` through the globals; its body runs in its own closure's
environment. -/
private theorem eval_doublePlus : FuncDecl.Apply doublePlus {} arith [.int 3] (.int 7) :=
  .EApply _ (.cons "n" (.int 3) .nil)
    (.EPlus (n₁ := 6) (n₂ := 1) _ _
      (.EApp (vs := [.int 3]) _ _ (.EVarRef "double" rfl) rfl
        (by
          rintro ⟨e, v⟩ hp; simp at hp; obtain ⟨rfl, rfl⟩ := hp; exact .EVarRef "n" rfl)
        (.cons "n" (.int 3) .nil)
        (.EPlus (n₁ := 3) (n₂ := 3) _ _ (.EVarRef "n" rfl) (.EVarRef "n" rfl)))
      (.EIntLit 1))

example (v : Value) (h : FuncDecl.Apply doublePlus {} arith [.int 3] v) : v.HasType {} .int :=
  h.hasType arith.wellTyped (arith.wellTyped "double-plus" doublePlus rfl)

-- `Globals.apply_hasType` needs no separate `FuncDecl.WellTyped`.
example (v : Value) (h : FuncDecl.Apply answerPlus {} arith [] v) : v.HasType {} .int :=
  Globals.apply_hasType (x := "answer-plus") arith.wellTyped rfl h

/-- Recursion: `countdown` is checked in a context containing itself. -/
@[lgtm] private def countdown(n : int) : int := countdown(n - 1)

#guard (Globals.check {} (Globals.ofDecls [countdown])).isOk

#guard !(countdown.check {} []).isOk

/-- Mutual recursion. `@[lgtm, forward]` lets `ping` mention `pong` before it is defined. -/
@[lgtm, forward] def pong(n : int) : int

@[lgtm] private def ping(n : int) : int := pong(n - 1)

@[lgtm] private def pong(n : int) : int := ping(n - 1)

#guard (Globals.check {} (Globals.ofDecls [ping, pong])).isOk

-- Neither checks without the other in scope.
#guard !(Globals.check {} (Globals.ofDecls [ping])).isOk

/-! ## Programs

The same declarations as a `Program`, whose `globals` is `arith`. -/

private def arithProgram : Program :=
  { funcDecls := [double, quad, doublePlus, answer, answerPlus] }

example : arithProgram.globals = arith :=
  rfl

#guard (arithProgram.check).isOk

-- Lookup uses the `as` name, not the Lean name.
example : arithProgram.lookup "double-plus" = some doublePlus :=
  rfl

example : arithProgram.lookup "doublePlus" = none :=
  rfl

example : arithProgram.NamesUnique := by decide

example : arithProgram.lookup quad.name = some quad :=
  arithProgram.lookup_self (by decide) (by simp [arithProgram])

-- A duplicate name is checked but unreachable; lookup finds the first.
#guard (({ funcDecls := [double, { double with resultType := .int }] } : Program).check).isOk

example :
    ({ funcDecls := [answer, { answer with resultType := .string }] } : Program).lookup "answer" =
      some answer :=
  rfl

/-- `arithProgram` checks. -/
private theorem arithProgram.wellTyped : arithProgram.WellTyped :=
  arith.wellTyped

example : arithProgram.Apply "double-plus" [.int 3] (.int 7) :=
  .call _ rfl eval_doublePlus

-- Program-level soundness: one `WellTyped` covers every call.
example (v : Value) (h : arithProgram.Apply "double-plus" [.int 3] v) : v.HasType {} .int :=
  h.hasType arithProgram.wellTyped rfl

example (v : Value) : ¬arithProgram.Apply "missing" [.int 3] v := by
  rintro ⟨d, hd, -⟩
  rw [show arithProgram.lookup "missing" = none from rfl] at hd
  simp at hd

/-! ## Structs

The struct rules never consult the type table; it is used only by `check`, `Value.HasType` and
`ArgsHaveType`. -/

/-- A point in the plane. -/
@[lgtm] private structure Point where
  x : int
  y : int

private def points : TypeDecls :=
  { ss := Structs.ofDecls [Point] }

/-- A `Point` with `int` coordinates has type `Point`. -/
private theorem hasType_point {a b : Int} :
    Value.HasType points (.struct "Point" [("x", .int a), ("y", .int b)]) (.struct "Point") :=
  Value.hasType_struct_of_fields rfl rfl
    (by
      rintro p hp
      simp [Point] at hp
      rcases hp with rfl | rfl <;> exact .int _)

/-- Swap `p`'s coordinates. -/
@[lgtm] private def swap(p : struct Point) : struct Point := new Point{x = p.y, y = p.x}

#guard (swap.check points []).isOk

/-- Holds for any globals, since the body reads none. -/
private theorem eval_swap {gs : Globals} :
    FuncDecl.Apply swap points gs [.struct "Point" [("x", .int 1), ("y", .int 2)]]
      (.struct "Point" [("x", .int 2), ("y", .int 1)]) :=
  .EApply _ (.cons "p" hasType_point .nil)
    (.EStructNew _ _ rfl
      (by
        rintro p hp
        simp at hp
        rcases hp with rfl | rfl <;> exact .EStructGet _ _ (.EVarRef "p" rfl) rfl))

/-- One more than `p.x`. -/
@[lgtm] private def getX as"get-x"(p : struct Point) : int := p.x + 1

#guard (getX.check points []).isOk

/-- Move `p` along the x axis. -/
@[lgtm] private def shiftX as"shift-x"(p : struct Point)(d : int) : struct Point :=
  {p with x := p.x + d}

#guard (shiftX.check points []).isOk

-- An update rebinds named fields in place, keeping declaration order.
example :
    FuncDecl.Apply shiftX points [] [.struct "Point" [("x", .int 1), ("y", .int 2)], .int 10]
      (.struct "Point" [("x", .int 11), ("y", .int 2)]) := by
  refine .EApply _ (.cons "p" hasType_point (.cons "d" (.int 10) .nil)) ?_
  -- Unification cannot infer `fvs` and `us` from `FieldValues.update fvs us`.
  refine
    .EStructUpdate (fvs := [("x", .int 1), ("y", .int 2)]) (us := [("x", .int 11)]) (.varRef "p")
      [("x", .plus (.structGet (.varRef "p") "x") (.varRef "d"))] ?_ rfl ?_
  · exact .EVarRef "p" rfl
  · rintro p hp
    simp at hp
    subst hp
    exact
      .EPlus (n₁ := 1) (n₂ := 10) _ _ (.EStructGet _ _ (.EVarRef "p" rfl) rfl) (.EVarRef "d" rfl)

/-! ### A program with structs

`Program.typeDecls` bundles the program's struct declarations. -/

private def pointProgram : Program where
  funcDecls := [swap, getX, shiftX]
  structDecls := [Point]

example : pointProgram.typeDecls = points :=
  rfl

#guard (pointProgram.check).isOk

example : pointProgram.lookupStruct "Point" = some Point :=
  rfl

example : pointProgram.StructNamesUnique := by decide

example : pointProgram.lookupStruct Point.name = some Point :=
  pointProgram.lookupStruct_self (by decide) (by simp [pointProgram])

-- `check` rejects a repeated field even in a struct no body mentions.
example : pointProgram.FieldNamesUnique := by decide

#guard
  !(({ pointProgram with
            structDecls := [Point, { name := "Dup", fields := [("x", .int), ("x", .string)] }] } :
          Program).check).isOk

/-- `pointProgram` checks. -/
private theorem pointProgram.wellTyped : pointProgram.WellTyped := by
  refine Globals.wellTyped_of_forall fun p hp => ?_
  simp only [Program.globals, pointProgram, Globals.ofDecls, List.map_cons, List.map_nil,
    List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;>
    simp [swap, getX, shiftX, Point, Program.globals, Program.typeDecls, Program.structs,
      pointProgram, Globals.ofDecls, Structs.ofDecls, FuncDecl.ty, List.lookup,
      Expression.fieldsComplete_eq_true] <;>
    grind

example :
    pointProgram.Apply "swap" [.struct "Point" [("x", .int 1), ("y", .int 2)]]
      (.struct "Point" [("x", .int 2), ("y", .int 1)]) :=
  .call _ rfl eval_swap

example (v : Value)
    (h : pointProgram.Apply "swap" [.struct "Point" [("x", .int 1), ("y", .int 2)]] v) :
    v.HasType pointProgram.typeDecls (.struct "Point") :=
  h.hasType pointProgram.wellTyped rfl

/-! ## Inductive types

As with structs, evaluation never consults the type table: `EIndMatch` selects the alternative by
the value's constructor name. -/

/-- An enumeration. -/
@[lgtm] private inductive Color where
  | Red
  | Green
  | Blue

/-- A shape with dimensions. -/
@[lgtm] private inductive Shape where
  | Circle(int)
  | Rect(int, int)

private def shapes : TypeDecls :=
  { is := Inductives.ofDecls [Color, Shape] }

/-- A `Rect` with `int` sides has type `Shape`. -/
private theorem hasType_rect {w h : Int} :
    Value.HasType shapes (.ind "Shape" "Rect" [.int w, .int h]) (.ind "Shape") :=
  .ind rfl rfl rfl
    (by
      rintro p hp; simp at hp; rcases hp with rfl | rfl <;> exact .int _)

/-- A rough size of `s`. -/
@[lgtm] private def area(s : inductive Shape) : int :=
  match s with | Circle(r) => r + r | Rect(w, h) => w + h

#guard (area.check shapes []).isOk

/-- `area` with its alternatives reordered; alternatives are matched by constructor name. -/
@[lgtm] private def areaSwapped as"area-swapped"(s : inductive Shape) : int :=
  match s with | Rect(w, h) => w + h | Circle(r) => r + r

#guard (areaSwapped.check shapes []).isOk

example : FuncDecl.Apply areaSwapped shapes [] [.ind "Shape" "Rect" [.int 3, .int 4]] (.int 7) :=
  .EApply _ (.cons "s" hasType_rect .nil)
    (.EIndMatch _ _ (.EVarRef "s" rfl) rfl
      (.EPlus (n₁ := 3) (n₂ := 4) _ _ (.EVarRef "w" rfl) (.EVarRef "h" rfl)))

/-- Only the `Rect` alternative is evaluated. -/
private theorem eval_area {gs : Globals} :
    FuncDecl.Apply area shapes gs [.ind "Shape" "Rect" [.int 3, .int 4]] (.int 7) :=
  .EApply _ (.cons "s" hasType_rect .nil)
    (.EIndMatch _ _ (.EVarRef "s" rfl) rfl
      (.EPlus (n₁ := 3) (n₂ := 4) _ _ (.EVarRef "w" rfl) (.EVarRef "h" rfl)))

example : FuncDecl.Apply area shapes [] [.ind "Shape" "Circle" [.int 5]] (.int 10) :=
  .EApply _
    (.cons "s"
      (.ind rfl rfl rfl
        (by
          rintro p hp; simp at hp; subst hp; exact .int _))
      .nil)
    (.EIndMatch _ _ (.EVarRef "s" rfl) rfl
      (.EPlus (n₁ := 5) (n₂ := 5) _ _ (.EVarRef "r" rfl) (.EVarRef "r" rfl)))

/-- A square of side `n`. -/
@[lgtm] private def square(n : int) : inductive Shape := new Shape.Rect(n, n)

#guard (square.check shapes []).isOk

example : FuncDecl.Apply square shapes [] [.int 2] (.ind "Shape" "Rect" [.int 2, .int 2]) :=
  .EApply _ (.cons "n" (.int 2) .nil)
    (.EIndNew (vs := [.int 2, .int 2]) _ _ _ rfl
      (by
        rintro p hp
        simp at hp
        rcases hp with rfl | rfl <;> exact .EVarRef "n" rfl))

/-! ### Recursion

A recursive function over a recursive type. -/

/-- A binary tree with an `int` at each branch. -/
@[lgtm] private inductive Tree where
  | Leaf
  | Node(inductive Tree, int, inductive Tree)

private def trees : TypeDecls :=
  { is := Inductives.ofDecls [Tree] }

/-- The sum of `t`'s labels. -/
@[lgtm] private def total(t : inductive Tree) : int :=
  match t with | Leaf => 0 | Node(l, n, r) => total(l) + n + total(r)

private def forest : Globals :=
  Globals.ofDecls [total]

-- As with `countdown`, the recursive call needs the globals table.
#guard (Globals.check trees forest).isOk

#guard !(total.check trees []).isOk

/-- `Leaf` has type `Tree`. -/
private theorem hasType_leaf : Value.HasType trees (.ind "Tree" "Leaf" []) (.ind "Tree") :=
  .ind rfl rfl rfl (by simp)

example : FuncDecl.Apply total trees forest [.ind "Tree" "Leaf" []] (.int 0) :=
  .EApply _ (.cons "t" hasType_leaf .nil) (.EIndMatch _ _ (.EVarRef "t" rfl) rfl (.EIntLit 0))

/-- A `Node` of two `Tree`s and an `int` has type `Tree`. -/
private theorem hasType_node {l r : Value} {n : Int} (hl : Value.HasType trees l (.ind "Tree"))
    (hr : Value.HasType trees r (.ind "Tree")) :
    Value.HasType trees (.ind "Tree" "Node" [l, .int n, r]) (.ind "Tree") :=
  .ind rfl rfl rfl
    (by
      rintro p hp
      simp at hp
      rcases hp with rfl | rfl | rfl
      · exact hl
      · exact .int _
      · exact hr)

/-! ### A program with inductive types

`Program.typeDecls` bundles the program's inductive declarations. -/

private def shapeProgram : Program where
  funcDecls := [area, square]
  inductiveDecls := [Color, Shape]

example : shapeProgram.typeDecls = shapes :=
  rfl

#guard (shapeProgram.check).isOk

example : shapeProgram.lookupInductive "Shape" = some Shape :=
  rfl

example : shapeProgram.InductiveNamesUnique := by decide

example : shapeProgram.lookupInductive Shape.name = some Shape :=
  shapeProgram.lookupInductive_self (by decide) (by simp [shapeProgram])

-- [ref:inductive_constructor_names_unique]
example : shapeProgram.CtorNamesUnique := by decide

-- `check` rejects a repeated constructor even in a type no body mentions.
#guard
  !(({ shapeProgram with
            inductiveDecls :=
              [Color, Shape, { name := "Dup", constructors := [("Red", []), ("Red", [.int])] }] } :
          Program).check).isOk

/-- `shapeProgram` checks. -/
private theorem shapeProgram.wellTyped : shapeProgram.WellTyped := by
  refine Globals.wellTyped_of_forall fun p hp => ?_
  simp only [Program.globals, shapeProgram, Globals.ofDecls, List.map_cons, List.map_nil,
    List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;>
    simp [area, square, Color, Shape, Program.globals, Program.typeDecls, Program.structs,
      Program.inductives, shapeProgram, Globals.ofDecls, Structs.ofDecls, Inductives.ofDecls,
      FuncDecl.ty, List.lookup, Expression.altsExhaustive, List.isPerm]

example : shapeProgram.Apply "area" [.ind "Shape" "Rect" [.int 3, .int 4]] (.int 7) :=
  .call _ rfl eval_area

example (v : Value) (args : List Value) (h : shapeProgram.Apply "square" args v) :
    v.HasType shapeProgram.typeDecls (.ind "Shape") :=
  h.hasType shapeProgram.wellTyped rfl

/-! ## Equality

`EEquals` returns `Value.beq?` of the two values. `Value.equiv_of_beq?` and `Value.ne_of_beq?` give
the meaning of a `true` or `false` result. -/

example : Eval {} ∅ [lgtm| 1 == 1] (.bool true) :=
  .EEquals _ _ (.EIntLit 1) (.EIntLit 1) rfl

example : Eval {} ∅ [lgtm| 1 == 2] (.bool false) :=
  .EEquals _ _ (.EIntLit 1) (.EIntLit 2) rfl

example : Eval {} ∅ [lgtm| [1, 2 : int] == [1, 2 : int]] (.bool true) :=
  .EEquals _ _ (.ECons _ _ (.EIntLit 1) (.ECons _ _ (.EIntLit 2) (.ENil .int)))
    (.ECons _ _ (.EIntLit 1) (.ECons _ _ (.EIntLit 2) (.ENil .int))) rfl

/-! ### What a comparison means

A `true` comparison means the values are equal, a `false` one that they differ, at every type. -/

/-- Whether two trees are equal. A recursive type is comparable. -/
@[lgtm] private def sameTree as"same-tree"(a : inductive Tree)(b : inductive Tree) : bool := a == b

#guard (sameTree.check trees []).isOk

example :
    FuncDecl.Apply sameTree trees []
      [.ind "Tree" "Node" [.ind "Tree" "Leaf" [], .int 1, .ind "Tree" "Leaf" []],
        .ind "Tree" "Leaf" []]
      (.bool false) :=
  .EApply _ (.cons "a" (hasType_node hasType_leaf hasType_leaf) (.cons "b" hasType_leaf .nil))
    (.EEquals _ _ (.EVarRef "a" rfl) (.EVarRef "b" rfl) rfl)

/-- A `true` comparison gives `Value.Equiv`, via `Value.equiv_of_beq?`. -/
private theorem sameTree.equiv_of_true {a b : Value}
    (h : FuncDecl.Apply sameTree trees [] [a, b] (.bool true)) : Value.Equiv a b := by
  obtain ⟨-, -, hbody⟩ := h
  cases hbody with
  | EEquals _ _ h₁ h₂ hb =>
    cases h₁ with
    | EVarRef _ hla =>
      cases h₂ with
      | EVarRef _
        hlb =>
        simp [sameTree, FuncDecl.callEnv, Env.extend, Globals.env, Env.lookup,
          List.lookup] at hla hlb
        subst hla
        subst hlb
        exact Value.equiv_of_beq? hb

/-- A `false` comparison gives `≠`, via `Value.ne_of_beq?`. -/
private theorem sameTree.ne_of_false {a b : Value}
    (h : FuncDecl.Apply sameTree trees [] [a, b] (.bool false)) : a ≠ b := by
  obtain ⟨-, -, hbody⟩ := h
  cases hbody with
  | EEquals _ _ h₁ h₂ hb =>
    cases h₁ with
    | EVarRef _ hla =>
      cases h₂ with
      | EVarRef _
        hlb =>
        simp [sameTree, FuncDecl.callEnv, Env.extend, Globals.env, Env.lookup,
          List.lookup] at hla hlb
        subst hla
        subst hlb
        exact Value.ne_of_beq? hb

/-! ### Structs

A struct value keeps its fields in written order, so `Value.beq?` matches fields by name. -/

/-- Whether two points are the same point. -/
@[lgtm] private def samePoint as"same-point"(p : struct Point)(q : struct Point) : bool := p == q

#guard (samePoint.check points []).isOk

example :
    FuncDecl.Apply samePoint points []
      [.struct "Point" [("x", .int 1), ("y", .int 2)],
        .struct "Point" [("x", .int 1), ("y", .int 3)]]
      (.bool false) :=
  .EApply _ (.cons "p" hasType_point (.cons "q" hasType_point .nil))
    (.EEquals _ _ (.EVarRef "p" rfl) (.EVarRef "q" rfl) rfl)

-- Field order does not matter. Compared positionally this well-typed pair would be stuck, which is
-- why `Value.beqFields?` matches by name.
example :
    Eval points ∅
      (Expression.equals (.structNew "Point" [("x", .intLit 1), ("y", .intLit 2)])
        (.structNew "Point" [("y", .intLit 2), ("x", .intLit 1)]))
      (.bool true) :=
  .EEquals (v₁ := .struct "Point" [("x", .int 1), ("y", .int 2)])
    (v₂ := .struct "Point" [("y", .int 2), ("x", .int 1)]) _ _
    (.EStructNew _ _ rfl
      (by
        rintro p hp
        simp at hp
        rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact .EIntLit _))
    (.EStructNew _ _ rfl
      (by
        rintro p hp
        simp at hp
        rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact .EIntLit _))
    rfl

-- `false` for a differing value, and for (ill-typed) differing field names.
example :
    Value.beq? (.struct "Point" [("x", .int 1), ("y", .int 2)])
        (.struct "Point" [("y", .int 3), ("x", .int 1)]) = some false :=
  rfl

example :
    Value.beq? (.struct "Point" [("x", .int 1)]) (.struct "Point" [("z", .int 1)]) = some false :=
  rfl

/-! ### What cannot be compared

`Value.beq?` has no answer for closures, so comparing them is stuck. `Ty.comparable` rules this out
statically. -/

-- Stuck even for syntactically identical lambdas.
example (v : Value) : ¬Eval {} ∅ [lgtm| (fun(x : int) => x) == (fun(x : int) => x)] v := by
  intro h
  cases h with
  | EEquals _ _ h₁ h₂ hb =>
    cases h₁
    cases h₂
    simp [Env.closure, Value.beq?] at hb

/-! ## Ordering

`ELt` and `ELe` return `Value.lt?` and `Value.le?` of the two values. -/

example : Eval {} ∅ [lgtm| 1 < 2] (.bool true) :=
  .ELt _ _ (.EIntLit 1) (.EIntLit 2) rfl

-- `<` and `<=` differ only on equal values.
example : Eval {} ∅ [lgtm| 1 < 1] (.bool false) :=
  .ELt _ _ (.EIntLit 1) (.EIntLit 1) rfl

example : Eval {} ∅ [lgtm| 1 <= 1] (.bool true) :=
  .ELe _ _ (.EIntLit 1) (.EIntLit 1) rfl

-- Lists are ordered lexicographically; a proper prefix comes first.
example : Eval {} ∅ [lgtm| [1, 2 : int] < [1, 3 : int]] (.bool true) :=
  .ELt _ _ (.ECons _ _ (.EIntLit 1) (.ECons _ _ (.EIntLit 2) (.ENil .int)))
    (.ECons _ _ (.EIntLit 1) (.ECons _ _ (.EIntLit 3) (.ENil .int))) rfl

example : Eval {} ∅ [lgtm| [1 : int] < [1, 0 : int]] (.bool true) :=
  .ELt _ _ (.ECons _ _ (.EIntLit 1) (.ENil .int))
    (.ECons _ _ (.EIntLit 1) (.ECons _ _ (.EIntLit 0) (.ENil .int))) rfl

-- `none` is below every `some`.
example : Eval {} ∅ (Expression.lt (.optionNone .int) (.optionSome (.intLit 0))) (.bool true) :=
  .ELt _ _ (.ENone .int) (.ESome _ (.EIntLit 0)) rfl

-- Tuples are ordered lexicographically.
example : Eval {} ∅ [lgtm| tuple("a", 1) < tuple("a", 2)] (.bool true) :=
  .ELt _ _
    (.ETupleNew (vs := [.string "a", .int 1]) _ rfl
      (by
        rintro p hp
        simp at hp
        rcases hp with rfl | rfl
        · exact .EStringLit "a"
        · exact .EIntLit 1))
    (.ETupleNew (vs := [.string "a", .int 2]) _ rfl
      (by
        rintro p hp
        simp at hp
        rcases hp with rfl | rfl
        · exact .EStringLit "a"
        · exact .EIntLit 2))
    rfl

/-! ### What cannot be ordered

`bool`s, hashmaps, structs and inductive values are comparable but not ordered, so `<` on them is
stuck. `Ty.orderable` rules this out statically. -/

example (v : Value) : ¬Eval {} ∅ [lgtm| true < false] v := by
  intro h
  cases h with
  | ELt _ _ h₁ h₂ hb =>
    cases h₁
    cases h₂
    simp [Value.lt?, Value.cmp?] at hb

-- Struct fields are unordered, so structs have no ordering.
example (v : Value) :
    ¬Eval {} ⟨[("p", .struct "Point" [("x", .int 1), ("y", .int 2)])], []⟩ [lgtm| p < p] v := by
  intro h
  cases h with
  | ELt _ _ h₁ h₂ hb =>
    cases h₁ with
    | EVarRef _ hlp =>
      cases h₂ with
      | EVarRef _ hlp' =>
        simp [Env.lookup, List.lookup] at hlp hlp'
        subst hlp
        subst hlp'
        simp [Value.lt?, Value.cmp?] at hb

/-! ### The ordering read as a value

`Comparable.min` and `Comparable.max` take `int`s only and compute `Int`'s `min` and `max`. -/

example : Eval {} ∅ [lgtm| Comparable.min(1, 2)] (.int 1) :=
  Eval.min_intro (.EIntLit 1) (.EIntLit 2)

example : Eval {} ∅ [lgtm| Comparable.max(1, 2)] (.int 2) :=
  Eval.max_intro (.EIntLit 1) (.EIntLit 2)

-- Strings can be ordered with `<`, but `min`/`max` on them is stuck.
example : Eval {} ∅ [lgtm| "a" < "b"] (.bool true) :=
  .ELt _ _ (.EStringLit "a") (.EStringLit "b") rfl

example (v : Value) : ¬Eval {} ∅ [lgtm| Comparable.min("a", "b")] v := by
  intro h
  obtain ⟨_, _, h₁, _⟩ := Eval.min_inv h
  cases h₁

/-! ## Options

Expressions are spliced in with `~(...)`. -/

-- Type annotations do not affect the result [ref:eval_drops_annotations].
example : Eval {} ∅ (Expression.optionNone .int) (.option none) :=
  .ENone .int

example : Eval {} ∅ (Expression.optionSome (.intLit 1)) (.option (some (.int 1))) :=
  .ESome _ (.EIntLit 1)

/-- `some (int a)` has type `option int`. -/
private theorem hasType_someInt {a : Int} :
    Value.HasType td (.option (some (.int a))) (.option .int) :=
  .optionSome (.int a)

/-- `none` has every option type. -/
private theorem hasType_noneInt : Value.HasType td (.option none) (.option .int) :=
  .optionNone

/-- One more than what `o` holds, and `0` when it holds nothing. -/
@[lgtm] private def succOr as"succ-or"(o : ~(Ty.option .int)) : int :=
  ~(Expression.optionMatch (.varRef "o") (.intLit 0) "x" [lgtm| x + 1])

#guard (succOr.check {} []).isOk

example : FuncDecl.Apply succOr {} [] [.option (some (.int 4))] (.int 5) :=
  .EApply _ (.cons "o" hasType_someInt .nil)
    (.EOptionMatchSome _ _ _ _ (.EVarRef "o" rfl)
      (.EPlus (n₁ := 4) (n₂ := 1) _ _ (.EVarRef "x" rfl) (.EIntLit 1)))

example : FuncDecl.Apply succOr {} [] [.option none] (.int 0) :=
  .EApply _ (.cons "o" hasType_noneInt .nil)
    (.EOptionMatchNone _ _ _ _ (.EVarRef "o" rfl) (.EIntLit 0))

-- The untaken `none` case has no value [ref:eval_one_rule_per_branch].
example :
    Eval {} ∅
      (Expression.optionMatch (.optionSome (.intLit 1)) (.app (.varRef "missing") []) "x"
        (.varRef "x"))
      (.int 1) :=
  .EOptionMatchSome _ _ _ _ (.ESome _ (.EIntLit 1)) (.EVarRef "x" rfl)

-- The bound name shadows only inside its own case.
example :
    Eval {} ⟨[("x", .int 9)], []⟩
      (Expression.optionMatch (.optionSome (.intLit 1)) (.varRef "x") "x" (.varRef "x")) (.int 1) :=
  .EOptionMatchSome _ _ _ _ (.ESome _ (.EIntLit 1)) (.EVarRef "x" rfl)

example :
    Eval {} ⟨[("x", .int 9)], []⟩
      (Expression.optionMatch (.optionNone .int) (.varRef "x") "x" (.varRef "x")) (.int 9) :=
  .EOptionMatchNone _ _ _ _ (.ENone .int) (.EVarRef "x" rfl)

-- Stuck: the scrutinee is not an option.
example (v : Value) :
    ¬Eval {} ∅ (Expression.optionMatch (.intLit 1) (.intLit 0) "x" (.varRef "x")) v := by
  intro h
  cases h with
  | EOptionMatchNone _ _ _ _ hsc _ => cases hsc
  | EOptionMatchSome _ _ _ _ hsc _ => cases hsc

/-! ### Comparing options

Options are compared structurally by `Value.beq?`. -/

example :
    Eval {} ∅ (Expression.equals (.optionSome (.intLit 1)) (.optionSome (.intLit 1)))
      (.bool true) :=
  .EEquals _ _ (.ESome _ (.EIntLit 1)) (.ESome _ (.EIntLit 1)) rfl

example :
    Eval {} ∅ (Expression.equals (.optionSome (.intLit 1)) (.optionNone .int)) (.bool false) :=
  .EEquals _ _ (.ESome _ (.EIntLit 1)) (.ENone .int) rfl

/-! ## Excepts

Written in surface syntax: `ok(e) : E`, `error(e) : A` and `match`. -/

-- [ref:eval_drops_annotations]
example : Eval {} ∅ [lgtm| ok(1) : string] (.except (.ok (.int 1))) :=
  .EOk _ _ (.EIntLit 1)

example : Eval {} ∅ [lgtm| error("no") : int] (.except (.error (.string "no"))) :=
  .EError _ _ (.EStringLit "no")

/-- `ok (int a)` has type `except E int` for any `E`; here `E = string`. -/
private theorem hasType_okInt {a : Int} :
    Value.HasType td (.except (.ok (.int a))) (.except .string .int) :=
  .exceptOk (.int a)

/-- `error (string s)` has type `except string int`. -/
private theorem hasType_errString {s : String} :
    Value.HasType td (.except (.error (.string s))) (.except .string .int) :=
  .exceptError (.string s)

/-- One more than what `r` holds, or `-1` on error. -/
@[lgtm] private def succOrLen as"succ-or-len"(r : except string int) : int :=
  match r with | error(e) => 0 - 1 | ok(x) => x + 1

#guard (succOrLen.check {} []).isOk

example : FuncDecl.Apply succOrLen {} [] [.except (.ok (.int 4))] (.int 5) :=
  .EApply _ (.cons "r" hasType_okInt .nil)
    (.EExceptMatchOk _ _ _ _ _ (.EVarRef "r" rfl)
      (.EPlus (n₁ := 4) (n₂ := 1) _ _ (.EVarRef "x" rfl) (.EIntLit 1)))

example : FuncDecl.Apply succOrLen {} [] [.except (.error (.string "no"))] (.int (-1)) :=
  .EApply _ (.cons "r" hasType_errString .nil)
    (.EExceptMatchError _ _ _ _ _ (.EVarRef "r" rfl)
      (.EMinus (n₁ := 0) (n₂ := 1) _ _ (.EIntLit 0) (.EIntLit 1)))

-- The untaken `error` case has no value [ref:eval_one_rule_per_branch].
example :
    Eval {} ∅ [lgtm| match ok(1) : string with | error(e) => missing() | ok(x) => x] (.int 1) :=
  .EExceptMatchOk _ _ _ _ _ (.EOk _ _ (.EIntLit 1)) (.EVarRef "x" rfl)

-- Stuck: the scrutinee is not an except.
example (v : Value) : ¬Eval {} ∅ [lgtm| match 1 with | error(e) => 0 | ok(x) => x] v := by
  intro h
  cases h with
  | EExceptMatchError _ _ _ _ _ hsc _ => cases hsc
  | EExceptMatchOk _ _ _ _ _ hsc _ => cases hsc

/-! ### Comparing excepts

Excepts are compared structurally by `Value.beq?`. Unlike options they have no ordering. -/

example : Eval {} ∅ [lgtm| (ok(1) : string) == (ok(1) : string)] (.bool true) :=
  .EEquals _ _ (.EOk _ _ (.EIntLit 1)) (.EOk _ _ (.EIntLit 1)) rfl

-- `false` without comparing payloads, even of different types.
example : Eval {} ∅ [lgtm| (ok(1) : string) == (error("a") : int)] (.bool false) :=
  .EEquals _ _ (.EOk _ _ (.EIntLit 1)) (.EError _ _ (.EStringLit "a")) rfl

-- Stuck: excepts have no ordering.
example (v : Value) : ¬Eval {} ∅ [lgtm| (ok(1) : string) <= (ok(1) : string)] v := by
  intro h
  cases h with
  | ELe _ _ h₁ h₂ hb =>
    cases h₁ with
    | EOk _ _ hl =>
      cases h₂ with
      | EOk _ _ hr =>
        cases hl
        cases hr
        simp [Value.le?, Value.cmp?] at hb

/-! ## Hashmaps

A hashmap value is an association list with one pair per key. Get and put compare keys with
`Value.beq?` (via `KeyValues.lookup?` and `KeyValues.erase?`), so they are stuck where it is; with
literal keys those premises are discharged by `rfl`. -/

-- [ref:eval_drops_annotations]
example : Eval {} ∅ [lgtm| hashmap(string, int)] (.hashmap []) :=
  Eval.hashmapEmpty_intro

-- A put prepends the new binding.
example :
    Eval {} ∅ [lgtm| Map.insert(hashmap(string, int), "a", 1)] (.hashmap [(.string "a", .int 1)]) :=
  Eval.hashmapPut_intro (Eval.hashmapEmpty_intro) (.EStringLit "a") (.EIntLit 1) rfl

example :
    Eval {} ∅ [lgtm| Map.insert(Map.insert(hashmap(string, int), "a", 1), "b", 2)]
      (.hashmap [(.string "b", .int 2), (.string "a", .int 1)]) :=
  Eval.hashmapPut_intro (Eval.hashmapPut_intro (Eval.hashmapEmpty_intro) (.EStringLit "a") (.EIntLit 1) rfl)
    (.EStringLit "b") (.EIntLit 2) rfl

-- Re-putting a key replaces its binding (via `KeyValues.erase?`) rather than shadowing it.
example :
    Eval {} ∅ [lgtm| Map.insert(Map.insert(hashmap(string, int), "a", 1), "a", 2)]
      (.hashmap [(.string "a", .int 2)]) :=
  Eval.hashmapPut_intro (Eval.hashmapPut_intro (Eval.hashmapEmpty_intro) (.EStringLit "a") (.EIntLit 1) rfl)
    (.EStringLit "a") (.EIntLit 2) rfl

example : Eval {} ∅ [lgtm| Map.insert(hashmap(string, int), "a", 1)["a"]] (.option (some (.int 1))) :=
  Eval.hashmapGet_intro (Eval.hashmapPut_intro (Eval.hashmapEmpty_intro) (.EStringLit "a") (.EIntLit 1) rfl)
    (.EStringLit "a") rfl

example : Eval {} ∅ [lgtm| Map.insert(hashmap(string, int), "a", 1)["b"]] (.option none) :=
  Eval.hashmapGet_intro (Eval.hashmapPut_intro (Eval.hashmapEmpty_intro) (.EStringLit "a") (.EIntLit 1) rfl)
    (.EStringLit "b") rfl

/-- What `k` is bound to in `m`, or zero. -/
@[lgtm] private def getOr as"get-or"(m : hashmap string int)(k : string) : int :=
  match m[k] with | none => 0 | some(x) => x

#guard (getOr.check {} []).isOk

/-- `m` with `k` bound to `v`. -/
@[lgtm] private def bind(m : hashmap string int)(k : string)(v : int) : hashmap string int :=
  Map.insert(m, k, v)

#guard (bind.check {} []).isOk

/-- A found value is bound in the map, via `KeyValues.mem_of_lookup?`. -/
private theorem getOr.mem_of_eval {kvs : KeyValues} {k w : Value}
    (h : Eval {} ⟨[("m", .hashmap kvs), ("k", k)], []⟩ [lgtm| m[k]] (.option (some w))) :
    ∃ k', (k', w) ∈ kvs := by
  obtain ⟨_, _, hm, hk, hlookup⟩ := Eval.hashmapGet_inv h
  cases hm with
  | EVarRef _ hlm =>
    cases hk with
    | EVarRef _ hlk =>
      simp only [Env.lookup, List.lookup] at hlm hlk
      simp_all
      exact KeyValues.mem_of_lookup? hlookup

-- Stuck: closure keys are not comparable (ruled out by `Ty.comparable` on the key type).
example (body : Expression) (w : Value) :
    ¬Eval {} ⟨[("m", .hashmap [(.closure [] [] [] body, .int 1)])], []⟩
        [lgtm| m[~(Expression.lam [] body)]] (.option w) := by
  intro h
  obtain ⟨_, _, hm, hk, hlookup⟩ := Eval.hashmapGet_inv h
  cases hm with
  | EVarRef _ hlm =>
    cases hk with
    | ELam _ _ =>
      simp [Env.lookup, List.lookup] at hlm
      subst hlm
      simp [KeyValues.lookup?, Value.beq?] at hlookup

/-! ### Converting a map to a list

`Map.toList` compares nothing and yields one `(key, value)` tuple per binding, in the map's
(non-canonical) order. -/

-- Most recent put first.
example :
    Eval {} ∅ [lgtm| Map.toList(Map.insert(Map.insert(hashmap(string, int), "a", 1), "b", 2))]
      (.list [.tuple [.string "b", .int 2], .tuple [.string "a", .int 1]]) :=
  Eval.hashmapToList_intro
    (Eval.hashmapPut_intro (Eval.hashmapPut_intro (Eval.hashmapEmpty_intro) (.EStringLit "a") (.EIntLit 1) rfl)
      (.EStringLit "b") (.EIntLit 2) rfl)

/-- Whether `m` is empty, by comparing `Map.toList(m)` with the empty list. -/
@[lgtm] private def isEmpty as"is-empty"(m : hashmap string int) : bool :=
  Map.toList(m) == [ : tuple(string, int)]

#guard (isEmpty.check {} []).isOk

/-- Every element of `Map.toList(m)` is a binding of `m` as a tuple. -/
private theorem isEmpty.mem_of_eval {kvs : KeyValues} {vs : List Value}
    (h : Eval {} ⟨[("m", .hashmap kvs)], []⟩ [lgtm| Map.toList(m)] (.list vs)) {v : Value}
    (hv : v ∈ vs) : ∃ p ∈ kvs, v = .tuple [p.1, p.2] := by
  obtain ⟨_, hm, rfl⟩ := Eval.hashmapToList_inv h
  cases hm with
  | EVarRef _ hlm =>
    simp only [Env.lookup, List.lookup] at hlm
    simp_all
    obtain ⟨a, b, hab, rfl⟩ := hv
    exact ⟨a, b, hab, rfl⟩

/-! ### Mapping over a map

One call per binding [ref:eval_tests_call_per_element], with the key and value as the two
arguments. Keys and their order are unchanged. -/

-- The function sees the key, and may change the value type.
example : Eval {} ∅
    [lgtm| Map.map(Map.insert(hashmap(string, int), "a", 1),
      fun (k : string) (v : int) => k)]
    (.hashmap [(.string "a", .string "a")]) :=
  Eval.hashmapMap_intro (kvs' := [(.string "a", .string "a")])
    (Eval.hashmapPut_intro (Eval.hashmapEmpty_intro) (.EStringLit "a") (.EIntLit 1) rfl)
    (.ELam _ _) rfl
    (by rintro p hp
        simp at hp
        obtain ⟨rfl, rfl⟩ := hp
        exact .cons "k" (.string "a") (.cons "v" (.int 1) .nil))
    (by rintro p hp
        simp at hp
        obtain ⟨rfl, rfl⟩ := hp
        exact .EVarRef "k" rfl)

/-- Every value of `m` plus one. -/
@[lgtm] private def bump (m : hashmap string int) : hashmap string int :=
  Map.map(m, fun (k : string) (v : int) => v + 1)

#guard (bump.check {} []).isOk

-- Stuck: the `string` key does not fit an `int` parameter.
example (v : Value) :
    ¬ Eval {} ⟨[("m", .hashmap [(.string "a", .int 1)])], []⟩
      (Expression.prim (.builtin .hashmapMap) []
          [.varRef "m", .lam [("k", .int), ("v", .int)] (.varRef "v")]) v := by
  intro h
  obtain ⟨_, kvs', _, _, _, _, hm, hf, hkeys, hat, _, -⟩ := Eval.hashmapMap_inv h
  cases hm with
  | EVarRef _ hlm =>
      cases hf with
      | ELam _ _ =>
          simp [Env.lookup, List.lookup] at hlm
          subst hlm
          -- Keys are preserved, so the result has one binding.
          obtain ⟨q', rfl⟩ : ∃ q', kvs' = [q'] := by
            cases kvs' with
            | nil => simp at hkeys
            | cons q' rest =>
                cases rest with
                | nil => exact ⟨q', rfl⟩
                | cons _ _ => simp at hkeys
          cases hat ((.string "a", .int 1), q') (by simp) with
          | cons _ hv _ => cases hv

/-- `Map.map` preserves keys. -/
private theorem bump.keys_of_eval {kvs kvs' : KeyValues}
    (h : Eval {} ⟨[("m", .hashmap kvs)], []⟩ bump.body (.hashmap kvs')) :
    kvs.map Prod.fst = kvs'.map Prod.fst := by
  obtain ⟨_, _, _, _, _, _, hm, _, hkeys, _, _, hv⟩ := Eval.hashmapMap_inv h
  obtain rfl := Value.hashmap.inj hv
  cases hm with
  | EVarRef _ hlm =>
      simp [Env.lookup, List.lookup] at hlm
      subst hlm
      exact hkeys

/-! ## Tuples

Reading a tuple is stuck on an out-of-range index or a non-tuple. -/

example : Eval {} ∅ [lgtm| tuple(1, "a")] (.tuple [.int 1, .string "a"]) :=
  .ETupleNew (vs := [.int 1, .string "a"]) _ rfl
    (by
      rintro p hp
      simp at hp
      rcases hp with rfl | rfl
      · exact .EIntLit 1
      · exact .EStringLit "a")

example : Eval {} ⟨[("t", .tuple [.string "a", .int 1])], []⟩ [lgtm| t.0] (.string "a") :=
  .ETupleGet _ _ (.EVarRef "t" rfl) rfl

-- Stuck: index out of range.
example (v : Value) : ¬Eval {} ⟨[("t", .tuple [.string "a", .int 1])], []⟩ [lgtm| t.2] v := by
  intro h
  cases h with
  | ETupleGet _ _ ht hget =>
    cases ht with
    | EVarRef _ hlt =>
      simp [Env.lookup, List.lookup] at hlt
      subst hlt
      simp at hget

-- Stuck: a list is not a tuple.
example (v : Value) : ¬Eval {} ⟨[("t", .list [.string "a"])], []⟩ [lgtm| t.0] v := by
  intro h
  cases h with
  | ETupleGet _ _ ht _ =>
    cases ht with
    | EVarRef _ hlt => simp [Env.lookup, List.lookup] at hlt

/-- The first component of `t`. -/
@[lgtm] private def fst(t : tuple(string, int)) : string := t.0

#guard (fst.check {} []).isOk

/-- `t.0` is `vs[0]?`. -/
private theorem fst.eq_of_eval {vs : List Value} {v : Value}
    (h : Eval {} ⟨[("t", .tuple vs)], []⟩ [lgtm| t.0] v) : vs[0]? = some v := by
  cases h with
  | ETupleGet _ _ ht hget =>
    cases ht with
    | EVarRef _ hlt =>
      simp [Env.lookup, List.lookup] at hlt
      subst hlt
      exact hget

/-! ## An unreachable branch

`Eval` has no rule for `unreachable`, so it is stuck even when well typed; a proof, not the type
checker, must show it is not reached. -/

/-- One less than a positive `n`. -/
@[lgtm] private def pred(n : int) : int :=
  if 0 < n then (n - 1) else (unreachable"n is positive" : int)

#guard (pred.check {} []).isOk

example (env : Env) (v : Value) : ¬Eval {} env [lgtm| unreachable"why" : int] v :=
  Eval.not_unreachable

example : FuncDecl.Apply pred {} [] [.int 3] (.int 2) :=
  .EApply _ (.cons "n" (.int 3) .nil)
    (.EIteTrue _ _ _ (.ELt _ _ (.EIntLit 0) (.EVarRef "n" rfl) rfl)
      (.EMinus (n₁ := 3) (n₂ := 1) _ _ (.EVarRef "n" rfl) (.EIntLit 1)))

-- A call reaching `unreachable` has no result, so any result implies the guard held.
example (n : Int) (v : Value) (h : FuncDecl.Apply pred {} [] [.int n] v) : 0 < n := by
  obtain ⟨-, -, hbody⟩ := h
  cases hbody with
  | EIteTrue _ _ _ hc _ =>
    cases hc with
    | ELt _ _ h₀ hn hlt =>
      cases h₀
      cases hn with
      | EVarRef _
        hlookup =>
        simp [pred, FuncDecl.callEnv, Env.extend, Globals.env, Env.lookup] at hlookup
        subst hlookup
        simpa using hlt
  | EIteFalse _ _ _ _ hels => exact absurd hels Eval.not_unreachable
