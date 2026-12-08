module

public import LgtmDeepLean.Lang.Value
public import LgtmDeepLean.Lang.Prim.Scheme

/-! # Primitives

What a primitive *does*.  Its implementation is an ordinary Lean function from the operands' values
to a `Prog`: a finite tree whose nodes are the calls it makes to function values it was handed, each
continued by what to do with the answer.  A primitive never evaluates an expression itself, so `Eval`
can stay one inductive: its rule for `Expression.prim` guesses a trace of calls, checks each one
against the body of the closure called, and asks the trace to replay the tree (`Prog.Replays`) — a
relation that mentions no `Eval` at all.

`PrimSpec.safe` is what makes a primitive's type honest: run on operands of the parameter types, the
tree never gets stuck, only calls functions at their own types, and what it returns is of the result
type.  A hashmap's key comparison is total by `Value.beq?_isSome_of_comparable` and `sortOn`'s key
comparison by `Value.cmp?_isSome_of_orderable`.  `Eval.hasType` spends it once for every
primitive. -/

/-- A primitive's computation: an answer, a dead end (an operand of the wrong shape), or a call of a
function value with arguments, continued by what is done with its answer. -/
public inductive Prog (α : Type) where
  | ret : α → Prog α
  | stuck : Prog α
  | call : Value → List Value → (Value → Prog α) → Prog α

namespace Prog

@[expose] public def bind {α β : Type} : Prog α → (α → Prog β) → Prog β
  | .ret a, f => f a
  | .stuck, _ => .stuck
  | .call g xs k, f => .call g xs fun w => (k w).bind f

public instance : Monad Prog where
  pure := .ret
  bind := Prog.bind

@[simp] public theorem pure_eq {α : Type} (a : α) : (pure a : Prog α) = .ret a := rfl

@[simp] public theorem bind_eq {α β : Type} (p : Prog α) (f : α → Prog β) :
    p >>= f = p.bind f := rfl

@[simp] public theorem ret_bind {α β : Type} (a : α) (f : α → Prog β) : (Prog.ret a).bind f = f a :=
  rfl

@[simp] public theorem stuck_bind {α β : Type} (f : α → Prog β) : (Prog.stuck).bind f = .stuck :=
  rfl

@[simp] public theorem call_bind {α β : Type} (g : Value) (xs : List Value) (k : Value → Prog α)
    (f : α → Prog β) : (Prog.call g xs k).bind f = .call g xs fun w => (k w).bind f :=
  rfl

public theorem bind_ret {α : Type} (p : Prog α) : p.bind .ret = p := by
  induction p with
  | ret a => rfl
  | stuck => rfl
  | call g xs k ih => simp [ih]

public theorem bind_assoc {α β γ : Type} (p : Prog α) (f : α → Prog β) (g : β → Prog γ) :
    (p.bind f).bind g = p.bind fun a => (f a).bind g := by
  induction p with
  | ret a => rfl
  | stuck => rfl
  | call h xs k ih => simp [ih]

public instance : LawfulMonad Prog :=
  LawfulMonad.mk' Prog
    (fun x => by
      show x.bind (fun a => .ret (id a)) = x
      exact bind_ret x)
    (fun _ _ => rfl)
    (fun x f g => bind_assoc x f g)

/-- Call `f` with `xs`, answering with what it returned. -/
@[expose] public def callFn (f : Value) (xs : List Value) : Prog Value := .call f xs .ret

/-- Call `f` with `xs`, which must answer with a `bool`. -/
@[expose] public def callBool (f : Value) (xs : List Value) : Prog Bool :=
  .call f xs fun
    | .bool b => .ret b
    | _ => .stuck

/-- Call `f` with `xs`, which must answer with a list. -/
@[expose] public def callList (f : Value) (xs : List Value) : Prog (List Value) :=
  .call f xs fun
    | .list ws => .ret ws
    | _ => .stuck

end Prog

/-- One call a primitive made: the closure called, taken apart, the arguments, and what it
answered. -/
public structure CallRec where
  cb : Bindings
  cg : Globals
  ps : Context
  body : Expression
  args : List Value
  res : Value

/-- The closure a call record called. -/
@[expose] public def CallRec.fn (c : CallRec) : Value := .closure c.cb c.cg c.ps c.body

/-- `Replays p tr a`: answering `p`'s calls with the records of `tr`, in order, ends at `ret a`.
Each call must be of a closure, the one the record took apart, with the record's arguments. -/
public inductive Prog.Replays {α : Type} : Prog α → List CallRec → α → Prop where
  | ret (a : α) : Replays (.ret a) [] a
  | call {k : Value → Prog α} {tr : List CallRec} {a : α} (cb : Bindings) (cg : Globals)
    (ps : Context) (body : Expression) (args : List Value) (res : Value) :
    Replays (k res) tr a →
      Replays (.call (.closure cb cg ps body) args k) (⟨cb, cg, ps, body, args, res⟩ :: tr) a

/-- `Reaches p tr q`: answering `p`'s calls with the records of `tr` gets to `q`, which is where a
primitive that goes wrong goes wrong. -/
public inductive Prog.Reaches {α : Type} : Prog α → List CallRec → Prog α → Prop where
  | refl (p : Prog α) : Reaches p [] p
  | call {k : Value → Prog α} {tr : List CallRec} {q : Prog α} (cb : Bindings) (cg : Globals)
    (ps : Context) (body : Expression) (args : List Value) (res : Value) :
    Reaches (k res) tr q →
      Reaches (.call (.closure cb cg ps body) args k) (⟨cb, cg, ps, body, args, res⟩ :: tr) q

/-- Values of the types `ts`, position by position. -/
@[expose] public def Value.ListHasType (td : TypeDecls) (vs : List Value) (ts : List Ty) : Prop :=
  vs.length = ts.length ∧ ∀ p ∈ vs.zip ts, Value.HasType td p.1 p.2

/-- `Safe td P p`: `p` never gets stuck, calls only functions at their types with arguments of those
types, and answers with something `P` holds of — whatever well-typed answers its calls get. -/
@[expose] public def Prog.Safe {α : Type} (td : TypeDecls) (P : α → Prop) : Prog α → Prop
  | .ret a => P a
  | .stuck => False
  | .call f xs k =>
    ∃ ps r, f.HasType td (.fn ps r) ∧ Value.ListHasType td xs ps ∧
      ∀ w, w.HasType td r → Prog.Safe td P (k w)

namespace Prog

public theorem Safe.bind {α β : Type} {td : TypeDecls} {P : α → Prop} {Q : β → Prop}
    {p : Prog α} {f : α → Prog β} (hp : p.Safe td P) (hf : ∀ a, P a → (f a).Safe td Q) :
    (p.bind f).Safe td Q := by
  induction p with
  | ret a => exact hf a hp
  | stuck => exact hp.elim
  | call g xs k ih =>
    obtain ⟨ps, r, hg, hxs, hk⟩ := hp
    exact ⟨ps, r, hg, hxs, fun w hw => ih w (hk w hw)⟩

public theorem Safe.mono {α : Type} {td : TypeDecls} {P Q : α → Prop} {p : Prog α}
    (hp : p.Safe td P) (h : ∀ a, P a → Q a) : p.Safe td Q := by
  simpa [Prog.bind_ret] using Safe.bind (f := Prog.ret) hp fun a ha => h a ha

public theorem Safe.mapM {α β : Type} {td : TypeDecls} {P : β → Prop} {g : α → Prog β} :
    ∀ {l : List α}, (∀ x ∈ l, (g x).Safe td P) → (l.mapM g).Safe td (fun ys => ∀ y ∈ ys, P y)
  | [], _ => by simp [Prog.Safe]
  | x :: l, h => by
    rw [List.mapM_cons]
    refine Safe.bind (h x (by simp)) fun y hy => ?_
    refine Safe.bind (Safe.mapM fun x hx => h x (by simp [hx])) fun ys hys => ?_
    simp only [pure_eq, Prog.Safe, List.mem_cons]
    rintro z (rfl | hz)
    · exact hy
    · exact hys z hz

/-- What a replay ends at is what a safe program answers with, given that each call answered at the
result type of the closure called. -/
public theorem Replays.safe {α : Type} {td : TypeDecls} {P : α → Prop} {p : Prog α}
    {tr : List CallRec} {a : α} (h : p.Replays tr a) (hp : p.Safe td P)
    (hcalls : ∀ c ∈ tr, ∀ ps r, c.fn.HasType td (.fn ps r) → c.res.HasType td r) : P a := by
  induction h with
  | ret a => exact hp
  | call cb cg ps body args res _ ih =>
    obtain ⟨ps', r, hf, -, hk⟩ := hp
    exact ih (hk _ (hcalls ⟨cb, cg, ps, body, args, res⟩ (by simp) ps' r hf))
      fun c' hc' => hcalls c' (by simp [hc'])

/-- And wherever a run along such calls gets to is still safe, so in particular not a dead end. -/
public theorem Reaches.safe {α : Type} {td : TypeDecls} {P : α → Prop} {p q : Prog α}
    {tr : List CallRec} (h : p.Reaches tr q) (hp : p.Safe td P)
    (hcalls : ∀ c ∈ tr, ∀ ps r, c.fn.HasType td (.fn ps r) → c.res.HasType td r) : q.Safe td P := by
  induction h with
  | refl => exact hp
  | call cb cg ps body args res _ ih =>
    obtain ⟨ps', r, hf, -, hk⟩ := hp
    exact ih (hk _ (hcalls ⟨cb, cg, ps, body, args, res⟩ (by simp) ps' r hf))
      fun c' hc' => hcalls c' (by simp [hc'])

/-- Two calls of one closure with the same arguments answered the same. -/
@[expose] public def CallsAgree (tr tr' : List CallRec) : Prop :=
  ∀ c ∈ tr, ∀ c' ∈ tr', c.fn = c'.fn → c.args = c'.args → c.res = c'.res

/-- A replay is determined by the answers, so two replays whose calls agree are one. -/
public theorem Replays.unique {α : Type} {p : Prog α} {tr tr' : List CallRec} {a a' : α}
    (h : p.Replays tr a) (h' : p.Replays tr' a') (hagree : CallsAgree tr tr') :
    a = a' ∧ tr = tr' := by
  induction h generalizing tr' a' with
  | ret a => cases h'; exact ⟨rfl, rfl⟩
  | call cb cg ps body args res _ ih =>
    cases h' with
    | call _ _ _ _ _ res' h'' =>
      obtain rfl : res = res' :=
        hagree ⟨cb, cg, ps, body, args, res⟩ (by simp) ⟨cb, cg, ps, body, args, res'⟩ (by simp) rfl
          rfl
      obtain ⟨rfl, rfl⟩ := ih h'' fun c hc c' hc' => hagree c (by simp [hc]) c' (by simp [hc'])
      exact ⟨rfl, rfl⟩

/-- A run that reaches `q` along calls agreeing with a replay's is on that replay's path: the replay
carries on from `q`, with calls it already had. -/
public theorem Reaches.replays {α : Type} {p q : Prog α} {tr tr' : List CallRec} {a : α}
    (h : p.Reaches tr q) (h' : p.Replays tr' a) (hagree : CallsAgree tr tr') :
    ∃ tr'', q.Replays tr'' a ∧ ∀ c ∈ tr'', c ∈ tr' := by
  induction h generalizing tr' with
  | refl p => exact ⟨tr', h', fun _ hc => hc⟩
  | call cb cg ps body args res _ ih =>
    cases h' with
    | call _ _ _ _ _ res' h'' =>
      obtain rfl : res = res' :=
        hagree ⟨cb, cg, ps, body, args, res⟩ (by simp) ⟨cb, cg, ps, body, args, res'⟩ (by simp) rfl
          rfl
      obtain ⟨tr'', hq, hsub⟩ := ih h'' fun c hc c' hc' => hagree c (by simp [hc]) c' (by simp [hc'])
      exact ⟨tr'', hq, fun c hc => by simp [hsub c hc]⟩

public theorem Replays.bind {α β : Type} {p : Prog α} {f : α → Prog β} {t₁ t₂ : List CallRec}
    {a : α} {b : β} (h₁ : p.Replays t₁ a) (h₂ : (f a).Replays t₂ b) :
    (p.bind f).Replays (t₁ ++ t₂) b := by
  induction h₁ with
  | ret a => exact h₂
  | call cb cg ps body args res _ ih => exact .call cb cg ps body args res (ih h₂)

public theorem Replays.of_bind {α β : Type} {p : Prog α} {f : α → Prog β} {tr : List CallRec}
    {b : β} (h : (p.bind f).Replays tr b) :
    ∃ t₁ t₂ a, tr = t₁ ++ t₂ ∧ p.Replays t₁ a ∧ (f a).Replays t₂ b := by
  induction p generalizing tr with
  | ret a => exact ⟨[], tr, a, rfl, .ret a, h⟩
  | stuck => cases h
  | call g xs k ih =>
    cases h with
    | call cb cg ps body _ res h' =>
      obtain ⟨t₁, t₂, a, rfl, h₁, h₂⟩ := ih res h'
      exact ⟨_ :: t₁, t₂, a, rfl, .call cb cg ps body xs res h₁, h₂⟩

/-- A replay of `List.mapM g`, one element at a time: the calls of each element's run, in order. -/
public inductive ReplaysEach {α β : Type} (g : α → Prog β) :
    List α → List CallRec → List β → Prop where
  | nil : ReplaysEach g [] [] []
  | cons {x : α} {xs : List α} {t ts : List CallRec} {y : β} {ys : List β} :
    (g x).Replays t y → ReplaysEach g xs ts ys → ReplaysEach g (x :: xs) (t ++ ts) (y :: ys)

public theorem replays_mapM {α β : Type} {g : α → Prog β} :
    ∀ {l : List α} {tr : List CallRec} {ys : List β},
      (l.mapM g).Replays tr ys ↔ ReplaysEach g l tr ys
  | [], tr, ys => by
    simp only [List.mapM_nil, pure_eq]
    constructor
    · rintro ⟨⟩; exact .nil
    · rintro ⟨⟩; exact .ret _
  | x :: l, tr, ys => by
    simp only [List.mapM_cons, bind_eq, pure_eq]
    constructor
    · intro h
      obtain ⟨t₁, t, y, rfl, h₁, h⟩ := Replays.of_bind h
      obtain ⟨t₂, t₃, ys', rfl, h₂, h₃⟩ := Replays.of_bind h
      cases h₃
      simpa using ReplaysEach.cons h₁ (replays_mapM.mp h₂)
    · intro h
      cases h with
      | @cons _ _ _ ts y ys h₁ h₂ =>
        have h₃ : ((l.mapM g).bind fun ys => Prog.ret (y :: ys)).Replays ts (y :: ys) := by
          simpa using Replays.bind (f := fun ys => Prog.ret (y :: ys)) (replays_mapM.mpr h₂)
            (.ret (y :: ys))
        exact Replays.bind h₁ h₃

public theorem replays_callFn {f : Value} {xs : List Value} {tr : List CallRec} {w : Value} :
    (callFn f xs).Replays tr w ↔ ∃ c : CallRec, f = c.fn ∧ xs = c.args ∧ w = c.res ∧ tr = [c] := by
  constructor
  · rintro ⟨⟩
    next h => cases h; exact ⟨_, rfl, rfl, rfl, rfl⟩
  · rintro ⟨⟨cb, cg, ps, body, _, _⟩, rfl, rfl, rfl, rfl⟩
    exact .call _ _ _ _ _ _ (.ret _)

public theorem replays_callBool {f : Value} {xs : List Value} {tr : List CallRec} {b : Bool} :
    (callBool f xs).Replays tr b ↔
      ∃ c : CallRec, f = c.fn ∧ xs = c.args ∧ c.res = .bool b ∧ tr = [c] := by
  constructor
  · rintro ⟨⟩
    next res h =>
    cases res <;> try cases h
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · rintro ⟨⟨cb, cg, ps, body, _, res⟩, rfl, rfl, hres, rfl⟩
    simp only at hres
    subst hres
    exact .call _ _ _ _ _ _ (.ret _)

end Prog

@[simp] public theorem Value.listHasType_nil {td : TypeDecls} {vs : List Value} :
    Value.ListHasType td vs [] ↔ vs = [] := by
  cases vs <;> simp [Value.ListHasType]

@[simp] public theorem Value.listHasType_cons {td : TypeDecls} {vs : List Value} {t : Ty}
    {ts : List Ty} :
    Value.ListHasType td vs (t :: ts) ↔
      ∃ v vs', vs = v :: vs' ∧ v.HasType td t ∧ Value.ListHasType td vs' ts := by
  cases vs with
  | nil => simp [Value.ListHasType]
  | cons v vs => simp [Value.ListHasType]; grind

/-- Values of a context's types, position by position, fit it. -/
public theorem ArgsHaveType.of_listHasType {td : TypeDecls} :
    ∀ {ps : Context} {xs : List Value}, Value.ListHasType td xs (ps.map Prod.snd) →
      ArgsHaveType td ps xs
  | [], _, h => by
    obtain rfl := Value.listHasType_nil.mp h
    exact .nil
  | (x, _) :: _, _, h => by
    obtain ⟨_, _, rfl, hv, h'⟩ := Value.listHasType_cons.mp h
    exact .cons x hv (ArgsHaveType.of_listHasType h')

/-- A value of a function type is a closure. -/
public theorem Value.eq_closure_of_hasType {td : TypeDecls} {v : Value} {ps : List Ty} {r : Ty}
    (h : v.HasType td (.fn ps r)) : ∃ cb cg ps' body, v = .closure cb cg ps' body := by
  cases h
  exact ⟨_, _, _, _, rfl⟩

/-! ## Sorting by a table of answers

What a sort by a comparison makes of the answers it collected: the comparison was asked about every
pair of *positions*, so the order is read off positions, which needs no equality on values.  When the
answers are a function of the values at those positions — which they are, `Eval` being deterministic
— this is `Value.sortWith` of that function (`Value.sortWithTable_eq`). -/

/-- The answer at row `i`, column `j`, `false` where there is none. -/
@[expose] public def Value.tableAt (rows : List (List Bool)) (i j : Nat) : Bool :=
  ((rows[i]?).bind (·[j]?)).getD false

/-- `vs` in the order the answers at their positions put them in, stably. -/
@[expose] public def Value.sortWithTable (rows : List (List Bool)) (vs : List Value) :
    List Value :=
  (vs.zipIdx.mergeSort fun p q => Value.tableAt rows p.2 q.2).map Prod.fst

public theorem Value.sortWithTable_eq {rows : List (List Bool)} {vs : List Value}
    {cmp : Value → Value → Bool}
    (h : ∀ i j (hi : i < vs.length) (hj : j < vs.length), Value.tableAt rows i j = cmp vs[i] vs[j]) :
    Value.sortWithTable rows vs = Value.sortWith cmp vs := by
  unfold Value.sortWithTable Value.sortWith
  rw [List.map_mergeSort (s := cmp), List.zipIdx_map_fst]
  rintro ⟨x, i⟩ ha ⟨y, j⟩ hb
  obtain ⟨-, hi, hx⟩ := List.mem_zipIdx ha
  obtain ⟨-, hj, hy⟩ := List.mem_zipIdx hb
  simp only [Nat.zero_add, Nat.sub_zero] at hi hj hx hy
  rw [hx, hy]
  exact h i j hi hj

public theorem Value.mem_sortWithTable {rows : List (List Bool)} {vs : List Value} {v : Value}
    (h : v ∈ Value.sortWithTable rows vs) : v ∈ vs := by
  obtain ⟨⟨x, i⟩, hp, rfl⟩ := List.mem_map.mp h
  obtain ⟨-, hi, hx⟩ := List.mem_zipIdx (List.mem_mergeSort.mp hp)
  simp only [Nat.zero_add, Nat.sub_zero] at hi hx
  rw [hx]
  exact List.getElem_mem _

/-! ## Specs -/

/-- The shape every value of type `p` has, where `p` settles one. -/
@[expose] public def PTy.shape? : PTy → Option Value.Shape
  | .var _ => none
  | .bool => some .bool
  | .int => some .int
  | .string => some .string
  | .option _ => some .option
  | .except .. => some .except
  | .list _ => some .list
  | .array _ => some .array
  | .hashmap .. => some .hashmap
  | .tuple _ => some .tuple
  | .fn .. => some .closure
  | .struct _ => some .struct
  | .ind _ => some .ind

/-- A primitive: its signature, its implementation, and the proof that the implementation keeps the
promise its scheme makes. -/
public structure PrimSpec extends PrimSig where
  impl : List Value → Prog Value
  safe : ∀ (td : TypeDecls) (σ : TySubst) (vs : List Value), scheme.Holds td σ →
    Value.ListHasType td vs (scheme.params.map (·.subst σ)) →
      (impl vs).Safe td (fun v => v.HasType td (scheme.result.subst σ))
  /-- What it answers with has the shape the head of its result type gives, whatever the operands:
  what `Expression.shape` reads off a `prim` without a type to hand. -/
  shape : ∀ (vs : List Value) (tr : List CallRec) (v : Value) (s : Value.Shape),
    (impl vs).Replays tr v → scheme.result.shape? = some s → v.shape = s

namespace Builtin

@[expose] public def reverseImpl : List Value → Prog Value
  | [.list vs] => .ret (.list vs.reverse)
  | _ => .stuck

@[expose] public def lengthImpl : List Value → Prog Value
  | [.list vs] => .ret (.int (vs.length : Int))
  | _ => .stuck

/-- One call per element, in order.  The function is checked to be a closure up front, so a mapping
over an empty list with something else is stuck all the same. -/
@[expose] public def mapImpl : List Value → Prog Value
  | [.list vs, f@(.closure ..)] => do
    let ws ← vs.mapM fun v => Prog.callFn f [v]
    return .list ws
  | _ => .stuck

/-- The comparison is called on every ordered pair of elements, row by row, before anything is
sorted, so a comparison that goes wrong on any pair leaves the sort stuck. -/
@[expose] public def sortByImpl : List Value → Prog Value
  | [.list vs, f@(.closure ..)] => do
    let rows ← vs.mapM fun a => vs.mapM fun b => Prog.callBool f [a, b]
    return .list (Value.sortWithTable rows vs)
  | _ => .stuck

/-- The predicate is called once per element, in order, and the elements it accepted come back. -/
@[expose] public def filterImpl : List Value → Prog Value
  | [.list vs, f@(.closure ..)] => do
    let bs ← vs.mapM fun v => Prog.callBool f [v]
    return .list (((vs.zip bs).filter (·.2)).map (·.1))
  | _ => .stuck

/-- One call per element, in order, each of which must answer with a list. -/
@[expose] public def flatMapImpl : List Value → Prog Value
  | [.list vs, f@(.closure ..)] => do
    let vss ← vs.mapM fun v => Prog.callList f [v]
    return .list vss.flatten
  | _ => .stuck

/-- The position of the first element `f` accepts, calling it on no element after that one. -/
@[expose] public def findIdx (f : Value) : List Value → Prog (Option Nat)
  | [] => .ret none
  | v :: vs => .call f [v] fun
    | .bool true => .ret (some 0)
    | .bool false => (findIdx f vs).bind fun r => .ret (r.map (· + 1))
    | _ => .stuck

@[expose] public def findIndexImpl : List Value → Prog Value
  | [.list vs, f@(.closure ..)] => do
    let r ← findIdx f vs
    return .option (r.map fun i => .int (i : Int))
  | _ => .stuck

/-- The key of every element first, in order; then the sort, which is stuck where two keys have no
comparison. -/
@[expose] public def sortOnImpl : List Value → Prog Value
  | [.list vs, f@(.closure ..)] => do
    let ks ← vs.mapM fun v => Prog.callFn f [v]
    if ks.all fun k => ks.all fun k' => (Value.cmp? k k').isSome then
      return .list ((Value.sortByKey (vs.zip ks)).map Prod.fst)
    else .stuck
  | _ => .stuck

/-- A left fold from `a`: the step called on the accumulator and each element in order. -/
@[expose] public def foldlProg (f : Value) : Value → List Value → Prog Value
  | a, [] => .ret a
  | a, v :: vs => .call f [a, v] fun a' => foldlProg f a' vs

@[expose] public def foldlImpl : List Value → Prog Value
  | [.list vs, a, f@(.closure ..)] => foldlProg f a vs
  | _ => .stuck

@[expose] public def listIndexImpl : List Value → Prog Value
  | [.list vs, .int n] => .ret (.option (Value.index? vs n))
  | _ => .stuck

@[expose] public def arrayIndexImpl : List Value → Prog Value
  | [.array vs, .int n] => .ret (.option (Value.arrayIndex? vs n))
  | _ => .stuck

@[expose] public def arrayToListImpl : List Value → Prog Value
  | [.array vs] => .ret (.list vs.toList)
  | _ => .stuck

@[expose] public def arrayFromListImpl : List Value → Prog Value
  | [.list vs] => .ret (.array vs.toArray)
  | _ => .stuck

@[expose] public def hashmapEmptyImpl : List Value → Prog Value
  | [] => .ret (.hashmap [])
  | _ => .stuck

/-- Stuck where a key of the map cannot be compared with the new one. -/
@[expose] public def hashmapPutImpl : List Value → Prog Value
  | [.hashmap kvs, k, v] =>
    match KeyValues.erase? kvs k with
    | some kvs' => .ret (.hashmap ((k, v) :: kvs'))
    | none => .stuck
  | _ => .stuck

/-- Stuck where a key of the map cannot be compared with the one looked up. -/
@[expose] public def hashmapGetImpl : List Value → Prog Value
  | [.hashmap kvs, k] =>
    match KeyValues.lookup? kvs k with
    | some o => .ret (.option o)
    | none => .stuck
  | _ => .stuck

/-- One call per binding, in order, with the key and the value; the keys are kept. -/
@[expose] public def hashmapMapImpl : List Value → Prog Value
  | [.hashmap kvs, f@(.closure ..)] => do
    let ws ← kvs.mapM fun p => Prog.callFn f [p.1, p.2]
    return .hashmap ((kvs.zip ws).map fun q => (q.1.1, q.2))
  | _ => .stuck

@[expose] public def hashmapToListImpl : List Value → Prog Value
  | [.hashmap kvs] => .ret (.list (kvs.map fun p => .tuple [p.1, p.2]))
  | _ => .stuck

@[expose] public def stringLengthImpl : List Value → Prog Value
  | [.string s] => .ret (.int (s.length : Int))
  | _ => .stuck

@[expose] public def filePathFileNameImpl : List Value → Prog Value
  | [.string s] => .ret (.option (s.posixFileName.map .string))
  | _ => .stuck

@[expose] public def intMinImpl : List Value → Prog Value
  | [.int a, .int b] => .ret (.int (Min.min a b))
  | _ => .stuck

@[expose] public def intMaxImpl : List Value → Prog Value
  | [.int a, .int b] => .ret (.int (Max.max a b))
  | _ => .stuck

public theorem reverseImpl_safe (td : TypeDecls) (σ : TySubst) (vs : List Value)
    (_ : (Builtin.sig .listReverse).scheme.Holds td σ)
    (h : Value.ListHasType td vs ((Builtin.sig .listReverse).scheme.params.map (·.subst σ))) :
    (reverseImpl vs).Safe td
      (fun v => v.HasType td ((Builtin.sig .listReverse).scheme.result.subst σ)) := by
  simp only [Builtin.sig, List.map, PTy.subst, Value.listHasType_cons,
    Value.listHasType_nil] at h ⊢
  obtain ⟨v, _, rfl, hv, rfl⟩ := h
  obtain ⟨xs, rfl, hall⟩ := Value.eq_list_of_hasType hv
  exact .list fun w hw => hall w (List.mem_reverse.mp hw)

public theorem lengthImpl_safe (td : TypeDecls) (σ : TySubst) (vs : List Value)
    (_ : (Builtin.sig .listLength).scheme.Holds td σ)
    (h : Value.ListHasType td vs ((Builtin.sig .listLength).scheme.params.map (·.subst σ))) :
    (lengthImpl vs).Safe td
      (fun v => v.HasType td ((Builtin.sig .listLength).scheme.result.subst σ)) := by
  simp only [Builtin.sig, List.map, PTy.subst, Value.listHasType_cons,
    Value.listHasType_nil] at h ⊢
  obtain ⟨v, _, rfl, hv, rfl⟩ := h
  obtain ⟨xs, rfl, -⟩ := Value.eq_list_of_hasType hv
  exact .int _

public theorem mapImpl_safe (td : TypeDecls) (σ : TySubst) (vs : List Value)
    (_ : (Builtin.sig .listMap).scheme.Holds td σ)
    (h : Value.ListHasType td vs ((Builtin.sig .listMap).scheme.params.map (·.subst σ))) :
    (mapImpl vs).Safe td
      (fun v => v.HasType td ((Builtin.sig .listMap).scheme.result.subst σ)) := by
  simp only [Builtin.sig, List.map, PTy.subst, PTy.substList, Value.listHasType_cons,
    Value.listHasType_nil] at h ⊢
  obtain ⟨v, _, rfl, hv, f, _, rfl, hf, rfl⟩ := h
  obtain ⟨xs, rfl, hall⟩ := Value.eq_list_of_hasType hv
  obtain ⟨cb, cg, ps, body, rfl⟩ := Value.eq_closure_of_hasType hf
  simp only [mapImpl, Prog.bind_eq, Prog.pure_eq]
  refine Prog.Safe.bind (Prog.Safe.mapM fun x hx => ?_) fun ws hws => .list hws
  exact ⟨_, _, hf, by simpa [Value.ListHasType] using hall x hx, fun w hw => hw⟩

public theorem sortByImpl_safe (td : TypeDecls) (σ : TySubst) (vs : List Value)
    (_ : (Builtin.sig .listSortBy).scheme.Holds td σ)
    (h : Value.ListHasType td vs ((Builtin.sig .listSortBy).scheme.params.map (·.subst σ))) :
    (sortByImpl vs).Safe td
      (fun v => v.HasType td ((Builtin.sig .listSortBy).scheme.result.subst σ)) := by
  simp only [Builtin.sig, List.map, PTy.subst, PTy.substList, Value.listHasType_cons,
    Value.listHasType_nil] at h ⊢
  obtain ⟨v, _, rfl, hv, f, _, rfl, hf, rfl⟩ := h
  obtain ⟨xs, rfl, hall⟩ := Value.eq_list_of_hasType hv
  obtain ⟨cb, cg, ps, body, rfl⟩ := Value.eq_closure_of_hasType hf
  simp only [sortByImpl, Prog.bind_eq, Prog.pure_eq]
  refine Prog.Safe.bind (P := fun _ => True)
    (Prog.Safe.mono (Prog.Safe.mapM fun a ha => Prog.Safe.mapM (P := fun _ => True) fun b hb => ?_)
      fun _ _ => trivial)
    fun rows _ => .list fun w hw => hall w (Value.mem_sortWithTable hw)
  refine ⟨_, _, hf, by simpa [Value.ListHasType] using ⟨hall a ha, hall b hb⟩, fun w hw => ?_⟩
  obtain ⟨b, rfl⟩ := Value.isBool_of_hasType hw
  simp [Prog.Safe]

/-- What `PrimSpec.safe` asks of `impl` as the implementation of `b`. -/
@[expose] public def SafeFor (b : Builtin) (impl : List Value → Prog Value) : Prop :=
  ∀ (td : TypeDecls) (σ : TySubst) (vs : List Value), (Builtin.sig b).scheme.Holds td σ →
    Value.ListHasType td vs ((Builtin.sig b).scheme.params.map (·.subst σ)) →
      (impl vs).Safe td (fun v => v.HasType td ((Builtin.sig b).scheme.result.subst σ))

/-- A call of a closure typed `.fn ps r` with arguments of the types `ps`, whose answer `k` makes
safe whatever it is. -/
private theorem safe_call {α : Type} {td : TypeDecls} {P : α → Prop} {f : Value} {xs : List Value}
    {ps : List Ty} {r : Ty} {k : Value → Prog α} (hf : f.HasType td (.fn ps r))
    (hxs : Value.ListHasType td xs ps) (hk : ∀ w, w.HasType td r → (k w).Safe td P) :
    (Prog.call f xs k).Safe td P :=
  ⟨_, _, hf, hxs, hk⟩

private theorem listHasType_one {td : TypeDecls} {v : Value} {t : Ty} (h : v.HasType td t) :
    Value.ListHasType td [v] [t] := by
  simpa [Value.ListHasType] using h

private theorem listHasType_two {td : TypeDecls} {v w : Value} {t u : Ty} (h : v.HasType td t)
    (h' : w.HasType td u) : Value.ListHasType td [v, w] [t, u] := by
  simpa [Value.ListHasType] using ⟨h, h'⟩

public theorem filterImpl_safe : SafeFor .listFilter filterImpl := by
  intro td σ vs _ h
  simp only [Builtin.sig, List.map, PTy.subst, PTy.substList, Value.listHasType_cons,
    Value.listHasType_nil] at h ⊢
  obtain ⟨v, _, rfl, hv, f, _, rfl, hf, rfl⟩ := h
  obtain ⟨xs, rfl, hall⟩ := Value.eq_list_of_hasType hv
  obtain ⟨cb, cg, ps, body, rfl⟩ := Value.eq_closure_of_hasType hf
  simp only [filterImpl, Prog.bind_eq, Prog.pure_eq]
  refine Prog.Safe.bind (P := fun _ => True)
    (Prog.Safe.mono (Prog.Safe.mapM (P := fun _ => True) fun x hx =>
      safe_call hf (listHasType_one (hall x hx)) fun w hw => ?_) fun _ _ => trivial)
    fun bs _ => .list fun w hw => ?_
  · obtain ⟨b, rfl⟩ := Value.isBool_of_hasType hw
    simp [Prog.Safe]
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hw
    exact hall _ (List.of_mem_zip (List.mem_filter.mp hp).1).1

public theorem flatMapImpl_safe : SafeFor .listFlatMap flatMapImpl := by
  intro td σ vs _ h
  simp only [Builtin.sig, List.map, PTy.subst, PTy.substList, Value.listHasType_cons,
    Value.listHasType_nil] at h ⊢
  obtain ⟨v, _, rfl, hv, f, _, rfl, hf, rfl⟩ := h
  obtain ⟨xs, rfl, hall⟩ := Value.eq_list_of_hasType hv
  obtain ⟨cb, cg, ps, body, rfl⟩ := Value.eq_closure_of_hasType hf
  simp only [flatMapImpl, Prog.bind_eq, Prog.pure_eq]
  refine Prog.Safe.bind (P := fun vss => ∀ l ∈ vss, ∀ w ∈ l, Value.HasType td w (σ.get 1))
    (Prog.Safe.mapM (P := fun l => ∀ w ∈ l, Value.HasType td w (σ.get 1)) fun x hx =>
      safe_call hf (listHasType_one (hall x hx)) fun w hw => ?_)
    fun vss hvss => .list fun w hw => ?_
  · obtain ⟨ws, rfl, hws⟩ := Value.eq_list_of_hasType hw
    exact hws
  · obtain ⟨l, hl, hwl⟩ := List.mem_flatten.mp hw
    exact hvss l hl w hwl

private theorem findIdx_safe {td : TypeDecls} {f : Value} {t : Ty} (hf : f.HasType td (.fn [t] .bool)) :
    ∀ {xs : List Value}, (∀ x ∈ xs, x.HasType td t) → (findIdx f xs).Safe td (fun _ => True)
  | [], _ => trivial
  | x :: xs, hall => safe_call hf (listHasType_one (hall x (by simp))) fun w hw => by
    obtain ⟨b, rfl⟩ := Value.isBool_of_hasType hw
    cases b with
    | true => trivial
    | false =>
      exact Prog.Safe.bind (findIdx_safe hf fun y hy => hall y (by simp [hy])) fun _ _ => trivial

public theorem findIndexImpl_safe : SafeFor .listFindIndex findIndexImpl := by
  intro td σ vs _ h
  simp only [Builtin.sig, List.map, PTy.subst, PTy.substList, Value.listHasType_cons,
    Value.listHasType_nil] at h ⊢
  obtain ⟨v, _, rfl, hv, f, _, rfl, hf, rfl⟩ := h
  obtain ⟨xs, rfl, hall⟩ := Value.eq_list_of_hasType hv
  obtain ⟨cb, cg, ps, body, rfl⟩ := Value.eq_closure_of_hasType hf
  simp only [findIndexImpl, Prog.bind_eq, Prog.pure_eq]
  refine Prog.Safe.bind (findIdx_safe hf hall) fun r _ => ?_
  cases r with
  | none => exact .optionNone
  | some i => exact .optionSome (.int _)

public theorem sortOnImpl_safe : SafeFor .listSortOn sortOnImpl := by
  intro td σ vs hH h
  have ho : Ty.orderable (σ.get 1) = true := by
    simpa [Constraint.check] using hH (.orderable 1) (by simp [Builtin.sig])
  simp only [Builtin.sig, List.map, PTy.subst, PTy.substList, Value.listHasType_cons,
    Value.listHasType_nil] at h ⊢
  obtain ⟨v, _, rfl, hv, f, _, rfl, hf, rfl⟩ := h
  obtain ⟨xs, rfl, hall⟩ := Value.eq_list_of_hasType hv
  obtain ⟨cb, cg, ps, body, rfl⟩ := Value.eq_closure_of_hasType hf
  simp only [sortOnImpl, Prog.bind_eq, Prog.pure_eq]
  refine Prog.Safe.bind
    (Prog.Safe.mapM (P := fun k : Value => k.HasType td (σ.get 1)) fun x hx =>
      safe_call hf (listHasType_one (hall x hx)) fun w hw => by exact hw)
    fun ks hks => ?_
  split
  · exact .list (Value.hasType_sortByKey hall)
  · next hne =>
    exact hne (by
      simp only [List.all_eq_true]
      exact fun k hk k' hk' => Value.cmp?_isSome_of_orderable (hks k hk) (hks k' hk') ho)

private theorem foldlProg_safe {td : TypeDecls} {f : Value} {t a : Ty}
    (hf : f.HasType td (.fn [a, t] a)) :
    ∀ {acc : Value} {xs : List Value}, acc.HasType td a → (∀ x ∈ xs, x.HasType td t) →
      (foldlProg f acc xs).Safe td (fun v => v.HasType td a)
  | _, [], hacc, _ => hacc
  | _, x :: xs, hacc, hall => safe_call hf (listHasType_two hacc (hall x (by simp))) fun _ hw =>
    foldlProg_safe hf hw fun y hy => hall y (by simp [hy])

public theorem foldlImpl_safe : SafeFor .listFoldl foldlImpl := by
  intro td σ vs _ h
  simp only [Builtin.sig, List.map, PTy.subst, PTy.substList, Value.listHasType_cons,
    Value.listHasType_nil] at h ⊢
  obtain ⟨v, _, rfl, hv, a, _, rfl, ha, f, _, rfl, hf, rfl⟩ := h
  obtain ⟨xs, rfl, hall⟩ := Value.eq_list_of_hasType hv
  obtain ⟨cb, cg, ps, body, rfl⟩ := Value.eq_closure_of_hasType hf
  exact foldlProg_safe hf ha hall

public theorem listIndexImpl_safe : SafeFor .listIndex listIndexImpl := by
  intro td σ vs _ h
  simp only [Builtin.sig, List.map, PTy.subst, Value.listHasType_cons, Value.listHasType_nil] at h ⊢
  obtain ⟨v, _, rfl, hv, n, _, rfl, hn, rfl⟩ := h
  obtain ⟨xs, rfl, hall⟩ := Value.eq_list_of_hasType hv
  obtain ⟨i, rfl⟩ := Value.hasType_int_iff.mp hn
  simp only [listIndexImpl, Prog.Safe]
  cases hw : Value.index? xs i with
  | none => exact .optionNone
  | some w => exact .optionSome (hall w (Value.mem_of_index? hw))

public theorem arrayIndexImpl_safe : SafeFor .arrayIndex arrayIndexImpl := by
  intro td σ vs _ h
  simp only [Builtin.sig, List.map, PTy.subst, Value.listHasType_cons, Value.listHasType_nil] at h ⊢
  obtain ⟨v, _, rfl, hv, n, _, rfl, hn, rfl⟩ := h
  obtain ⟨xs, rfl, hall⟩ := Value.eq_array_of_hasType hv
  obtain ⟨i, rfl⟩ := Value.hasType_int_iff.mp hn
  simp only [arrayIndexImpl, Prog.Safe]
  cases hw : Value.arrayIndex? xs i with
  | none => exact .optionNone
  | some w => exact .optionSome (hall w (Value.mem_of_arrayIndex? hw))

public theorem arrayToListImpl_safe : SafeFor .arrayToList arrayToListImpl := by
  intro td σ vs _ h
  simp only [Builtin.sig, List.map, PTy.subst, Value.listHasType_cons, Value.listHasType_nil] at h ⊢
  obtain ⟨v, _, rfl, hv, rfl⟩ := h
  obtain ⟨xs, rfl, hall⟩ := Value.eq_array_of_hasType hv
  exact .list hall

public theorem arrayFromListImpl_safe : SafeFor .arrayFromList arrayFromListImpl := by
  intro td σ vs _ h
  simp only [Builtin.sig, List.map, PTy.subst, Value.listHasType_cons, Value.listHasType_nil] at h ⊢
  obtain ⟨v, _, rfl, hv, rfl⟩ := h
  obtain ⟨xs, rfl, hall⟩ := Value.eq_list_of_hasType hv
  exact .array (by simpa using hall)

public theorem hashmapEmptyImpl_safe : SafeFor .hashmapEmpty hashmapEmptyImpl := by
  intro td σ vs _ h
  simp only [Builtin.sig, List.map, Value.listHasType_nil] at h
  subst h
  exact .hashmap (by simp) (by simp)

public theorem hashmapPutImpl_safe : SafeFor .hashmapPut hashmapPutImpl := by
  intro td σ vs hH h
  have hc : Ty.comparable td (σ.get 0) = true := by
    simpa [Constraint.check] using hH (.comparable 0) (by simp [Builtin.sig])
  simp only [Builtin.sig, List.map, PTy.subst, Value.listHasType_cons, Value.listHasType_nil] at h ⊢
  obtain ⟨m, _, rfl, hm, k, _, rfl, hk, v, _, rfl, hv, rfl⟩ := h
  obtain ⟨kvs, rfl⟩ := Value.eq_hashmap_of_hasType hm
  obtain ⟨kt', vt', hkeys, hvals, heq⟩ := Value.hasType_hashmap_iff.mp hm
  obtain ⟨rfl, rfl⟩ := Ty.hashmap.inj heq
  simp only [hashmapPutImpl]
  split
  · next kvs' herase =>
    refine .hashmap (fun p hp => ?_) (fun p hp => ?_) <;> rcases List.mem_cons.mp hp with rfl | hp'
    · exact hk
    · exact hkeys p (KeyValues.mem_of_erase? herase hp')
    · exact hv
    · exact hvals p (KeyValues.mem_of_erase? herase hp')
  · next hnone =>
    obtain ⟨_, he⟩ := KeyValues.erase?_of_comparable (Value.comparable_of_comparable hc) hkeys hk
    simp [he] at hnone

public theorem hashmapGetImpl_safe : SafeFor .hashmapGet hashmapGetImpl := by
  intro td σ vs hH h
  have hc : Ty.comparable td (σ.get 0) = true := by
    simpa [Constraint.check] using hH (.comparable 0) (by simp [Builtin.sig])
  simp only [Builtin.sig, List.map, PTy.subst, Value.listHasType_cons, Value.listHasType_nil] at h ⊢
  obtain ⟨m, _, rfl, hm, k, _, rfl, hk, rfl⟩ := h
  obtain ⟨kvs, rfl⟩ := Value.eq_hashmap_of_hasType hm
  obtain ⟨kt', vt', hkeys, hvals, heq⟩ := Value.hasType_hashmap_iff.mp hm
  obtain ⟨rfl, rfl⟩ := Ty.hashmap.inj heq
  simp only [hashmapGetImpl]
  split
  · next o hlookup =>
    cases o with
    | none => exact .optionNone
    | some w =>
      obtain ⟨k', hk'⟩ := KeyValues.mem_of_lookup? hlookup
      exact .optionSome (hvals (k', w) hk')
  · next hnone =>
    obtain ⟨_, hl⟩ := KeyValues.lookup?_of_comparable (Value.comparable_of_comparable hc) hkeys hk
    simp [hl] at hnone

public theorem hashmapMapImpl_safe : SafeFor .hashmapMap hashmapMapImpl := by
  intro td σ vs _ h
  simp only [Builtin.sig, List.map, PTy.subst, PTy.substList, Value.listHasType_cons,
    Value.listHasType_nil] at h ⊢
  obtain ⟨m, _, rfl, hm, f, _, rfl, hf, rfl⟩ := h
  obtain ⟨kvs, rfl⟩ := Value.eq_hashmap_of_hasType hm
  obtain ⟨kt', vt', hkeys, hvals, heq⟩ := Value.hasType_hashmap_iff.mp hm
  obtain ⟨rfl, rfl⟩ := Ty.hashmap.inj heq
  obtain ⟨cb, cg, ps, body, rfl⟩ := Value.eq_closure_of_hasType hf
  simp only [hashmapMapImpl, Prog.bind_eq, Prog.pure_eq]
  refine Prog.Safe.bind (Prog.Safe.mapM fun p hp =>
    safe_call hf (listHasType_two (hkeys p hp) (hvals p hp)) fun w hw => hw) fun ws hws => ?_
  refine .hashmap (fun q hq => ?_) (fun q hq => ?_) <;> obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
  · exact hkeys r.1 (List.of_mem_zip hr).1
  · exact hws r.2 (List.of_mem_zip hr).2

public theorem hashmapToListImpl_safe : SafeFor .hashmapToList hashmapToListImpl := by
  intro td σ vs _ h
  simp only [Builtin.sig, List.map, PTy.subst, PTy.substList, Value.listHasType_cons,
    Value.listHasType_nil] at h ⊢
  obtain ⟨m, _, rfl, hm, rfl⟩ := h
  obtain ⟨kvs, rfl⟩ := Value.eq_hashmap_of_hasType hm
  obtain ⟨kt', vt', hkeys, hvals, heq⟩ := Value.hasType_hashmap_iff.mp hm
  obtain ⟨rfl, rfl⟩ := Ty.hashmap.inj heq
  refine .list fun v hv => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
  refine .tuple (by simp) fun q hq => ?_
  simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
    or_false] at hq
  rcases hq with rfl | rfl
  · exact hkeys p hp
  · exact hvals p hp

public theorem stringLengthImpl_safe : SafeFor .stringLength stringLengthImpl := by
  intro td σ vs _ h
  simp only [Builtin.sig, List.map, PTy.subst, Value.listHasType_cons, Value.listHasType_nil] at h ⊢
  obtain ⟨v, _, rfl, hv, rfl⟩ := h
  obtain ⟨s, rfl⟩ := Value.hasType_string_iff.mp hv
  exact .int _

public theorem filePathFileNameImpl_safe : SafeFor .filePathFileName filePathFileNameImpl := by
  intro td σ vs _ h
  simp only [Builtin.sig, List.map, PTy.subst, Value.listHasType_cons, Value.listHasType_nil] at h ⊢
  obtain ⟨v, _, rfl, hv, rfl⟩ := h
  obtain ⟨s, rfl⟩ := Value.hasType_string_iff.mp hv
  simp only [filePathFileNameImpl, Prog.Safe]
  cases s.posixFileName with
  | none => exact .optionNone
  | some n => exact .optionSome (.string n)

public theorem intMinImpl_safe : SafeFor .intMin intMinImpl := by
  intro td σ vs _ h
  simp only [Builtin.sig, List.map, PTy.subst, Value.listHasType_cons, Value.listHasType_nil] at h ⊢
  obtain ⟨v, _, rfl, hv, w, _, rfl, hw, rfl⟩ := h
  obtain ⟨a, rfl⟩ := Value.hasType_int_iff.mp hv
  obtain ⟨b, rfl⟩ := Value.hasType_int_iff.mp hw
  exact .int _

public theorem intMaxImpl_safe : SafeFor .intMax intMaxImpl := by
  intro td σ vs _ h
  simp only [Builtin.sig, List.map, PTy.subst, Value.listHasType_cons, Value.listHasType_nil] at h ⊢
  obtain ⟨v, _, rfl, hv, w, _, rfl, hw, rfl⟩ := h
  obtain ⟨a, rfl⟩ := Value.hasType_int_iff.mp hv
  obtain ⟨b, rfl⟩ := Value.hasType_int_iff.mp hw
  exact .int _

end Builtin

/-! ## Replaying the builtins

What a replay of each builtin's implementation comes to: the operands it took apart, the calls it
made, and what it answered.  These are what the builtin-specific lemmas about `Eval`
(Lang/Eval/Builtins.lean) are read through. -/

namespace Prog

public theorem ReplaysEach.length_eq {α β : Type} {g : α → Prog β} {l : List α}
    {tr : List CallRec} {ys : List β} (h : ReplaysEach g l tr ys) : l.length = ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- The run of the element at a position, with calls drawn from the whole trace. -/
public theorem ReplaysEach.getElem? {α β : Type} {g : α → Prog β} {l : List α}
    {tr : List CallRec} {ys : List β} (h : ReplaysEach g l tr ys) :
    ∀ {i : Nat} {x : α}, l[i]? = some x →
      ∃ y t, ys[i]? = some y ∧ (∀ c ∈ t, c ∈ tr) ∧ (g x).Replays t y := by
  induction h with
  | nil => simp
  | @cons x xs t ts y ys hx _ ih =>
    intro i x' hi
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      exact ⟨y, t, rfl, fun c hc => by simp [hc], hx⟩
    | succ i =>
      obtain ⟨y', t', hy, hsub, hr⟩ := ih (by simpa using hi)
      exact ⟨y', t', by simpa using hy, fun c hc => by simp [hsub c hc], hr⟩

public theorem ReplaysEach.of_forall {α β : Type} {g : α → Prog β} {T : α → List CallRec}
    {Y : α → β} : ∀ {l : List α}, (∀ x ∈ l, (g x).Replays (T x) (Y x)) →
      ReplaysEach g l (l.flatMap T) (l.map Y)
  | [], _ => .nil
  | x :: l, h => by
    simpa using ReplaysEach.cons (h x (by simp)) (ReplaysEach.of_forall fun y hy => h y (by simp [hy]))

/-- A mapping's calls, one per element and in order. -/
public theorem replaysEach_callFn {cb : Bindings} {cg : Globals} {ps : Context} {body : Expression} :
    ∀ {xs : List Value} {tr : List CallRec} {ys : List Value},
      ReplaysEach (fun x => callFn (.closure cb cg ps body) [x]) xs tr ys ↔
        xs.length = ys.length ∧ tr = (xs.zip ys).map fun p => ⟨cb, cg, ps, body, [p.1], p.2⟩
  | [], tr, ys => by
    constructor
    · rintro ⟨⟩; simp
    · rintro ⟨hlen, rfl⟩
      obtain rfl : ys = [] := List.eq_nil_of_length_eq_zero hlen.symm
      exact .nil
  | x :: xs, tr, ys => by
    constructor
    · intro h
      cases h with
      | cons hx hrest =>
        obtain ⟨c, hf, hxs, rfl, rfl⟩ := replays_callFn.mp hx
        obtain ⟨hlen, rfl⟩ := replaysEach_callFn.mp hrest
        simp only [CallRec.fn, Value.closure.injEq] at hf
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hf
        refine ⟨by simp [hlen], ?_⟩
        simp [hxs]
    · rintro ⟨hlen, rfl⟩
      cases ys with
      | nil => simp at hlen
      | cons y ys =>
        simp only [List.zip_cons_cons, List.map_cons]
        exact .cons (t := [_]) (replays_callFn.mpr ⟨_, rfl, rfl, rfl, rfl⟩)
          (replaysEach_callFn.mpr ⟨by simpa using hlen, rfl⟩)

@[simp] public theorem replays_ret_iff {α : Type} {a b : α} {tr : List CallRec} :
    (Prog.ret a).Replays tr b ↔ tr = [] ∧ b = a := by
  constructor
  · rintro ⟨⟩; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact .ret _

@[simp] public theorem replays_stuck_iff {α : Type} {b : α} {tr : List CallRec} :
    (Prog.stuck : Prog α).Replays tr b ↔ False :=
  ⟨fun h => (by cases h), False.elim⟩

public theorem replays_call_iff {α : Type} {g : Value} {xs : List Value} {k : Value → Prog α}
    {tr : List CallRec} {a : α} :
    (Prog.call g xs k).Replays tr a ↔
      ∃ c : CallRec, ∃ tr', g = c.fn ∧ xs = c.args ∧ tr = c :: tr' ∧ (k c.res).Replays tr' a := by
  constructor
  · intro h
    cases h with
    | call cb cg ps body _ res h' => exact ⟨⟨cb, cg, ps, body, xs, res⟩, _, rfl, rfl, rfl, h'⟩
  · rintro ⟨⟨cb, cg, ps, body, args, res⟩, tr', rfl, rfl, rfl, h⟩
    exact .call _ _ _ _ _ _ h

/-- One call per element with the arguments `A` gives it, whose answer `k` reads as `emb` of what
it hands back: the calls of a mapping-shaped run, in order. -/
public theorem replaysEach_call {α β : Type} {cb : Bindings} {cg : Globals} {ps : Context}
    {body : Expression} {A : α → List Value} {k : Value → Prog β} {emb : β → Value}
    (hk : ∀ w tr b, (k w).Replays tr b ↔ tr = [] ∧ w = emb b) :
    ∀ {xs : List α} {tr : List CallRec} {ys : List β},
      ReplaysEach (fun x => Prog.call (.closure cb cg ps body) (A x) k) xs tr ys ↔
        xs.length = ys.length ∧ tr = (xs.zip ys).map fun p => ⟨cb, cg, ps, body, A p.1, emb p.2⟩
  | [], tr, ys => by
    constructor
    · rintro ⟨⟩; simp
    · rintro ⟨hlen, rfl⟩
      obtain rfl : ys = [] := List.eq_nil_of_length_eq_zero hlen.symm
      exact .nil
  | x :: xs, tr, ys => by
    constructor
    · intro h
      cases h with
      | cons hx hrest =>
        cases hx with
        | call _ _ _ _ _ res hk' =>
          obtain ⟨rfl, rfl⟩ := (hk _ _ _).mp hk'
          obtain ⟨hlen, rfl⟩ := (replaysEach_call hk).mp hrest
          simp [hlen]
    · rintro ⟨hlen, rfl⟩
      cases ys with
      | nil => simp at hlen
      | cons y ys =>
        simp only [List.zip_cons_cons, List.map_cons]
        exact .cons (t := [_]) (.call _ _ _ _ _ _ ((hk _ _ _).mpr ⟨rfl, rfl⟩))
          ((replaysEach_call hk).mpr ⟨by simpa using hlen, rfl⟩)

public theorem replaysEach_callBool {cb : Bindings} {cg : Globals} {ps : Context}
    {body : Expression} {xs : List Value} {tr : List CallRec} {bs : List Bool} :
    ReplaysEach (fun x => callBool (.closure cb cg ps body) [x]) xs tr bs ↔
      xs.length = bs.length ∧ tr = (xs.zip bs).map fun p => ⟨cb, cg, ps, body, [p.1], .bool p.2⟩ :=
  replaysEach_call (A := fun x => [x]) (emb := Value.bool) fun w tr b => by
    cases w <;> simp [eq_comm]

public theorem replaysEach_callList {cb : Bindings} {cg : Globals} {ps : Context}
    {body : Expression} {xs : List Value} {tr : List CallRec} {yss : List (List Value)} :
    ReplaysEach (fun x => callList (.closure cb cg ps body) [x]) xs tr yss ↔
      xs.length = yss.length ∧ tr = (xs.zip yss).map fun p => ⟨cb, cg, ps, body, [p.1], .list p.2⟩ :=
  replaysEach_call (A := fun x => [x]) (emb := Value.list) fun w tr b => by
    cases w <;> simp [eq_comm]

/-- A mapping over bindings: one call per binding, with the key and the value. -/
public theorem replaysEach_callFn₂ {cb : Bindings} {cg : Globals} {ps : Context}
    {body : Expression} {kvs : List (Value × Value)} {tr : List CallRec} {ws : List Value} :
    ReplaysEach (fun (p : Value × Value) => callFn (.closure cb cg ps body) [p.1, p.2]) kvs tr ws ↔
      kvs.length = ws.length ∧
        tr = (kvs.zip ws).map fun q => ⟨cb, cg, ps, body, [q.1.1, q.1.2], q.2⟩ :=
  replaysEach_call (A := fun (p : Value × Value) => [p.1, p.2]) (k := Prog.ret) (emb := id)
    fun w tr b => by simp [eq_comm]

end Prog

namespace Builtin

public theorem replays_reverseImpl {ws : List Value} {tr : List CallRec} {v : Value} :
    (reverseImpl ws).Replays tr v ↔ ∃ vs, ws = [.list vs] ∧ tr = [] ∧ v = .list vs.reverse := by
  constructor
  · intro h
    unfold reverseImpl at h
    split at h
    · cases h; exact ⟨_, rfl, rfl, rfl⟩
    · cases h
  · rintro ⟨vs, rfl, rfl, rfl⟩
    exact .ret _

public theorem replays_lengthImpl {ws : List Value} {tr : List CallRec} {v : Value} :
    (lengthImpl ws).Replays tr v ↔
      ∃ vs, ws = [.list vs] ∧ tr = [] ∧ v = .int (vs.length : Int) := by
  constructor
  · intro h
    unfold lengthImpl at h
    split at h
    · cases h; exact ⟨_, rfl, rfl, rfl⟩
    · cases h
  · rintro ⟨vs, rfl, rfl, rfl⟩
    exact .ret _

public theorem replays_mapImpl {ws : List Value} {tr : List CallRec} {v : Value} :
    (mapImpl ws).Replays tr v ↔
      ∃ vs vs' cb cg ps body, ws = [.list vs, .closure cb cg ps body] ∧
        vs.length = vs'.length ∧
        tr = (vs.zip vs').map (fun p => ⟨cb, cg, ps, body, [p.1], p.2⟩) ∧ v = .list vs' := by
  constructor
  · intro h
    unfold mapImpl at h
    split at h
    · next vs cb cg ps body =>
      simp only [Prog.bind_eq, Prog.pure_eq] at h
      obtain ⟨t₁, t₂, vs', rfl, h₁, h₂⟩ := Prog.Replays.of_bind h
      cases h₂
      obtain ⟨hlen, rfl⟩ := Prog.replaysEach_callFn.mp (Prog.replays_mapM.mp h₁)
      exact ⟨vs, vs', cb, cg, ps, body, rfl, hlen, by simp, rfl⟩
    · cases h
  · rintro ⟨vs, vs', cb, cg, ps, body, rfl, hlen, rfl, rfl⟩
    simp only [mapImpl, Prog.bind_eq, Prog.pure_eq]
    simpa using Prog.Replays.bind (f := fun ws => Prog.ret (Value.list ws))
      (Prog.replays_mapM.mpr (Prog.replaysEach_callFn.mpr ⟨hlen, rfl⟩)) (.ret _)

/-- A sort by a comparison that answered: the list, the closure, and for every pair of positions a
call it made there, whose answer is what the table holds. -/
public theorem replays_sortByImpl {ws : List Value} {tr : List CallRec} {v : Value}
    (h : (sortByImpl ws).Replays tr v) :
    ∃ vs cb cg ps body rows, ws = [.list vs, .closure cb cg ps body] ∧
      v = .list (Value.sortWithTable rows vs) ∧
      ∀ i j (hi : i < vs.length) (hj : j < vs.length), ∃ c ∈ tr,
        c.fn = .closure cb cg ps body ∧ c.args = [vs[i], vs[j]] ∧
          c.res = .bool (Value.tableAt rows i j) := by
  unfold sortByImpl at h
  split at h
  · next vs cb cg ps body =>
    simp only [Prog.bind_eq, Prog.pure_eq] at h
    obtain ⟨t₁, t₂, rows, rfl, h₁, h₂⟩ := Prog.Replays.of_bind h
    cases h₂
    refine ⟨vs, cb, cg, ps, body, rows, rfl, rfl, fun i j hi hj => ?_⟩
    obtain ⟨row, t, hrow, hsub, hr⟩ :=
      (Prog.replays_mapM.mp h₁).getElem? (List.getElem?_eq_getElem hi)
    obtain ⟨b, t', hb, hsub', hr'⟩ :=
      (Prog.replays_mapM.mp hr).getElem? (List.getElem?_eq_getElem hj)
    obtain ⟨c, hf, hargs, hres, rfl⟩ := Prog.replays_callBool.mp hr'
    refine ⟨c, by simpa using hsub c (hsub' c (by simp)), hf.symm, hargs.symm, ?_⟩
    simp [hres, Value.tableAt, hrow, hb]
  · cases h

public theorem replays_sortByImpl_of {vs : List Value} {cb : Bindings} {cg : Globals}
    {ps : Context} {body : Expression} (cmp : Value → Value → Bool) :
    (sortByImpl [.list vs, .closure cb cg ps body]).Replays
      (vs.flatMap fun a => vs.map fun b => ⟨cb, cg, ps, body, [a, b], .bool (cmp a b)⟩)
      (.list (Value.sortWith cmp vs)) := by
  simp only [sortByImpl, Prog.bind_eq, Prog.pure_eq]
  have hrows := Prog.replays_mapM.mpr (Prog.ReplaysEach.of_forall
    (g := fun a => vs.mapM fun b => Prog.callBool (.closure cb cg ps body) [a, b])
    (T := fun a => vs.map fun b => ⟨cb, cg, ps, body, [a, b], .bool (cmp a b)⟩)
    (Y := fun a => vs.map fun b => cmp a b) (l := vs) fun a _ => by
      have := Prog.replays_mapM.mpr (Prog.ReplaysEach.of_forall
        (g := fun b => Prog.callBool (.closure cb cg ps body) [a, b])
        (T := fun b => [⟨cb, cg, ps, body, [a, b], .bool (cmp a b)⟩])
        (Y := fun b => cmp a b) (l := vs) fun b _ =>
          Prog.replays_callBool.mpr ⟨_, rfl, rfl, rfl, rfl⟩)
      have e : ∀ l : List Value, (l.flatMap fun b =>
          [(⟨cb, cg, ps, body, [a, b], .bool (cmp a b)⟩ : CallRec)]) =
          l.map fun b => ⟨cb, cg, ps, body, [a, b], .bool (cmp a b)⟩ := by
        intro l; induction l <;> simp_all
      simpa [e] using this)
  have heq : Value.sortWithTable (vs.map fun a => vs.map fun b => cmp a b) vs =
      Value.sortWith cmp vs :=
    Value.sortWithTable_eq fun i j hi hj => by simp [Value.tableAt, hi, hj]
  have := Prog.Replays.bind (f := fun rows => Prog.ret (Value.list (Value.sortWithTable rows vs)))
    hrows (.ret _)
  simpa [heq] using this

/-! The builtins that make no call: a replay is the operands of the right shapes and the answer. -/

public theorem replays_listIndexImpl {ws : List Value} {tr : List CallRec} {v : Value} :
    (listIndexImpl ws).Replays tr v ↔
      ∃ vs n, ws = [.list vs, .int n] ∧ tr = [] ∧ v = .option (Value.index? vs n) := by
  constructor
  · intro h
    unfold listIndexImpl at h
    split at h
    · cases h; exact ⟨_, _, rfl, rfl, rfl⟩
    · cases h
  · rintro ⟨vs, n, rfl, rfl, rfl⟩
    exact .ret _

public theorem replays_arrayIndexImpl {ws : List Value} {tr : List CallRec} {v : Value} :
    (arrayIndexImpl ws).Replays tr v ↔
      ∃ vs n, ws = [.array vs, .int n] ∧ tr = [] ∧ v = .option (Value.arrayIndex? vs n) := by
  constructor
  · intro h
    unfold arrayIndexImpl at h
    split at h
    · cases h; exact ⟨_, _, rfl, rfl, rfl⟩
    · cases h
  · rintro ⟨vs, n, rfl, rfl, rfl⟩
    exact .ret _

public theorem replays_arrayToListImpl {ws : List Value} {tr : List CallRec} {v : Value} :
    (arrayToListImpl ws).Replays tr v ↔ ∃ vs, ws = [.array vs] ∧ tr = [] ∧ v = .list vs.toList := by
  constructor
  · intro h
    unfold arrayToListImpl at h
    split at h
    · cases h; exact ⟨_, rfl, rfl, rfl⟩
    · cases h
  · rintro ⟨vs, rfl, rfl, rfl⟩
    exact .ret _

public theorem replays_arrayFromListImpl {ws : List Value} {tr : List CallRec} {v : Value} :
    (arrayFromListImpl ws).Replays tr v ↔ ∃ vs, ws = [.list vs] ∧ tr = [] ∧ v = .array vs.toArray := by
  constructor
  · intro h
    unfold arrayFromListImpl at h
    split at h
    · cases h; exact ⟨_, rfl, rfl, rfl⟩
    · cases h
  · rintro ⟨vs, rfl, rfl, rfl⟩
    exact .ret _

public theorem replays_hashmapEmptyImpl {ws : List Value} {tr : List CallRec} {v : Value} :
    (hashmapEmptyImpl ws).Replays tr v ↔ ws = [] ∧ tr = [] ∧ v = .hashmap [] := by
  constructor
  · intro h
    unfold hashmapEmptyImpl at h
    split at h
    · cases h; exact ⟨rfl, rfl, rfl⟩
    · cases h
  · rintro ⟨rfl, rfl, rfl⟩
    exact .ret _

public theorem replays_hashmapToListImpl {ws : List Value} {tr : List CallRec} {v : Value} :
    (hashmapToListImpl ws).Replays tr v ↔
      ∃ kvs, ws = [.hashmap kvs] ∧ tr = [] ∧ v = .list (kvs.map fun p => .tuple [p.1, p.2]) := by
  constructor
  · intro h
    unfold hashmapToListImpl at h
    split at h
    · cases h; exact ⟨_, rfl, rfl, rfl⟩
    · cases h
  · rintro ⟨kvs, rfl, rfl, rfl⟩
    exact .ret _

public theorem replays_stringLengthImpl {ws : List Value} {tr : List CallRec} {v : Value} :
    (stringLengthImpl ws).Replays tr v ↔
      ∃ s : String, ws = [.string s] ∧ tr = [] ∧ v = .int (s.length : Int) := by
  constructor
  · intro h
    unfold stringLengthImpl at h
    split at h
    · cases h; exact ⟨_, rfl, rfl, rfl⟩
    · cases h
  · rintro ⟨s, rfl, rfl, rfl⟩
    exact .ret _

public theorem replays_filePathFileNameImpl {ws : List Value} {tr : List CallRec} {v : Value} :
    (filePathFileNameImpl ws).Replays tr v ↔
      ∃ s : String, ws = [.string s] ∧ tr = [] ∧ v = .option (s.posixFileName.map .string) := by
  constructor
  · intro h
    unfold filePathFileNameImpl at h
    split at h
    · cases h; exact ⟨_, rfl, rfl, rfl⟩
    · cases h
  · rintro ⟨s, rfl, rfl, rfl⟩
    exact .ret _

public theorem replays_intMinImpl {ws : List Value} {tr : List CallRec} {v : Value} :
    (intMinImpl ws).Replays tr v ↔
      ∃ a b : Int, ws = [.int a, .int b] ∧ tr = [] ∧ v = .int (Min.min a b) := by
  constructor
  · intro h
    unfold intMinImpl at h
    split at h
    · cases h; exact ⟨_, _, rfl, rfl, rfl⟩
    · cases h
  · rintro ⟨a, b, rfl, rfl, rfl⟩
    exact .ret _

public theorem replays_intMaxImpl {ws : List Value} {tr : List CallRec} {v : Value} :
    (intMaxImpl ws).Replays tr v ↔
      ∃ a b : Int, ws = [.int a, .int b] ∧ tr = [] ∧ v = .int (Max.max a b) := by
  constructor
  · intro h
    unfold intMaxImpl at h
    split at h
    · cases h; exact ⟨_, _, rfl, rfl, rfl⟩
    · cases h
  · rintro ⟨a, b, rfl, rfl, rfl⟩
    exact .ret _

public theorem replays_hashmapPutImpl {ws : List Value} {tr : List CallRec} {v : Value} :
    (hashmapPutImpl ws).Replays tr v ↔
      ∃ kvs k x kvs', ws = [.hashmap kvs, k, x] ∧ KeyValues.erase? kvs k = some kvs' ∧ tr = [] ∧
        v = .hashmap ((k, x) :: kvs') := by
  constructor
  · intro h
    unfold hashmapPutImpl at h
    split at h
    · split at h
      · next he => cases h; exact ⟨_, _, _, _, rfl, he, rfl, rfl⟩
      · cases h
    · cases h
  · rintro ⟨kvs, k, x, kvs', rfl, he, rfl, rfl⟩
    simp only [hashmapPutImpl, he]
    exact .ret _

public theorem replays_hashmapGetImpl {ws : List Value} {tr : List CallRec} {v : Value} :
    (hashmapGetImpl ws).Replays tr v ↔
      ∃ kvs k o, ws = [.hashmap kvs, k] ∧ KeyValues.lookup? kvs k = some o ∧ tr = [] ∧
        v = .option o := by
  constructor
  · intro h
    unfold hashmapGetImpl at h
    split at h
    · split at h
      · next hl => cases h; exact ⟨_, _, _, rfl, hl, rfl, rfl⟩
      · cases h
    · cases h
  · rintro ⟨kvs, k, o, rfl, hl, rfl, rfl⟩
    simp only [hashmapGetImpl, hl]
    exact .ret _

/-! The builtins that call a function they are handed: a replay is the operands, the calls in the
order they were made, and the answer. -/

public theorem replays_filterImpl {ws : List Value} {tr : List CallRec} {v : Value} :
    (filterImpl ws).Replays tr v ↔
      ∃ vs bs cb cg ps body, ws = [.list vs, .closure cb cg ps body] ∧ vs.length = bs.length ∧
        tr = (vs.zip bs).map (fun p => ⟨cb, cg, ps, body, [p.1], .bool p.2⟩) ∧
        v = .list (((vs.zip bs).filter (·.2)).map (·.1)) := by
  constructor
  · intro h
    unfold filterImpl at h
    split at h
    · next vs cb cg ps body =>
      simp only [Prog.bind_eq, Prog.pure_eq] at h
      obtain ⟨t₁, t₂, bs, rfl, h₁, h₂⟩ := Prog.Replays.of_bind h
      cases h₂
      obtain ⟨hlen, rfl⟩ := Prog.replaysEach_callBool.mp (Prog.replays_mapM.mp h₁)
      exact ⟨vs, bs, cb, cg, ps, body, rfl, hlen, by simp, rfl⟩
    · cases h
  · rintro ⟨vs, bs, cb, cg, ps, body, rfl, hlen, rfl, rfl⟩
    simp only [filterImpl, Prog.bind_eq, Prog.pure_eq]
    simpa using Prog.Replays.bind
      (f := fun bs => Prog.ret (Value.list (((vs.zip bs).filter (·.2)).map (·.1))))
      (Prog.replays_mapM.mpr (Prog.replaysEach_callBool.mpr ⟨hlen, rfl⟩)) (.ret _)

public theorem replays_flatMapImpl {ws : List Value} {tr : List CallRec} {v : Value} :
    (flatMapImpl ws).Replays tr v ↔
      ∃ vs vss cb cg ps body, ws = [.list vs, .closure cb cg ps body] ∧ vs.length = vss.length ∧
        tr = (vs.zip vss).map (fun p => ⟨cb, cg, ps, body, [p.1], .list p.2⟩) ∧
        v = .list vss.flatten := by
  constructor
  · intro h
    unfold flatMapImpl at h
    split at h
    · next vs cb cg ps body =>
      simp only [Prog.bind_eq, Prog.pure_eq] at h
      obtain ⟨t₁, t₂, vss, rfl, h₁, h₂⟩ := Prog.Replays.of_bind h
      cases h₂
      obtain ⟨hlen, rfl⟩ := Prog.replaysEach_callList.mp (Prog.replays_mapM.mp h₁)
      exact ⟨vs, vss, cb, cg, ps, body, rfl, hlen, by simp, rfl⟩
    · cases h
  · rintro ⟨vs, vss, cb, cg, ps, body, rfl, hlen, rfl, rfl⟩
    simp only [flatMapImpl, Prog.bind_eq, Prog.pure_eq]
    simpa using Prog.Replays.bind (f := fun vss => Prog.ret (Value.list vss.flatten))
      (Prog.replays_mapM.mpr (Prog.replaysEach_callList.mpr ⟨hlen, rfl⟩)) (.ret _)

public theorem replays_sortOnImpl {ws : List Value} {tr : List CallRec} {v : Value} :
    (sortOnImpl ws).Replays tr v ↔
      ∃ vs ks cb cg ps body, ws = [.list vs, .closure cb cg ps body] ∧ vs.length = ks.length ∧
        tr = (vs.zip ks).map (fun p => ⟨cb, cg, ps, body, [p.1], p.2⟩) ∧
        (∀ k ∈ ks, ∀ k' ∈ ks, (Value.cmp? k k').isSome) ∧
        v = .list ((Value.sortByKey (vs.zip ks)).map Prod.fst) := by
  constructor
  · intro h
    unfold sortOnImpl at h
    split at h
    · next vs cb cg ps body =>
      simp only [Prog.bind_eq, Prog.pure_eq] at h
      obtain ⟨t₁, t₂, ks, rfl, h₁, h₂⟩ := Prog.Replays.of_bind h
      split at h₂
      · next hall =>
        cases h₂
        obtain ⟨hlen, rfl⟩ := Prog.replaysEach_callFn.mp (Prog.replays_mapM.mp h₁)
        refine ⟨vs, ks, cb, cg, ps, body, rfl, hlen, by simp, ?_, rfl⟩
        simpa using hall
      · cases h₂
    · cases h
  · rintro ⟨vs, ks, cb, cg, ps, body, rfl, hlen, rfl, hcmp, rfl⟩
    simp only [sortOnImpl, Prog.bind_eq, Prog.pure_eq]
    have hall : (ks.all fun k => ks.all fun k' => (Value.cmp? k k').isSome) = true := by
      simpa using hcmp
    have := Prog.Replays.bind (p := vs.mapM fun v => Prog.callFn (.closure cb cg ps body) [v])
      (f := fun ks => if (ks.all fun k => ks.all fun k' => (Value.cmp? k k').isSome) = true then
        Prog.ret (Value.list ((Value.sortByKey (vs.zip ks)).map Prod.fst)) else Prog.stuck)
      (Prog.replays_mapM.mpr (Prog.replaysEach_callFn.mpr ⟨hlen, rfl⟩))
      (by simp only [hall, ↓reduceIte]; exact .ret _)
    simpa using this

public theorem replays_hashmapMapImpl {ws : List Value} {tr : List CallRec} {v : Value} :
    (hashmapMapImpl ws).Replays tr v ↔
      ∃ kvs ws' cb cg ps body, ws = [.hashmap kvs, .closure cb cg ps body] ∧
        kvs.length = ws'.length ∧
        tr = (kvs.zip ws').map (fun q => ⟨cb, cg, ps, body, [q.1.1, q.1.2], q.2⟩) ∧
        v = .hashmap ((kvs.zip ws').map fun q => (q.1.1, q.2)) := by
  constructor
  · intro h
    unfold hashmapMapImpl at h
    split at h
    · next kvs cb cg ps body =>
      simp only [Prog.bind_eq, Prog.pure_eq] at h
      obtain ⟨t₁, t₂, ws', rfl, h₁, h₂⟩ := Prog.Replays.of_bind h
      cases h₂
      obtain ⟨hlen, rfl⟩ := Prog.replaysEach_callFn₂.mp (Prog.replays_mapM.mp h₁)
      exact ⟨kvs, ws', cb, cg, ps, body, rfl, hlen, by simp, rfl⟩
    · cases h
  · rintro ⟨kvs, ws', cb, cg, ps, body, rfl, hlen, rfl, rfl⟩
    simp only [hashmapMapImpl, Prog.bind_eq, Prog.pure_eq]
    simpa using Prog.Replays.bind
      (f := fun ws' => Prog.ret (Value.hashmap ((kvs.zip ws').map fun q => (q.1.1, q.2))))
      (Prog.replays_mapM.mpr (Prog.replaysEach_callFn₂.mpr ⟨hlen, rfl⟩)) (.ret _)

/-- A fold's calls are its steps: the accumulator so far and the element, answered by the next
accumulator. -/
public theorem replays_foldlProg {cb : Bindings} {cg : Globals} {ps : Context} {body : Expression} :
    ∀ {a : Value} {vs : List Value} {tr : List CallRec} {v : Value},
      (foldlProg (.closure cb cg ps body) a vs).Replays tr v ↔
        ∃ accs, vs.length = accs.length ∧
          tr = (List.foldSteps a vs accs).map (fun p => ⟨cb, cg, ps, body, [p.1.1, p.1.2], p.2⟩) ∧
          v = accs.getLastD a
  | a, [], tr, v => by
    simp only [foldlProg, Prog.replays_ret_iff]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨[], rfl, by simp, rfl⟩
    · rintro ⟨accs, hlen, rfl, rfl⟩
      obtain rfl : accs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen.symm)
      simp
  | a, x :: vs, tr, v => by
    simp only [foldlProg, Prog.replays_call_iff]
    constructor
    · rintro ⟨c, tr', hf, hargs, rfl, h⟩
      obtain ⟨accs, hlen, rfl, rfl⟩ := replays_foldlProg.mp h
      obtain ⟨cb', cg', ps', body', args, res⟩ := c
      simp only [CallRec.fn, Value.closure.injEq] at hf
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hf
      simp only at hargs
      subst hargs
      exact ⟨res :: accs, by simp [hlen], by simp, by rw [List.getLastD_cons]⟩
    · rintro ⟨accs, hlen, rfl, rfl⟩
      cases accs with
      | nil => simp at hlen
      | cons b accs =>
        refine ⟨⟨cb, cg, ps, body, [a, x], b⟩,
          (List.foldSteps b vs accs).map (fun p => ⟨cb, cg, ps, body, [p.1.1, p.1.2], p.2⟩), rfl,
          rfl, by simp, ?_⟩
        rw [List.getLastD_cons]
        exact replays_foldlProg.mpr ⟨accs, by simpa using hlen, rfl, rfl⟩

public theorem replays_foldlImpl {ws : List Value} {tr : List CallRec} {v : Value} :
    (foldlImpl ws).Replays tr v ↔
      ∃ vs a accs cb cg ps body, ws = [.list vs, a, .closure cb cg ps body] ∧
        vs.length = accs.length ∧
        tr = (List.foldSteps a vs accs).map (fun p => ⟨cb, cg, ps, body, [p.1.1, p.1.2], p.2⟩) ∧
        v = accs.getLastD a := by
  constructor
  · intro h
    unfold foldlImpl at h
    split at h
    · next vs a cb cg ps body =>
      obtain ⟨accs, hlen, rfl, rfl⟩ := replays_foldlProg.mp h
      exact ⟨vs, a, accs, cb, cg, ps, body, rfl, hlen, rfl, rfl⟩
    · cases h
  · rintro ⟨vs, a, accs, cb, cg, ps, body, rfl, hlen, rfl, rfl⟩
    exact replays_foldlProg.mpr ⟨accs, hlen, rfl, rfl⟩

/-- A search's calls: every element before the first it accepted turned down, and that one accepted;
or, where it accepted none, every element turned down. -/
public theorem replays_findIdx {cb : Bindings} {cg : Globals} {ps : Context} {body : Expression} :
    ∀ {vs : List Value} {tr : List CallRec} {r : Option Nat},
      (findIdx (.closure cb cg ps body) vs).Replays tr r →
        (∃ pre w post, vs = pre ++ w :: post ∧ r = some pre.length ∧
          tr = pre.map (fun u => ⟨cb, cg, ps, body, [u], .bool false⟩) ++
            [⟨cb, cg, ps, body, [w], .bool true⟩]) ∨
        (r = none ∧ tr = vs.map fun u => ⟨cb, cg, ps, body, [u], .bool false⟩)
  | [], tr, r, h => by
    simp only [findIdx, Prog.replays_ret_iff] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .inr ⟨rfl, rfl⟩
  | x :: vs, tr, r, h => by
    simp only [findIdx, Prog.replays_call_iff] at h
    obtain ⟨⟨cb', cg', ps', body', args, res⟩, tr', hf, hargs, rfl, h⟩ := h
    simp only [CallRec.fn, Value.closure.injEq] at hf
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hf
    simp only at hargs h
    subst hargs
    cases res with
    | bool b =>
      cases b with
      | true =>
        simp only [Prog.replays_ret_iff] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .inl ⟨[], x, vs, rfl, rfl, rfl⟩
      | false =>
        obtain ⟨t₁, t₂, a, rfl, h₁, h₂⟩ := Prog.Replays.of_bind h
        simp only [Prog.replays_ret_iff] at h₂
        obtain ⟨rfl, rfl⟩ := h₂
        rcases replays_findIdx h₁ with ⟨pre, w, post, rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inl ⟨x :: pre, w, post, rfl, by simp, by simp⟩
        · exact .inr ⟨rfl, by simp⟩
    | _ => simp at h

public theorem replays_findIdx_found {cb : Bindings} {cg : Globals} {ps : Context}
    {body : Expression} {w : Value} {post : List Value} :
    ∀ {pre : List Value},
      (findIdx (.closure cb cg ps body) (pre ++ w :: post)).Replays
        (pre.map (fun u => ⟨cb, cg, ps, body, [u], .bool false⟩) ++
          [⟨cb, cg, ps, body, [w], .bool true⟩]) (some pre.length)
  | [] => .call _ _ _ _ _ _ (.ret _)
  | u :: pre => by
    simp only [List.cons_append, findIdx, List.map_cons]
    exact .call _ _ _ _ _ _ (by
      have := Prog.Replays.bind (f := fun r => Prog.ret (r.map (· + 1)))
        (replays_findIdx_found (cb := cb) (cg := cg) (ps := ps) (body := body) (w := w)
          (post := post) (pre := pre)) (.ret _)
      simp only [List.append_nil] at this
      exact this)

public theorem replays_findIdx_none {cb : Bindings} {cg : Globals} {ps : Context}
    {body : Expression} :
    ∀ {vs : List Value},
      (findIdx (.closure cb cg ps body) vs).Replays
        (vs.map fun u => ⟨cb, cg, ps, body, [u], .bool false⟩) none
  | [] => .ret _
  | u :: vs => .call _ _ _ _ _ _ (by
      have := Prog.Replays.bind (f := fun r => Prog.ret (r.map (· + 1)))
        (replays_findIdx_none (cb := cb) (cg := cg) (ps := ps) (body := body) (vs := vs))
        (.ret _)
      simp only [List.append_nil] at this
      exact this)

public theorem replays_findIndexImpl {ws : List Value} {tr : List CallRec} {v : Value} :
    (findIndexImpl ws).Replays tr v ↔
      ∃ vs cb cg ps body r, ws = [.list vs, .closure cb cg ps body] ∧
        (findIdx (.closure cb cg ps body) vs).Replays tr r ∧
        v = .option (r.map fun i => .int (i : Int)) := by
  constructor
  · intro h
    unfold findIndexImpl at h
    split at h
    · next vs cb cg ps body =>
      simp only [Prog.bind_eq, Prog.pure_eq] at h
      obtain ⟨t₁, t₂, r, rfl, h₁, h₂⟩ := Prog.Replays.of_bind h
      cases h₂
      exact ⟨vs, cb, cg, ps, body, r, rfl, by simpa using h₁, rfl⟩
    · cases h
  · rintro ⟨vs, cb, cg, ps, body, r, rfl, h, rfl⟩
    simp only [findIndexImpl, Prog.bind_eq, Prog.pure_eq]
    simpa using Prog.Replays.bind (f := fun r => Prog.ret (Value.option (r.map fun i => .int (i : Int))))
      h (.ret _)

end Builtin

/-- A table whose answers depend only on the values at the two positions is a comparison of those
values. -/
public theorem Value.exists_cmp_of_table {vs : List Value} {T : Nat → Nat → Bool}
    (h : ∀ i j i' j' (hi : i < vs.length) (hj : j < vs.length) (hi' : i' < vs.length)
      (hj' : j' < vs.length), vs[i] = vs[i'] → vs[j] = vs[j'] → T i j = T i' j') :
    ∃ cmp : Value → Value → Bool,
      ∀ i j (hi : i < vs.length) (hj : j < vs.length), T i j = cmp vs[i] vs[j] := by
  classical
  refine ⟨fun a b =>
    if hab : (∃ i, ∃ hi : i < vs.length, vs[i] = a) ∧ (∃ j, ∃ hj : j < vs.length, vs[j] = b) then
      T hab.1.choose hab.2.choose
    else false, fun i j hi hj => ?_⟩
  show T i j = if _ : _ then _ else _
  split
  · next hab =>
    obtain ⟨hi', hvi⟩ := hab.1.choose_spec
    obtain ⟨hj', hvj⟩ := hab.2.choose_spec
    exact h _ _ _ _ hi hj hi' hj' hvi.symm hvj.symm
  · next hn => exact absurd ⟨⟨i, hi, rfl⟩, ⟨j, hj, rfl⟩⟩ hn

namespace Builtin

/-- The spec of each builtin. -/
@[expose] public def spec : Builtin → PrimSpec
  | .listReverse => {
      Builtin.sig .listReverse with
      impl := reverseImpl
      safe := reverseImpl_safe
      shape := fun _ _ _ _ h hs => by
        obtain ⟨_, rfl, rfl, rfl⟩ := replays_reverseImpl.mp h
        simp_all [Builtin.sig, PTy.shape?, Value.shape] }
  | .listLength => {
      Builtin.sig .listLength with
      impl := lengthImpl
      safe := lengthImpl_safe
      shape := fun _ _ _ _ h hs => by
        obtain ⟨_, rfl, rfl, rfl⟩ := replays_lengthImpl.mp h
        simp_all [Builtin.sig, PTy.shape?, Value.shape] }
  | .listMap => {
      Builtin.sig .listMap with
      impl := mapImpl
      safe := mapImpl_safe
      shape := fun _ _ _ _ h hs => by
        obtain ⟨_, _, _, _, _, _, rfl, -, rfl, rfl⟩ := replays_mapImpl.mp h
        simp_all [Builtin.sig, PTy.shape?, Value.shape] }
  | .listSortBy => {
      Builtin.sig .listSortBy with
      impl := sortByImpl
      safe := sortByImpl_safe
      shape := fun _ _ _ _ h hs => by
        obtain ⟨_, _, _, _, _, _, rfl, rfl, -⟩ := replays_sortByImpl h
        simp_all [Builtin.sig, PTy.shape?, Value.shape] }
  | .listFilter => {
      Builtin.sig .listFilter with
      impl := filterImpl
      safe := filterImpl_safe
      shape := fun _ _ _ _ h hs => by
        obtain ⟨_, _, _, _, _, _, rfl, -, rfl, rfl⟩ := replays_filterImpl.mp h
        simp_all [Builtin.sig, PTy.shape?, Value.shape] }
  | .listFlatMap => {
      Builtin.sig .listFlatMap with
      impl := flatMapImpl
      safe := flatMapImpl_safe
      shape := fun _ _ _ _ h hs => by
        obtain ⟨_, _, _, _, _, _, rfl, -, rfl, rfl⟩ := replays_flatMapImpl.mp h
        simp_all [Builtin.sig, PTy.shape?, Value.shape] }
  | .listFindIndex => {
      Builtin.sig .listFindIndex with
      impl := findIndexImpl
      safe := findIndexImpl_safe
      shape := fun _ _ _ _ h hs => by
        obtain ⟨_, _, _, _, _, _, rfl, -, rfl⟩ := replays_findIndexImpl.mp h
        simp_all [Builtin.sig, PTy.shape?, Value.shape] }
  | .listSortOn => {
      Builtin.sig .listSortOn with
      impl := sortOnImpl
      safe := sortOnImpl_safe
      shape := fun _ _ _ _ h hs => by
        obtain ⟨_, _, _, _, _, _, rfl, -, rfl, -, rfl⟩ := replays_sortOnImpl.mp h
        simp_all [Builtin.sig, PTy.shape?, Value.shape] }
  | .listFoldl => {
      Builtin.sig .listFoldl with
      impl := foldlImpl
      safe := foldlImpl_safe
      shape := fun _ _ _ _ _ hs => by simp [Builtin.sig, PTy.shape?] at hs }
  | .listIndex => {
      Builtin.sig .listIndex with
      impl := listIndexImpl
      safe := listIndexImpl_safe
      shape := fun _ _ _ _ h hs => by
        obtain ⟨_, _, rfl, rfl, rfl⟩ := replays_listIndexImpl.mp h
        simp_all [Builtin.sig, PTy.shape?, Value.shape] }
  | .arrayIndex => {
      Builtin.sig .arrayIndex with
      impl := arrayIndexImpl
      safe := arrayIndexImpl_safe
      shape := fun _ _ _ _ h hs => by
        obtain ⟨_, _, rfl, rfl, rfl⟩ := replays_arrayIndexImpl.mp h
        simp_all [Builtin.sig, PTy.shape?, Value.shape] }
  | .arrayToList => {
      Builtin.sig .arrayToList with
      impl := arrayToListImpl
      safe := arrayToListImpl_safe
      shape := fun _ _ _ _ h hs => by
        obtain ⟨_, rfl, rfl, rfl⟩ := replays_arrayToListImpl.mp h
        simp_all [Builtin.sig, PTy.shape?, Value.shape] }
  | .arrayFromList => {
      Builtin.sig .arrayFromList with
      impl := arrayFromListImpl
      safe := arrayFromListImpl_safe
      shape := fun _ _ _ _ h hs => by
        obtain ⟨_, rfl, rfl, rfl⟩ := replays_arrayFromListImpl.mp h
        simp_all [Builtin.sig, PTy.shape?, Value.shape] }
  | .hashmapEmpty => {
      Builtin.sig .hashmapEmpty with
      impl := hashmapEmptyImpl
      safe := hashmapEmptyImpl_safe
      shape := fun _ _ _ _ h hs => by
        obtain ⟨rfl, rfl, rfl⟩ := replays_hashmapEmptyImpl.mp h
        simp_all [Builtin.sig, PTy.shape?, Value.shape] }
  | .hashmapPut => {
      Builtin.sig .hashmapPut with
      impl := hashmapPutImpl
      safe := hashmapPutImpl_safe
      shape := fun _ _ _ _ h hs => by
        obtain ⟨_, _, _, _, rfl, -, rfl, rfl⟩ := replays_hashmapPutImpl.mp h
        simp_all [Builtin.sig, PTy.shape?, Value.shape] }
  | .hashmapGet => {
      Builtin.sig .hashmapGet with
      impl := hashmapGetImpl
      safe := hashmapGetImpl_safe
      shape := fun _ _ _ _ h hs => by
        obtain ⟨_, _, _, rfl, -, rfl, rfl⟩ := replays_hashmapGetImpl.mp h
        simp_all [Builtin.sig, PTy.shape?, Value.shape] }
  | .hashmapMap => {
      Builtin.sig .hashmapMap with
      impl := hashmapMapImpl
      safe := hashmapMapImpl_safe
      shape := fun _ _ _ _ h hs => by
        obtain ⟨_, _, _, _, _, _, rfl, -, rfl, rfl⟩ := replays_hashmapMapImpl.mp h
        simp_all [Builtin.sig, PTy.shape?, Value.shape] }
  | .hashmapToList => {
      Builtin.sig .hashmapToList with
      impl := hashmapToListImpl
      safe := hashmapToListImpl_safe
      shape := fun _ _ _ _ h hs => by
        obtain ⟨_, rfl, rfl, rfl⟩ := replays_hashmapToListImpl.mp h
        simp_all [Builtin.sig, PTy.shape?, Value.shape] }
  | .stringLength => {
      Builtin.sig .stringLength with
      impl := stringLengthImpl
      safe := stringLengthImpl_safe
      shape := fun _ _ _ _ h hs => by
        obtain ⟨_, rfl, rfl, rfl⟩ := replays_stringLengthImpl.mp h
        simp_all [Builtin.sig, PTy.shape?, Value.shape] }
  | .filePathFileName => {
      Builtin.sig .filePathFileName with
      impl := filePathFileNameImpl
      safe := filePathFileNameImpl_safe
      shape := fun _ _ _ _ h hs => by
        obtain ⟨_, rfl, rfl, rfl⟩ := replays_filePathFileNameImpl.mp h
        simp_all [Builtin.sig, PTy.shape?, Value.shape] }
  | .intMin => {
      Builtin.sig .intMin with
      impl := intMinImpl
      safe := intMinImpl_safe
      shape := fun _ _ _ _ h hs => by
        obtain ⟨_, _, rfl, rfl, rfl⟩ := replays_intMinImpl.mp h
        simp_all [Builtin.sig, PTy.shape?, Value.shape] }
  | .intMax => {
      Builtin.sig .intMax with
      impl := intMaxImpl
      safe := intMaxImpl_safe
      shape := fun _ _ _ _ h hs => by
        obtain ⟨_, _, rfl, rfl, rfl⟩ := replays_intMaxImpl.mp h
        simp_all [Builtin.sig, PTy.shape?, Value.shape] }

@[simp] public theorem spec_toPrimSig (b : Builtin) : b.spec.toPrimSig = b.sig := by
  cases b <;> rfl

end Builtin

/-- The spec a primitive resolves to: a builtin's own, and nothing for an extern yet. -/
@[expose] public def PrimRef.spec? : PrimRef → Option PrimSpec
  | .builtin b => some b.spec
  | .extern _ => none

public theorem PrimRef.sig?_of_spec? {r : PrimRef} {s : PrimSpec} (h : r.spec? = some s) :
    r.sig? = some s.toPrimSig := by
  cases r <;> simp only [PrimRef.spec?, PrimRef.sig?, Option.some.injEq, reduceCtorEq] at h ⊢
  subst h
  simp

/-- A primitive with a spec has a signature, and with no signature it has no spec. -/
public theorem PrimRef.spec?_eq_none {r : PrimRef} (h : r.sig? = none) : r.spec? = none := by
  cases r <;> simp_all [PrimRef.spec?, PrimRef.sig?]
