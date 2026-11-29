module

public import LgtmDeepLean.Lang.Eval

/-! # A concrete interpreter

`Expression.interp` runs an expression the way `Eval` relates it to a value, one case per rule and
with the premises in the rule's order.  It is total: every recursive evaluation spends one unit of
fuel, so the fuel bounds the depth of the evaluation.  `Lang/Interp/Sound.lean` proves that a value
it answers with is one `Eval` relates the expression to. -/

/-- What running an expression came to. -/
public inductive Outcome where
  | value (v : Value)
  /-- No rule of `Eval` applies: a premise's value had the wrong shape, or a partial operation had no
  answer. -/
  | stuck
  /-- An `unreachable` was reached, with its message. -/
  | unreachable (why : String)
  | outOfFuel
  deriving Inhabited

/-! ## Checking a value against a type

`Value.hasTypeB` is what the interpreter checks `ArgsHaveType` premises with.  It is sound
(`Value.hasTypeB_sound`) but not complete for closures: the type of each captured binding is
synthesized by `Value.typeOf?`, which gives up on values with no single type to read off (an empty
list, an empty option, an `except`).  A closure capturing nothing is checked exactly. -/

mutual

/-- Whether `v` has type `t`.  `true` implies `Value.HasType td v t`. -/
@[expose] public def Value.hasTypeB (td : TypeDecls) : Value → Ty → Bool
  | .bool _, .bool => true
  | .int _, .int => true
  | .string _, .string => true
  | .list vs, .list t => Value.hasTypeAllB td vs t
  | .array ⟨vs⟩, .array t => Value.hasTypeAllB td vs t
  | .hashmap kvs, .hashmap kt vt => Value.hasTypeKVB td kvs kt vt
  | .tuple vs, .tuple ts => Value.hasTypeZipB td vs ts
  | .option none, .option _ => true
  | .option (some v), .option t => Value.hasTypeB td v t
  | .except (.ok v), .except _ t => Value.hasTypeB td v t
  | .except (.error v), .except e _ => Value.hasTypeB td v e
  | .closure cb cg ps body, .fn ts r =>
    match Globals.check td cg, Value.typeOfBindings? td cb with
    | .ok (), some cctx =>
      ts == ps.map Prod.snd && body.infer td (ps ++ cctx ++ Globals.types cg) == some r
    | _, _ => false
  | .struct n fvs, .struct m =>
    n == m &&
      match td.ss.lookup n with
      | some sd =>
        (fvs.map Prod.fst).isPerm (sd.fields.map Prod.fst) && Value.hasTypeFieldsB td fvs sd.fields
      | none => false
  | .ind n c vs, .ind m =>
    n == m &&
      match td.is.lookup n with
      | some d =>
        match d.constructors.lookup c with
        | some ts => Value.hasTypeZipB td vs ts
        | none => false
      | none => false
  | _, _ => false

/-- Every element of `vs` has type `t`. -/
@[expose] public def Value.hasTypeAllB (td : TypeDecls) : List Value → Ty → Bool
  | [], _ => true
  | v :: vs, t => Value.hasTypeB td v t && Value.hasTypeAllB td vs t

/-- `vs` and `ts` are the same length and each value has the type at its position. -/
@[expose] public def Value.hasTypeZipB (td : TypeDecls) : List Value → List Ty → Bool
  | [], [] => true
  | v :: vs, t :: ts => Value.hasTypeB td v t && Value.hasTypeZipB td vs ts
  | _, _ => false

/-- Every key has type `kt` and every value type `vt`. -/
@[expose] public def Value.hasTypeKVB (td : TypeDecls) : List (Value × Value) → Ty → Ty → Bool
  | [], _, _ => true
  | (k, v) :: kvs, kt, vt =>
    Value.hasTypeB td k kt && Value.hasTypeB td v vt && Value.hasTypeKVB td kvs kt vt

/-- Every field the declaration lists holds a value of its declared type. -/
@[expose] public def Value.hasTypeFieldsB (td : TypeDecls) :
    List (String × Value) → List (FieldName × Ty) → Bool
  | [], _ => true
  | (f, v) :: fvs, fts =>
    (match fts.lookup f with
      | some t => Value.hasTypeB td v t
      | none => true) && Value.hasTypeFieldsB td fvs fts

/-- A type `v` has, where one can be read off it. -/
@[expose] public def Value.typeOf? (td : TypeDecls) : Value → Option Ty
  | .bool _ => some .bool
  | .int _ => some .int
  | .string _ => some .string
  | .list (v :: vs) =>
    match Value.typeOf? td v with
    | some t => if Value.hasTypeAllB td vs t then some (.list t) else none
    | none => none
  | .array ⟨v :: vs⟩ =>
    match Value.typeOf? td v with
    | some t => if Value.hasTypeAllB td vs t then some (.array t) else none
    | none => none
  | .hashmap ((k, v) :: kvs) =>
    match Value.typeOf? td k, Value.typeOf? td v with
    | some kt, some vt => if Value.hasTypeKVB td kvs kt vt then some (.hashmap kt vt) else none
    | _, _ => none
  | .tuple vs => (Value.typeOfList? td vs).map .tuple
  | .option (some v) => (Value.typeOf? td v).map .option
  | .closure cb cg ps body =>
    match Globals.check td cg, Value.typeOfBindings? td cb with
    | .ok (), some cctx => (body.infer td (ps ++ cctx ++ Globals.types cg)).map (.fn (ps.map Prod.snd))
    | _, _ => none
  | .struct n fvs =>
    match td.ss.lookup n with
    | some sd =>
      if (fvs.map Prod.fst).isPerm (sd.fields.map Prod.fst) && Value.hasTypeFieldsB td fvs sd.fields
      then some (.struct n) else none
    | none => none
  | .ind n c vs =>
    match td.is.lookup n with
    | some d =>
      match d.constructors.lookup c with
      | some ts => if Value.hasTypeZipB td vs ts then some (.ind n) else none
      | none => none
    | none => none
  | _ => none

@[expose] public def Value.typeOfList? (td : TypeDecls) : List Value → Option (List Ty)
  | [] => some []
  | v :: vs =>
    match Value.typeOf? td v, Value.typeOfList? td vs with
    | some t, some ts => some (t :: ts)
    | _, _ => none

/-- A context typing every binding of `cb`, where `Value.typeOf?` answers for each. -/
@[expose] public def Value.typeOfBindings? (td : TypeDecls) : List (String × Value) → Option Context
  | [] => some []
  | (x, v) :: cb =>
    match Value.typeOf? td v, Value.typeOfBindings? td cb with
    | some t, some cctx => some ((x, t) :: cctx)
    | _, _ => none

end

/-- The checker for `ArgsHaveType`. -/
@[expose] public def ArgsHaveType.check (td : TypeDecls) : Context → List Value → Bool
  | [], [] => true
  | (_, t) :: ps, v :: vs => Value.hasTypeB td v t && ArgsHaveType.check td ps vs
  | _, _ => false

/-! ## The interpreter -/

/-- Why an evaluation produced no value. -/
public inductive Interp.Abort where
  | stuck
  | unreachable (why : String)
  | outOfFuel
  deriving Inhabited

public abbrev Interp.M := Except Interp.Abort

namespace Interp

/-- `List.mapM`, written out so that its lemmas are easy to state. -/
@[expose] public def mapM {α β : Type} (f : α → M β) : List α → M (List β)
  | [] => pure []
  | a :: as => do
    let b ← f a
    let bs ← mapM f as
    pure (b :: bs)

/-- Map over the second halves of pairs, handing `f` the whole pair. -/
@[expose] public def mapSnd {α β γ : Type} (f : α × β → M γ) : List (α × β) → M (List (α × γ))
  | [] => pure []
  | p :: ps => do
    let c ← f p
    let cs ← mapSnd f ps
    pure ((p.1, c) :: cs)

@[expose] public def filterM {α : Type} (f : α → M Bool) : List α → M (List α)
  | [] => pure []
  | a :: as => do
    let b ← f a
    let r ← filterM f as
    pure (if b then a :: r else r)

/-- The index of the first element `f` accepts; `f` is not run past it. -/
@[expose] public def findIdxM {α : Type} (f : α → M Bool) : List α → M (Option Nat)
  | [] => pure none
  | a :: as => do
    let b ← f a
    if b then pure (some 0) else do
      let r ← findIdxM f as
      pure (r.map (· + 1))

/-- `List.foldlM`, written out so that its lemmas are easy to state. -/
@[expose] public def foldlM {α β : Type} (f : α → β → M α) : α → List β → M α
  | a, [] => pure a
  | a, x :: xs => do
    let b ← f a x
    foldlM f b xs

/-- Call a closure: check the arguments against its parameters, then run its body with `ev`. -/
@[expose] public def call (ev : Env → Expression → M Value) (td : TypeDecls) (cb : Bindings)
    (cg : Globals) (ps : Context) (body : Expression) (args : List Value) : M Value :=
  if ArgsHaveType.check td ps args then ev (Env.extend ⟨cb, cg⟩ ps args) body else throw .stuck

/-- A call that must answer with a `bool`. -/
@[expose] public def callBool (ev : Env → Expression → M Value) (td : TypeDecls) (cb : Bindings)
    (cg : Globals) (ps : Context) (body : Expression) (args : List Value) : M Bool := do
  let .bool b ← call ev td cb cg ps body args | throw .stuck
  pure b

/-- The `cmp` `EListSortBy` is given: what the comparison answered, read as `false` where it did not
answer (which a successful sort has ruled out on the list's elements). -/
@[expose] public def cmpOf (ev : Env → Expression → M Value) (td : TypeDecls) (cb : Bindings)
    (cg : Globals) (ps : Context) (body : Expression) (a b : Value) : Bool :=
  match callBool ev td cb cg ps body [a, b] with
  | .ok r => r
  | .error _ => false

end Interp

open Interp in
/-- Run `e` under `env`, spending one unit of fuel per evaluation step. -/
@[expose] public def Expression.run : Nat → TypeDecls → Env → Expression → M Value
  | 0, _, _, _ => throw .outOfFuel
  | fuel + 1, td, env, e =>
    let ev := Expression.run fuel td
    match e with
    | .lam ps body => pure (env.closure ps body)
    | .app f args => do
      let .closure cb cg ps body ← ev env f | throw .stuck
      let vs ← mapM (ev env) args
      call ev td cb cg ps body vs
    | .boolLit b => pure (.bool b)
    | .ite c thn els => do
      let .bool b ← ev env c | throw .stuck
      if b then ev env thn else ev env els
    | .boolAnd l r => do
      let .bool b ← ev env l | throw .stuck
      if b then do
        let .bool b' ← ev env r | throw .stuck
        pure (.bool b')
      else pure (.bool false)
    | .boolOr l r => do
      let .bool b ← ev env l | throw .stuck
      if b then pure (.bool true) else do
        let .bool b' ← ev env r | throw .stuck
        pure (.bool b')
    | .boolNot e => do
      let .bool b ← ev env e | throw .stuck
      pure (.bool (!b))
    | .equals l r => do
      let v₁ ← ev env l
      let v₂ ← ev env r
      let some b := Value.beq? v₁ v₂ | throw .stuck
      pure (.bool b)
    | .lt l r => do
      let v₁ ← ev env l
      let v₂ ← ev env r
      let some b := Value.lt? v₁ v₂ | throw .stuck
      pure (.bool b)
    | .le l r => do
      let v₁ ← ev env l
      let v₂ ← ev env r
      let some b := Value.le? v₁ v₂ | throw .stuck
      pure (.bool b)
    | .let_ x e body => do
      let v₁ ← ev env e
      ev ⟨(x, v₁) :: env.bindings, env.globals⟩ body
    | .varRef x => do
      let some v := env.lookup x | throw .stuck
      pure v
    | .stringLength e => do
      let .string s ← ev env e | throw .stuck
      pure (.int (s.length : Int))
    | .filePathFileName e => do
      let .string s ← ev env e | throw .stuck
      pure (.option (s.posixFileName.map .string))
    | .structNew name fes => do
      let fvs ← mapSnd (fun p => ev env p.2) fes
      pure (.struct name fvs)
    | .structGet e f => do
      let .struct _ fvs ← ev env e | throw .stuck
      let some v := fvs.lookup f | throw .stuck
      pure v
    | .structUpdate e fes => do
      let .struct name fvs ← ev env e | throw .stuck
      let us ← mapSnd (fun p => ev env p.2) fes
      pure (.struct name (FieldValues.update fvs us))
    | .indNew name c args => do
      let vs ← mapM (ev env) args
      pure (.ind name c vs)
    | .indMatch scrut alts => do
      let .ind _ c vs ← ev env scrut | throw .stuck
      let some (xs, body) := alts.lookup c | throw .stuck
      ev ⟨xs.zip vs ++ env.bindings, env.globals⟩ body
    | .intLit i => pure (.int i)
    | .plus e₁ e₂ => do
      let .int n₁ ← ev env e₁ | throw .stuck
      let .int n₂ ← ev env e₂ | throw .stuck
      pure (.int (n₁ + n₂))
    | .minus e₁ e₂ => do
      let .int n₁ ← ev env e₁ | throw .stuck
      let .int n₂ ← ev env e₂ | throw .stuck
      pure (.int (n₁ - n₂))
    | .min e₁ e₂ => do
      let .int n₁ ← ev env e₁ | throw .stuck
      let .int n₂ ← ev env e₂ | throw .stuck
      pure (.int (Min.min n₁ n₂))
    | .max e₁ e₂ => do
      let .int n₁ ← ev env e₁ | throw .stuck
      let .int n₂ ← ev env e₂ | throw .stuck
      pure (.int (Max.max n₁ n₂))
    | .stringLit s => pure (.string s)
    | .optionNone _ => pure (.option none)
    | .optionSome e => do
      let v ← ev env e
      pure (.option (some v))
    | .optionMatch scrut nbody x sbody => do
      let .option o ← ev env scrut | throw .stuck
      match o with
      | none => ev env nbody
      | some w => ev ⟨(x, w) :: env.bindings, env.globals⟩ sbody
    | .exceptOk _ e => do
      let v ← ev env e
      pure (.except (.ok v))
    | .exceptError _ e => do
      let v ← ev env e
      pure (.except (.error v))
    | .exceptMatch scrut x ebody y obody => do
      let .except r ← ev env scrut | throw .stuck
      match r with
      | .error w => ev ⟨(x, w) :: env.bindings, env.globals⟩ ebody
      | .ok w => ev ⟨(y, w) :: env.bindings, env.globals⟩ obody
    | .lnil _ => pure (.list [])
    | .lcons e₁ e₂ => do
      let v ← ev env e₁
      let .list vs ← ev env e₂ | throw .stuck
      pure (.list (v :: vs))
    | .listMatch scrut nbody hd tl cbody => do
      let .list l ← ev env scrut | throw .stuck
      match l with
      | [] => ev env nbody
      | w :: ws => ev ⟨(hd, w) :: (tl, .list ws) :: env.bindings, env.globals⟩ cbody
    | .listIndex l i => do
      let .list vs ← ev env l | throw .stuck
      let .int n ← ev env i | throw .stuck
      pure (.option (Value.index? vs n))
    | .listFilter e f => do
      let .list vs ← ev env e | throw .stuck
      let .closure cb cg ps body ← ev env f | throw .stuck
      let r ← filterM (fun u => callBool ev td cb cg ps body [u]) vs
      pure (.list r)
    | .listMap e f => do
      let .list vs ← ev env e | throw .stuck
      let .closure cb cg ps body ← ev env f | throw .stuck
      let vs' ← mapM (fun u => call ev td cb cg ps body [u]) vs
      pure (.list vs')
    | .listFlatMap e f => do
      let .list vs ← ev env e | throw .stuck
      let .closure cb cg ps body ← ev env f | throw .stuck
      let vss ← mapM (fun u => do
        let .list ws ← call ev td cb cg ps body [u] | throw .stuck
        pure ws) vs
      pure (.list vss.flatten)
    | .listLength e => do
      let .list vs ← ev env e | throw .stuck
      pure (.int (vs.length : Int))
    | .listFindIndex e f => do
      let .list vs ← ev env e | throw .stuck
      let .closure cb cg ps body ← ev env f | throw .stuck
      let r ← findIdxM (fun u => callBool ev td cb cg ps body [u]) vs
      pure (.option (r.map fun i => .int (i : Int)))
    | .listReverse e => do
      let .list vs ← ev env e | throw .stuck
      pure (.list vs.reverse)
    | .listSortOn e f => do
      let .list vs ← ev env e | throw .stuck
      let .closure cb cg ps body ← ev env f | throw .stuck
      let ks ← mapM (fun u => call ev td cb cg ps body [u]) vs
      if ks.all fun k => ks.all fun k' => (Value.cmp? k k').isSome then
        pure (.list ((Value.sortByKey (vs.zip ks)).map Prod.fst))
      else throw .stuck
    | .listSortBy e f => do
      let .list vs ← ev env e | throw .stuck
      let .closure cb cg ps body ← ev env f | throw .stuck
      let _ ← mapM (fun a => mapM (fun b => callBool ev td cb cg ps body [a, b]) vs) vs
      pure (.list (Value.sortWith (cmpOf ev td cb cg ps body) vs))
    | .listFoldl e i f => do
      let .list vs ← ev env e | throw .stuck
      let a ← ev env i
      let .closure cb cg ps body ← ev env f | throw .stuck
      foldlM (fun acc u => call ev td cb cg ps body [acc, u]) a vs
    | .arrayIndex a i => do
      let .array vs ← ev env a | throw .stuck
      let .int n ← ev env i | throw .stuck
      pure (.option (Value.arrayIndex? vs n))
    | .arrayToList a => do
      let .array vs ← ev env a | throw .stuck
      pure (.list vs.toList)
    | .arrayFromList l => do
      let .list vs ← ev env l | throw .stuck
      pure (.array vs.toArray)
    | .hashmapEmpty _ _ => pure (.hashmap [])
    | .hashmapPut m k v => do
      let .hashmap kvs ← ev env m | throw .stuck
      let vk ← ev env k
      let vv ← ev env v
      let some kvs' := KeyValues.erase? kvs vk | throw .stuck
      pure (.hashmap ((vk, vv) :: kvs'))
    | .hashmapGet m k => do
      let .hashmap kvs ← ev env m | throw .stuck
      let vk ← ev env k
      let some o := KeyValues.lookup? kvs vk | throw .stuck
      pure (.option o)
    | .hashmapMap m f => do
      let .hashmap kvs ← ev env m | throw .stuck
      let .closure cb cg ps body ← ev env f | throw .stuck
      let kvs' ← mapSnd (fun p => call ev td cb cg ps body [p.1, p.2]) kvs
      pure (.hashmap kvs')
    | .hashmapToList m => do
      let .hashmap kvs ← ev env m | throw .stuck
      pure (.list (kvs.map fun p => .tuple [p.1, p.2]))
    | .tupleNew es => do
      let vs ← mapM (ev env) es
      pure (.tuple vs)
    | .tupleGet e i => do
      let .tuple vs ← ev env e | throw .stuck
      let some v := vs[i]? | throw .stuck
      pure v
    | .unreachable _ why => throw (.unreachable why)

/-- An `Interp.M` result as an `Outcome`. -/
@[expose] public def Outcome.ofM : Interp.M Value → Outcome
  | .ok v => .value v
  | .error .stuck => .stuck
  | .error (.unreachable why) => .unreachable why
  | .error .outOfFuel => .outOfFuel

/-- Evaluate `e` under `env` with at most `fuel` nested evaluation steps. -/
@[expose] public def Expression.interp (fuel : Nat) (td : TypeDecls) (env : Env) (e : Expression) :
    Outcome :=
  .ofM (e.run fuel td env)

/-- Call `d` with `args` among the globals `gs`, as `FuncDecl.Apply` does. -/
@[expose] public def FuncDecl.interpCall (fuel : Nat) (d : FuncDecl) (td : TypeDecls) (gs : Globals)
    (args : List Value) : Outcome :=
  if ArgsHaveType.check td d.parameters args then d.body.interp fuel td (d.callEnv gs args)
  else .stuck

/-- Call the declaration `p` gives the name `name`, as `Program.Apply` does. -/
@[expose] public def Program.interpCall (fuel : Nat) (p : Program) (name : String)
    (args : List Value) : Outcome :=
  match p.lookup name with
  | some d => d.interpCall fuel p.typeDecls p.globals args
  | none => .stuck
