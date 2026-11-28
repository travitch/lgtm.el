module

public import LgtmDeepLean.Lang.Eval.Yields
public import LgtmDeepLean.Lang.Progress
public import LgtmDeepLean.Lang.Value
public import LgtmDeepLean.Model.Basic.WellFormed
public import LgtmDeepLean.Model.CommentThreads.Operations
public import LgtmDeepLean.Model.CommentThreads.Properties.Sorted
public import LgtmDeepLean.Model.Location.Operations
public import LgtmDeepLean.Model.Program

/-! # Assembling a batch of comments into threads

What `LgtmLean`'s `CreateThreads.lean` proves of the shallow `assembleCommentTrees` by filling in the
invariant fields of the `CommentThreads` it returns, proved here of the call the relational semantics
says that declaration has: a batch of comments the checks below accept is assembled into a thread
pool that is well formed, in which every comment of the batch is a comment of a thread, and which
records the batch's own parent links as children and its root comments as roots at their locations.
`CommentBatch.WellFormed` is the checks, `CommentThreads.AssembledFrom` is what the pool is, and
`assembleCommentTrees.apply_exists` is the theorem.

The shallow version takes its preconditions as *proof arguments* and uses them computationally
(`comment.backendId.get h`); here they are hypotheses of one theorem, and what they buy is a
derivation.  `Eval` has no rule for `unreachable` (`Eval.not_unreachable`), so a call that has a
value is a call that reached none of the three `unreachable`s these bodies carry — a comment with no
server id, a parent nothing registered, and a tree node nothing registered — which is why the
statement is `∃ v, … .Apply … v ∧ …` rather than an implication from an assumed derivation.  An
inversion-shaped statement would need none of the five checks.

## The shape of the proof

The three maps a `CommentThreads` value carries are `KeyValues` — assoc lists — and the two
recursions walk the batch rebinding them one comment at a time.  `KeyValues.Models` is what keeps
that readable: a map is carried as the assoc list the semantics rebinds *beside* the function it
binds keys to, so an induction states what it knows about the function and never about the list's
shape.  `Value.KeyTy` is what makes the rebinding total — a put is a `KeyValues.erase?`, which gives
up on a key it cannot compare the new one with, and the model's three key types are all types whose
values `Value.beq?` decides.

Each recursion is then one induction over the batch that builds the derivation and proves everything
said about the pool it answers with at the same time (`RegisteredFrom`, `LinkedFrom`).  That is the
one structural difference from the shallow development, where the function is already defined and
its properties are proved a lemma apiece: here the pool *is* what the induction produces, so a fact
about it cannot be stated before the derivation that produces it exists. -/

@[expose] public section

/-! ## Keys a map read never gives up on

`KeyValues.lookup?` and `KeyValues.erase?` are `Value.beq?` run along a map's keys, and
`Value.beq?` is partial: a pair of values it has no answer about leaves a get and a put stuck.
`Value.KeyTy` is the property of a *key type* that rules that out, and the three lemmas after it are
the model's three key types — `CommentRef`, `ServerId` and `ThreadLocation` — having it.

Read to the bottom, the way `CommentRef.beq?_eq_some` is and unlike every other use of a
declaration in this development: what makes the comparison answer is that a value of one of these
types carries nothing but a `string` or an `int`. -/

/-- The key types whose values `Value.beq?` compares, and compares by equality.

Equality and not `Value.Equiv`: a struct value is compared field by field *by name*, so two values
of one struct type carrying their fields in different orders compare equal while being different
`Value`s.  The types below have one field apiece, so there is only one order to carry it in and the
two readings coincide — which is what lets a map modelled over this be read with `=`. -/
def Value.KeyTy (td : TypeDecls) (kt : Ty) : Prop :=
  ∀ a b, a.HasType td kt → b.HasType td kt →
    ∃ x, Value.beq? a b = some x ∧ (x = true ↔ a = b)

/-- A value typed as a struct whose declaration is one `string` field is that field holding a
string.

`CommentRef.eq_of_hasType` (Properties/Sorted.lean) read of any such declaration: `CommentRef` and
`ServerId` are the two the model has, and nothing in the argument is about either name. -/
theorem Value.eq_struct_string_of_hasType {td : TypeDecls} {name : String} {sd : StructDecl}
    {f : FieldName} {v : Value} (hd : td.ss.lookup name = some sd)
    (hfields : sd.fields = [(f, .string)]) (hv : v.HasType td (.struct name)) :
    ∃ s : String, v = .struct name [(f, .string s)] := by
  obtain ⟨fvs, rfl⟩ := Value.eq_struct_of_hasType hv
  obtain ⟨sd', hsd', hnames, htys, -⟩ := Value.hasType_struct_iff.mp hv
  obtain rfl : sd' = sd := Option.some.inj (hsd'.symm.trans hd)
  rw [hfields] at hnames htys
  have hfst : fvs.map Prod.fst = [f] := List.perm_singleton.mp (by simpa using hnames)
  obtain ⟨⟨g, w⟩, rfl⟩ := List.length_eq_one_iff.mp (by simpa using congrArg List.length hfst)
  obtain rfl : f = g := by simpa using hfst.symm
  obtain ⟨s, rfl⟩ := Value.hasType_string_iff.mp (htys f .string w (by simp) (by simp))
  exact ⟨s, rfl⟩

/-- So such a type is a key type: the comparison walks down to the one `string` either value
carries. -/
theorem Value.keyTy_struct_string {td : TypeDecls} {name : String} {sd : StructDecl}
    {f : FieldName} (hd : td.ss.lookup name = some sd) (hfields : sd.fields = [(f, .string)]) :
    Value.KeyTy td (.struct name) := by
  intro a b ha hb
  obtain ⟨s, rfl⟩ := Value.eq_struct_string_of_hasType hd hfields ha
  obtain ⟨t, rfl⟩ := Value.eq_struct_string_of_hasType hd hfields hb
  exact ⟨s == t, by simp [Value.beq?, Value.beqFields?, FieldValues.extract?], by simp⟩

/-- A value typed as a `ThreadLocation` is one of its two constructors, the second carrying one
`int`. -/
theorem ThreadLocation.eq_of_hasType {td : TypeDecls} {v : Value}
    (hd : td.is.lookup "ThreadLocation" = some ThreadLocation)
    (hv : v.HasType td (.ind "ThreadLocation")) :
    v = .ind "ThreadLocation" "TopLevel" [] ∨
      ∃ n : Int, v = .ind "ThreadLocation" "LineNumber" [.int n] := by
  cases hv with
  | @ind _ d c ts vs hd' hc hlen htys =>
    obtain rfl : d = ThreadLocation := Option.some.inj (hd'.symm.trans hd)
    by_cases h1 : c = "TopLevel"
    · subst h1
      obtain rfl : ts = [] := by simpa [ThreadLocation, List.lookup_cons] using hc.symm
      obtain rfl : vs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
      exact Or.inl rfl
    · by_cases h2 : c = "LineNumber"
      · subst h2
        obtain rfl : ts = [Ty.int] := by
          simpa [ThreadLocation, List.lookup_cons] using hc.symm
        obtain ⟨w, rfl⟩ := List.length_eq_one_iff.mp (by simpa using hlen)
        obtain ⟨n, rfl⟩ := Value.hasType_int_iff.mp (htys (w, .int) (by simp))
        exact Or.inr ⟨n, rfl⟩
      · exfalso
        have e1 : (c == "TopLevel") = false := by simpa using h1
        have e2 : (c == "LineNumber") = false := by simpa using h2
        simp [ThreadLocation, List.lookup, e1, e2] at hc

/-- And `ThreadLocation` is a key type: the comparison is the constructors' names and then the one
`int` the second carries. -/
theorem ThreadLocation.keyTy {td : TypeDecls}
    (hd : td.is.lookup "ThreadLocation" = some ThreadLocation) :
    Value.KeyTy td (.ind "ThreadLocation") := by
  intro a b ha hb
  rcases ThreadLocation.eq_of_hasType hd ha with rfl | ⟨n, rfl⟩ <;>
    rcases ThreadLocation.eq_of_hasType hd hb with rfl | ⟨m, rfl⟩
  · exact ⟨true, rfl, by simp⟩
  · exact ⟨false, rfl, by simp⟩
  · exact ⟨false, rfl, by simp⟩
  · exact ⟨n == m, by simp [Value.beq?, Value.beqList?], by simp⟩

/-! ## A map as the function it binds keys to

A hashmap value carries a `KeyValues`, and the two recursions below rebind one at every step; what
they have to *say* about one is which key it binds to what.  `KeyValues.Models` is the two read
together: the assoc list the semantics produces beside the function it denotes, so an induction's
hypotheses are equations about the function and the list's shape never appears in one. -/

/-- `kvs` binds every key of type `kt` to what `f` says, and carries only well-typed bindings.

The `lookup` clause is restricted to keys of the key type because that is all it could say: a key
of another type is one `KeyValues.lookup?` may have no answer about, and no map read the model
performs is at one. -/
structure KeyValues.Models (td : TypeDecls) (kt vt : Ty) (kvs : KeyValues)
    (f : Value → Option Value) : Prop where
  keys : ∀ p ∈ kvs, p.1.HasType td kt
  values : ∀ p ∈ kvs, p.2.HasType td vt
  lookup : ∀ k, k.HasType td kt → KeyValues.lookup? kvs k = some (f k)

/-- A modelled map is a value of its hashmap type, which is what a `structNew` holding it and an
`ArgsHaveType` passing it along need. -/
theorem KeyValues.Models.hashmapHasType {td : TypeDecls} {kt vt : Ty} {kvs : KeyValues}
    {f : Value → Option Value} (h : KeyValues.Models td kt vt kvs f) :
    (Value.hashmap kvs).HasType td (.hashmap kt vt) := .hashmap h.keys h.values

/-- And whatever it binds a key to is of its value type. -/
theorem KeyValues.Models.valueHasType {td : TypeDecls} {kt vt : Ty} {kvs : KeyValues}
    {f : Value → Option Value} (h : KeyValues.Models td kt vt kvs f) {k v : Value}
    (hk : k.HasType td kt) (hf : f k = some v) : v.HasType td vt := by
  obtain ⟨k', hk'⟩ := KeyValues.mem_of_lookup? (by rw [h.lookup k hk, hf])
  exact h.values (k', v) hk'

theorem KeyValues.Models.empty {td : TypeDecls} {kt vt : Ty} :
    KeyValues.Models td kt vt [] (fun _ => none) := ⟨by simp, by simp, fun _ _ => rfl⟩

/-- An erase at a key of a key type answers, drops no binding it did not have to, and leaves every
other key bound as it was.

The three conclusions are one induction, which is why they are one lemma: the walk compares every
key — including those after the one that matched, which is what `KeyValues.erase?` does and the
reason it is partial — so the answer at an unrelated key and the existence of the answer at all come
out of the same case split. -/
theorem KeyValues.erase?_of_keyTy {td : TypeDecls} {kt : Ty} (hK : Value.KeyTy td kt)
    {kvs : KeyValues} (hkeys : ∀ p ∈ kvs, p.1.HasType td kt) {k : Value}
    (hk : k.HasType td kt) :
    ∃ kvs', KeyValues.erase? kvs k = some kvs' ∧ (∀ p ∈ kvs', p ∈ kvs) ∧
      KeyValues.lookup? kvs' k = some none ∧
      ∀ k', k'.HasType td kt → ¬k' = k →
        KeyValues.lookup? kvs' k' = KeyValues.lookup? kvs k' := by
  induction kvs with
  | nil => exact ⟨[], rfl, by simp, rfl, fun _ _ _ => rfl⟩
  | cons p kvs ih =>
    obtain ⟨a, w⟩ := p
    obtain ⟨kvs', herase, hmem, hlk, hother⟩ :=
      ih fun q hq => hkeys q (List.mem_cons_of_mem _ hq)
    have ha : a.HasType td kt := hkeys (a, w) List.mem_cons_self
    obtain ⟨b, hb, hiff⟩ := hK a k ha hk
    cases b with
    | true =>
      have hak : a = k := hiff.mp rfl
      refine ⟨kvs', by simp [KeyValues.erase?, hb, herase],
        fun q hq => List.mem_cons_of_mem _ (hmem q hq), hlk, fun k' hk' hne => ?_⟩
      obtain ⟨c, hc, hciff⟩ := hK a k' ha hk'
      obtain rfl : c = false := by
        cases c with
        | false => rfl
        | true => exact absurd (hak.symm.trans (hciff.mp rfl)).symm hne
      rw [hother k' hk' hne, KeyValues.lookup?, hc]
    | false =>
      refine ⟨(a, w) :: kvs', by simp [KeyValues.erase?, hb, herase], ?_, ?_, fun k' hk' hne => ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (hmem q hq')
      · rw [KeyValues.lookup?, hb, hlk]
      · obtain ⟨c, hc, -⟩ := hK a k' ha hk'
        cases c with
        | true => rw [KeyValues.lookup?, KeyValues.lookup?, hc]
        | false => rw [KeyValues.lookup?, KeyValues.lookup?, hc, hother k' hk' hne]

/-- So a put at a key of a key type answers too, and what comes out models the function with that
one key rebound.

The new function is existential rather than written out: nothing below reads it except through the
two equations here, and producing `fun k' => if k' = k then …` would be a classical `if` in a
statement for no gain. -/
theorem KeyValues.Models.put {td : TypeDecls} {kt vt : Ty} (hK : Value.KeyTy td kt)
    {kvs : KeyValues} {f : Value → Option Value} (h : KeyValues.Models td kt vt kvs f)
    {k v : Value} (hk : k.HasType td kt) (hv : v.HasType td vt) :
    ∃ kvs' f', KeyValues.erase? kvs k = some kvs' ∧
      KeyValues.Models td kt vt ((k, v) :: kvs') f' ∧
      f' k = some v ∧ ∀ k', ¬k' = k → f' k' = f k' := by
  classical
  obtain ⟨kvs', herase, hmem, hlk, hother⟩ := KeyValues.erase?_of_keyTy hK h.keys hk
  refine ⟨kvs', fun k' => if k' = k then some v else f k', herase,
    ⟨?_, ?_, ?_⟩, by simp, fun k' hne => by simp [hne]⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact hk
    · exact h.keys p (hmem p hp')
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact hv
    · exact h.values p (hmem p hp')
  · intro k'' hk''
    by_cases heq : k'' = k
    · subst heq
      obtain ⟨x, hx, hxiff⟩ := hK k'' k'' hk'' hk''
      obtain rfl : x = true := hxiff.mpr rfl
      rw [KeyValues.lookup?, hx]
      simp
    · obtain ⟨x, hx, hxiff⟩ := hK k k'' hk hk''
      obtain rfl : x = false := by
        cases x with
        | false => rfl
        | true => exact absurd (hxiff.mp rfl).symm heq
      rw [KeyValues.lookup?, hx, hother k'' hk'' heq, h.lookup k'' hk'']
      simp [heq]

/-- An erase that answers splits the assoc list: what it keeps, all keyed apart from `k`, and what it
drops, all keyed at `k`.  Stated on the list itself, which is what `Map.toList` reads. -/
theorem KeyValues.erase?_perm {kvs kvs' : KeyValues} {k : Value}
    (h : KeyValues.erase? kvs k = some kvs') :
    ∃ dropped, (kvs' ++ dropped).Perm kvs ∧ (∀ p ∈ dropped, Value.beq? p.1 k = some true) ∧
      ∀ p ∈ kvs', Value.beq? p.1 k = some false := by
  induction kvs generalizing kvs' with
  | nil =>
    obtain rfl : kvs' = [] := by simpa [KeyValues.erase?] using h.symm
    exact ⟨[], by simp, by simp, by simp⟩
  | cons p kvs ih =>
    obtain ⟨a, w⟩ := p
    unfold KeyValues.erase? at h
    split at h
    · rename_i rest hb hrest
      obtain rfl : rest = kvs' := Option.some.inj h
      obtain ⟨dropped, hperm, hdrop, hkeep⟩ := ih hrest
      refine ⟨(a, w) :: dropped, List.perm_middle.trans (hperm.cons _), ?_, hkeep⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact hb
      · exact hdrop q hq'
    · rename_i rest hb hrest
      obtain rfl : (a, w) :: rest = kvs' := Option.some.inj h
      obtain ⟨dropped, hperm, hdrop, hkeep⟩ := ih hrest
      refine ⟨dropped, hperm.cons _, hdrop, fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact hb
      · exact hkeep q hq'
    · exact absurd h (by simp)

/-- A lookup that finds a value found it at a binding whose key compares equal to `k`. -/
theorem KeyValues.beq_of_lookup? {kvs : KeyValues} {k v : Value}
    (h : KeyValues.lookup? kvs k = some (some v)) :
    ∃ k', (k', v) ∈ kvs ∧ Value.beq? k' k = some true := by
  induction kvs with
  | nil => simp [KeyValues.lookup?] at h
  | cons q kvs ih =>
    obtain ⟨a, w⟩ := q
    unfold KeyValues.lookup? at h
    split at h
    · rename_i hb
      obtain rfl : w = v := by simpa using h
      exact ⟨a, List.mem_cons_self, hb⟩
    · obtain ⟨k', hmem, hb⟩ := ih h
      exact ⟨k', List.mem_cons_of_mem _ hmem, hb⟩
    · exact absurd h (by simp)

/-- The model's three key types, read off the declarations `Model.DeclaresTypes` holds. -/
theorem Model.DeclaresTypes.keyTyCommentRef {td : TypeDecls} (hd : Model.DeclaresTypes td) :
    Value.KeyTy td (.struct "CommentRef") := Value.keyTy_struct_string hd.commentRef rfl

theorem Model.DeclaresTypes.keyTyServerId {td : TypeDecls} (hd : Model.DeclaresTypes td) :
    Value.KeyTy td (.struct "ServerId") := Value.keyTy_struct_string hd.serverId rfl

theorem Model.DeclaresTypes.keyTyThreadLocation {td : TypeDecls} (hd : Model.DeclaresTypes td) :
    Value.KeyTy td (.ind "ThreadLocation") := ThreadLocation.keyTy hd.threadLocation

/-! ## The pool as three maps, and a node as the ref it is the thread of

The two values these bodies build and rebind, written out.  `structUpdate` rebinds a struct's fields
in place (`FieldValues.update`), and `structNew` keeps the order the fields were written in, so every
state either recursion threads carries the three maps in the order `assembleCommentTrees` wrote them
— which is what makes a field read and an update *compute* rather than needing a hypothesis about
which fields the value has. -/

/-- The `CommentThreads` value whose three maps are the given bindings. -/
def threadsValue (nodes sids roots : KeyValues) : Value :=
  .struct "CommentThreads"
    [("commentTreeNodes", .hashmap nodes), ("serverCommentIds", .hashmap sids),
     ("locationRoots", .hashmap roots)]

/-- The thread node of `ref` with `children` under it: what `registerServerCommentIds` inserts
childless and what `CommentThread.addChild` puts one more child on. -/
def nodeValue (ref : Value) (children : List Value) : Value :=
  .struct "CommentThread" [("value", ref), ("children", .list children)]

/-- The thread roots `threads` records at `loc`: `CommentThreads.node?`'s counterpart for the other
map a pool is read out of. -/
def CommentThreads.rootsAt? (threads loc : Value) : Option Value :=
  threads.lookupField? "locationRoots" loc

theorem nodeValue_hasType {td : TypeDecls} {ref : Value} {children : List Value}
    (hd : Model.DeclaresTypes td) (href : ref.HasType td (.struct "CommentRef"))
    (hch : ∀ w ∈ children, w.HasType td (.struct "CommentRef")) :
    (nodeValue ref children).HasType td (.struct "CommentThread") := by
  refine Value.hasType_struct_of_fields hd.commentThread rfl fun p hp => ?_
  rcases (by simpa [CommentThread] using hp :
      p = ((("value", ref) : FieldName × Value), (("value", Ty.struct "CommentRef")))
        ∨ p = (("children", Value.list children), ("children", Ty.list (.struct "CommentRef")))) with
    rfl | rfl
  · exact href
  · exact .list hch

theorem threadsValue_hasType {td : TypeDecls} {nodes sids roots : KeyValues}
    (hd : Model.DeclaresTypes td)
    (hn : (Value.hashmap nodes).HasType td
      (.hashmap (.struct "CommentRef") (.struct "CommentThread")))
    (hs : (Value.hashmap sids).HasType td (.hashmap (.struct "ServerId") (.struct "CommentRef")))
    (hr : (Value.hashmap roots).HasType td
      (.hashmap (.ind "ThreadLocation") (.list (.struct "CommentRef")))) :
    (threadsValue nodes sids roots).HasType td (.struct "CommentThreads") := by
  refine Value.hasType_struct_of_fields hd.commentThreads rfl fun p hp => ?_
  rcases (by simpa [CommentThreads] using hp :
      p = (("commentTreeNodes", Value.hashmap nodes),
            ("commentTreeNodes", Ty.hashmap (.struct "CommentRef") (.struct "CommentThread")))
        ∨ p = (("serverCommentIds", Value.hashmap sids),
            ("serverCommentIds", Ty.hashmap (.struct "ServerId") (.struct "CommentRef")))
        ∨ p = (("locationRoots", Value.hashmap roots),
            ("locationRoots", Ty.hashmap (.ind "ThreadLocation") (.list (.struct "CommentRef"))))) with
    rfl | rfl | rfl
  · exact hn
  · exact hs
  · exact hr

/-- A node read out of a written-out pool is what the map it is read from binds the ref to. -/
theorem node?_threadsValue {td : TypeDecls} {nodes sids roots : KeyValues}
    {fn : Value → Option Value}
    (hn : KeyValues.Models td (.struct "CommentRef") (.struct "CommentThread") nodes fn)
    {ref : Value} (href : ref.HasType td (.struct "CommentRef")) :
    CommentThreads.node? (threadsValue nodes sids roots) ref = fn ref := by
  simp [CommentThreads.node?, Value.lookupField?, threadsValue, Value.field?,
    hn.lookup ref href]

theorem rootsAt?_threadsValue {td : TypeDecls} {nodes sids roots : KeyValues}
    {fr : Value → Option Value}
    (hr : KeyValues.Models td (.ind "ThreadLocation") (.list (.struct "CommentRef")) roots fr)
    {loc : Value} (hloc : loc.HasType td (.ind "ThreadLocation")) :
    CommentThreads.rootsAt? (threadsValue nodes sids roots) loc = fr loc := by
  simp [CommentThreads.rootsAt?, Value.lookupField?, threadsValue, Value.field?, List.lookup_cons,
    hr.lookup loc hloc]

/-! ## The batch `assembleCommentTrees` may be called on

`LgtmLean`'s five preconditions (`allCommentsHaveBackendId`, `allParentsInComments`,
`commentRefsNodup`, `parentsCreatedBefore` — and `commentsAllInSameFileOrAllTopLevel`, which paid for
an invariant this embedding's `CommentThreads.WellFormed` does not carry), read over `Value`s and
with the one the deep embedding adds in front: a value is a `Comment` only if typing says so, where
the shallow model's argument had the type. -/

/-- What a batch of comments has to be for `assembleCommentTrees` to assemble it.

A `structure … : Prop` rather than a conjunction, the way `CommentThreads.WellFormed` is: each clause
keeps its name, and a proof reads one off by projection.

What each clause pays for, which is the whole reason there are six:

* `hasType` is the deep embedding's own.  A `Value` carries no type, so this is what says the field
  reads below reach anything and what gives the refs, the server ids and the timestamps their types
  — and a key type is what makes a map read answer at all (`Value.KeyTy`).
* `backendIds` is `allCommentsHaveBackendId`: `registerServerCommentIds` reads `comment.backendId`
  and has an `unreachable` on `none`, so a comment without one is a call with no value.
* `parentsInBatch` is `allParentsInComments`: `linkReplies` resolves `comment.parent` through
  `serverCommentIds` and has an `unreachable` where it is unbound, and what binds a parent id is the
  batch's own comment carrying it.
* `refsDistinguish` is `commentRefsNodup` in the form this development spends it in — a ref names at
  most one comment of the batch — which is what makes "the timestamp of the comment at this node"
  well defined, and so what makes the rank below a function.
* `nodup` is the rest of `commentRefsNodup`: a comment listed twice would be put on its parent's
  children twice, which `CommentThreads.WellFormed.childrenNodup` rules out.
* `parentsCreatedBefore` is the batch's acyclicity.  Nothing else rules out two comments each
  claiming the other as parent, and a pool whose child links cycle has no
  `CommentThreads.WellFormed.childEdgeWf` — the clause `CommentThread.linearize` needs in order to
  terminate.

`commentsAllInSameFileOrAllTopLevel` has no counterpart: it paid for the shallow
`hLocationsConsistent`, and `CommentThreads.WellFormed` has no such clause, so asking for it here
would be a hypothesis nothing spends. -/
structure CommentBatch.WellFormed (td : TypeDecls) (comments : List Value) : Prop where
  hasType : ∀ c ∈ comments, c.HasType td (.struct "Comment")
  backendIds : ∀ c ∈ comments, ∃ sid, c.field? "backendId" = some (.option (some sid))
  parentsInBatch : ∀ c ∈ comments, ∀ pid, c.field? "parent" = some (.option (some pid)) →
    ∃ c' ∈ comments, c'.field? "backendId" = some (.option (some pid))
  refsDistinguish : ∀ c ∈ comments, ∀ c' ∈ comments, ∀ ref,
    c.field? "ref" = some ref → c'.field? "ref" = some ref → c = c'
  parentsCreatedBefore : ∀ c ∈ comments, ∀ pid i,
    c.field? "parent" = some (.option (some pid)) →
    c.field? "createdTimestamp" = some (.int i) →
    ∀ c' ∈ comments, ∀ j, c'.field? "backendId" = some (.option (some pid)) →
      c'.field? "createdTimestamp" = some (.int j) → j < i
  /-- No comment is in the batch twice; with `refsDistinguish`, `commentRefsNodup`.  Spent on
  `CommentThreads.WellFormed.childrenNodup`: a reply listed twice is linked twice. -/
  nodup : comments.Nodup

/-! ### What typing gives about a comment's fields

One lemma per field these bodies read, each one application of `Value.hasType_field` to the
declaration `Model.DeclaresTypes` holds `Comment` to.  The option-valued fields are read at the value
they carry rather than at the option, since that is the shape the `optionMatch` on them produces. -/

theorem Comment.hasType_ref {td : TypeDecls} {c : Value} (hd : Model.DeclaresTypes td)
    (hc : c.HasType td (.struct "Comment")) :
    ∃ ref, c.field? "ref" = some ref ∧ ref.HasType td (.struct "CommentRef") :=
  Value.hasType_field hc hd.comment (f := "ref") (t := .struct "CommentRef") rfl

theorem Comment.hasType_location {td : TypeDecls} {c : Value} (hd : Model.DeclaresTypes td)
    (hc : c.HasType td (.struct "Comment")) :
    ∃ loc, c.field? "location" = some loc ∧ loc.HasType td (.ind "CommentLocation") :=
  Value.hasType_field hc hd.comment (f := "location") (t := .ind "CommentLocation") rfl

theorem Comment.hasType_backendId {td : TypeDecls} {c sid : Value} (hd : Model.DeclaresTypes td)
    (hc : c.HasType td (.struct "Comment"))
    (h : c.field? "backendId" = some (.option (some sid))) :
    sid.HasType td (.struct "ServerId") := by
  obtain ⟨w, hw, hwTy⟩ :=
    Value.hasType_field hc hd.comment (f := "backendId") (t := .option (.struct "ServerId")) rfl
  obtain rfl : w = .option (some sid) := Option.some.inj (hw.symm.trans h)
  cases hwTy with
  | optionSome h' => exact h'

theorem Comment.hasType_parent {td : TypeDecls} {c pid : Value} (hd : Model.DeclaresTypes td)
    (hc : c.HasType td (.struct "Comment"))
    (h : c.field? "parent" = some (.option (some pid))) :
    pid.HasType td (.struct "ServerId") := by
  obtain ⟨w, hw, hwTy⟩ :=
    Value.hasType_field hc hd.comment (f := "parent") (t := .option (.struct "ServerId")) rfl
  obtain rfl : w = .option (some pid) := Option.some.inj (hw.symm.trans h)
  cases hwTy with
  | optionSome h' => exact h'

/-- A comment's `parent` is an option, so it either holds a server id or is empty — the split
`linkReplies` makes on it. -/
theorem Comment.parent_cases {td : TypeDecls} {c : Value} (hd : Model.DeclaresTypes td)
    (hc : c.HasType td (.struct "Comment")) :
    c.field? "parent" = some (.option none) ∨
      ∃ pid, c.field? "parent" = some (.option (some pid)) := by
  obtain ⟨w, hw, hwTy⟩ :=
    Value.hasType_field hc hd.comment (f := "parent") (t := .option (.struct "ServerId")) rfl
  cases hwTy with
  | optionNone => exact Or.inl hw
  | optionSome h' => exact Or.inr ⟨_, hw⟩

theorem Comment.hasType_createdTimestamp {td : TypeDecls} {c : Value} (hd : Model.DeclaresTypes td)
    (hc : c.HasType td (.struct "Comment")) :
    ∃ i : Int, c.field? "createdTimestamp" = some (.int i) := by
  obtain ⟨w, hw, hwTy⟩ :=
    Value.hasType_field hc hd.comment (f := "createdTimestamp") (t := .int) rfl
  obtain ⟨i, rfl⟩ := Value.hasType_int_iff.mp hwTy
  exact ⟨i, hw⟩

/-! ## Registering the batch: `registerServerCommentIds`

The first of the two walks.  It inserts a childless node for every comment under the comment's own
ref and binds the comment's server id to that ref, leaving `locationRoots` alone — which is why the
pool it answers with carries the third map it was given.

`backendIds` is spent here and nowhere else: the `unreachable` on an empty `backendId` is the branch
this never takes. -/

/-- What one run of `registerServerCommentIds` leaves of the two maps it rebinds.

Six clauses because the second walk asks the pool six questions, and each is proved in the same
induction that builds the derivation.  `nodeKeep` and `sidKeep` are what carry a binding made for one
comment past the comments after it: a later insert at the same ref rebinds it to the same childless
node, which is what makes `nodeOf` provable at the *head* of the list from a fact about the tail. -/
private structure RegisteredFrom (comments : List Value) (fn fs fn' fs' : Value → Option Value) :
    Prop where
  nodeOf : ∀ c ∈ comments, ∀ ref, c.field? "ref" = some ref → fn' ref = some (nodeValue ref [])
  nodeShape : ∀ ref node, fn' ref = some node → node = nodeValue ref [] ∨ fn ref = some node
  nodeKeep : ∀ ref, (fn ref).isSome → (fn' ref).isSome
  sidOf : ∀ c ∈ comments, ∀ sid, c.field? "backendId" = some (.option (some sid)) →
    (fs' sid).isSome
  sidFrom : ∀ sid ref, fs' sid = some ref →
    (∃ c ∈ comments, c.field? "backendId" = some (.option (some sid)) ∧
      c.field? "ref" = some ref) ∨ fs sid = some ref
  sidKeep : ∀ sid, (fs sid).isSome → (fs' sid).isSome
  nodeFrom : ∀ ref node, fn' ref = some node →
    (∃ c ∈ comments, c.field? "ref" = some ref) ∨ fn ref = some node

private theorem registerServerCommentIds.apply_exists {td : TypeDecls} {gs : Globals}
    (hDeclares : Model.Declares td gs) {roots : KeyValues}
    (hrootsTy : (Value.hashmap roots).HasType td
      (.hashmap (.ind "ThreadLocation") (.list (.struct "CommentRef"))))
    {comments : List Value}
    (hcTy : ∀ c ∈ comments, c.HasType td (.struct "Comment"))
    (hbackend : ∀ c ∈ comments, ∃ sid, c.field? "backendId" = some (.option (some sid)))
    {nodes sids : KeyValues} {fn fs : Value → Option Value}
    (hnodes : KeyValues.Models td (.struct "CommentRef") (.struct "CommentThread") nodes fn)
    (hsids : KeyValues.Models td (.struct "ServerId") (.struct "CommentRef") sids fs) :
    ∃ nodes' sids' fn' fs',
      registerServerCommentIds.Apply td gs [.list comments, threadsValue nodes sids roots]
        (threadsValue nodes' sids' roots) ∧
      KeyValues.Models td (.struct "CommentRef") (.struct "CommentThread") nodes' fn' ∧
      KeyValues.Models td (.struct "ServerId") (.struct "CommentRef") sids' fs' ∧
      RegisteredFrom comments fn fs fn' fs' := by
  induction comments generalizing nodes sids fn fs with
  | nil =>
    refine ⟨nodes, sids, fn, fs, ?_, hnodes, hsids,
      ⟨by simp, fun _ _ h => Or.inr h, fun _ h => h, by simp, fun _ _ h => Or.inr h, fun _ h => h,
        fun _ _ h => Or.inr h⟩⟩
    refine .EApply _ (.cons "comments" (.list (by simp))
      (.cons "state0" (threadsValue_hasType hDeclares.toDeclaresTypes hnodes.hashmapHasType
        hsids.hashmapHasType hrootsTy) .nil)) ?_
    exact Eval.Yields.listMatch_nil (.varRef (by yields_lookup)) (.varRef (by yields_lookup))
  | cons c rest ih =>
    have hcMem : c ∈ c :: rest := List.mem_cons_self ..
    obtain ⟨ref, hrefField, hrefTy⟩ := Comment.hasType_ref hDeclares.toDeclaresTypes (hcTy c hcMem)
    obtain ⟨sid, hsidField⟩ := hbackend c hcMem
    have hsidTy := Comment.hasType_backendId hDeclares.toDeclaresTypes (hcTy c hcMem) hsidField
    have hnodeTy := nodeValue_hasType (children := []) hDeclares.toDeclaresTypes hrefTy (by simp)
    -- the two puts the body makes, and the maps they leave
    obtain ⟨nodes1, fn1, herasen, hnodes1, hfn1self, hfn1other⟩ :=
      hnodes.put hDeclares.keyTyCommentRef hrefTy hnodeTy
    obtain ⟨sids1, fs1, herases, hsids1, hfs1self, hfs1other⟩ :=
      hsids.put hDeclares.keyTyServerId hsidTy hrefTy
    -- what the rest of the batch leaves, starting from those
    obtain ⟨nodes', sids', fn', fs', happly, hnodes', hsids', hpost⟩ :=
      ih (fun c' hc' => hcTy c' (List.mem_cons_of_mem _ hc'))
        (fun c' hc' => hbackend c' (List.mem_cons_of_mem _ hc')) hnodes1 hsids1
    refine ⟨nodes', sids', fn', fs', ?_, hnodes', hsids', ?_⟩
    · refine .EApply _ (.cons "comments" (.list hcTy)
        (.cons "state0" (threadsValue_hasType hDeclares.toDeclaresTypes hnodes.hashmapHasType
          hsids.hashmapHasType hrootsTy) .nil)) ?_
      refine Eval.Yields.listMatch_cons (.varRef (by yields_lookup)) ?_
      refine .let_ (.structNew (.cons "value"
        (.structGet (.varRef (by yields_lookup)) hrefField) (.cons "children" .lnil .nil))) ?_
      refine .let_ (.optionMatch_some
        (.structGet (.varRef (by yields_lookup)) hsidField) (.varRef (by yields_lookup))) ?_
      refine .let_ (.structUpdate (.varRef (by yields_lookup))
        (.cons "commentTreeNodes"
          (.hashmapPut (.structGet (.varRef (by yields_lookup)) rfl)
            (.structGet (.varRef (by yields_lookup)) hrefField)
            (.varRef (by yields_lookup)) herasen)
          (.cons "serverCommentIds"
            (.hashmapPut (.structGet (.varRef (by yields_lookup)) rfl)
              (.varRef (by yields_lookup))
              (.structGet (.varRef (by yields_lookup)) hrefField) herases) .nil))) ?_
      exact .app_global (by yields_lookup using hDeclares.registerServerCommentIds)
        (by yields_lookup)
        (.cons (.varRef (by yields_lookup)) (.cons (.varRef (by yields_lookup)) .nil))
        (by exact happly)
    · refine ⟨fun c' hc' r hr => ?_, fun r node h => ?_, fun r hr => ?_, fun c' hc' s hs => ?_,
        fun s r h => ?_, fun s hs => ?_, fun r node h => ?_⟩
      · rcases List.mem_cons.mp hc' with rfl | hc''
        · obtain rfl : ref = r := Option.some.inj (hrefField.symm.trans hr)
          obtain ⟨node, hnode⟩ :=
            Option.isSome_iff_exists.mp (hpost.nodeKeep ref (by rw [hfn1self]; rfl))
          rcases hpost.nodeShape ref node hnode with rfl | h1
          · exact hnode
          · obtain rfl : node = nodeValue ref [] := Option.some.inj (h1.symm.trans hfn1self)
            exact hnode
        · exact hpost.nodeOf c' hc'' r hr
      · rcases hpost.nodeShape r node h with h1 | h1
        · exact Or.inl h1
        · by_cases hrr : r = ref
          · subst hrr
            exact Or.inl (Option.some.inj (h1.symm.trans hfn1self))
          · exact Or.inr (by rw [← hfn1other r hrr]; exact h1)
      · refine hpost.nodeKeep r ?_
        by_cases hrr : r = ref
        · subst hrr
          rw [hfn1self]
          rfl
        · rw [hfn1other r hrr]
          exact hr
      · rcases List.mem_cons.mp hc' with rfl | hc''
        · obtain rfl : sid = s := by simpa using hsidField.symm.trans hs
          exact hpost.sidKeep sid (by rw [hfs1self]; rfl)
        · exact hpost.sidOf c' hc'' s hs
      · rcases hpost.sidFrom s r h with ⟨c', hc', hb, hrf⟩ | h1
        · exact Or.inl ⟨c', List.mem_cons_of_mem _ hc', hb, hrf⟩
        · by_cases hss : s = sid
          · subst hss
            obtain rfl : r = ref := Option.some.inj (h1.symm.trans hfs1self)
            exact Or.inl ⟨c, hcMem, hsidField, hrefField⟩
          · exact Or.inr (by rw [← hfs1other s hss]; exact h1)
      · refine hpost.sidKeep s ?_
        by_cases hss : s = sid
        · subst hss
          rw [hfs1self]
          rfl
        · rw [hfs1other s hss]
          exact hs
      · rcases hpost.nodeFrom r node h with ⟨c', hc', hr⟩ | h1
        · exact Or.inl ⟨c', List.mem_cons_of_mem _ hc', hr⟩
        · by_cases hrr : r = ref
          · subst hrr
            exact Or.inl ⟨c, hcMem, hrefField⟩
          · exact Or.inr (by rw [← hfn1other r hrr]; exact h1)

/-! ## The location a comment's thread is rooted at

`linkReplies` turns a root comment's `CommentLocation` into the `ThreadLocation` its bucket of
`locationRoots` is keyed by, by calling `CommentLocation.asThreadLocation`.  `threadLocOf` is what
that call answers with, read off the value, so that the induction below can speak of the key before
the call that produces it is built. -/

/-- The `ThreadLocation` a `CommentLocation` value names, and `none` for a value that is not one. -/
def threadLocOf : Value → Option Value
  | .ind "CommentLocation" "TopLevel" [] => some (.ind "ThreadLocation" "TopLevel" [])
  | .ind "CommentLocation" "FileLocation" [floc] =>
    (floc.field? "startLine").map fun l => .ind "ThreadLocation" "LineNumber" [l]
  | _ => none

/-- And the same read off a comment: the location it carries, as a thread location. -/
def Comment.threadLoc? (c : Value) : Option Value := (c.field? "location").bind threadLocOf

/-- A value typed as a `CommentLocation` is one of its two constructors, the second carrying a file
location. -/
theorem CommentLocation.eq_of_hasType {td : TypeDecls} {v : Value}
    (hd : td.is.lookup "CommentLocation" = some CommentLocation)
    (hv : v.HasType td (.ind "CommentLocation")) :
    v = .ind "CommentLocation" "TopLevel" [] ∨
      ∃ floc, v = .ind "CommentLocation" "FileLocation" [floc] ∧
        floc.HasType td (.struct "CommentFileLocation") := by
  cases hv with
  | @ind _ d c ts vs hd' hc hlen htys =>
    obtain rfl : d = CommentLocation := Option.some.inj (hd'.symm.trans hd)
    by_cases h1 : c = "TopLevel"
    · subst h1
      obtain rfl : ts = [] := by simpa [CommentLocation, List.lookup_cons] using hc.symm
      obtain rfl : vs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
      exact Or.inl rfl
    · by_cases h2 : c = "FileLocation"
      · subst h2
        obtain rfl : ts = [Ty.struct "CommentFileLocation"] := by
          simpa [CommentLocation, List.lookup_cons] using hc.symm
        obtain ⟨w, rfl⟩ := List.length_eq_one_iff.mp (by simpa using hlen)
        exact Or.inr ⟨w, rfl, htys (w, .struct "CommentFileLocation") (by simp)⟩
      · exfalso
        have e1 : (c == "TopLevel") = false := by simpa using h1
        have e2 : (c == "FileLocation") = false := by simpa using h2
        simp [CommentLocation, List.lookup, e1, e2] at hc

/-- So a call to `CommentLocation.asThreadLocation` on a well-typed location has a value, and the
value is `threadLocOf`'s. -/
theorem CommentLocation.asThreadLocation.apply_exists {td : TypeDecls} {gs : Globals}
    (hDeclares : Model.Declares td gs) {loc : Value}
    (hloc : loc.HasType td (.ind "CommentLocation")) :
    ∃ l, threadLocOf loc = some l ∧ l.HasType td (.ind "ThreadLocation") ∧
      CommentLocation.asThreadLocation.Apply td gs [loc] l := by
  rcases CommentLocation.eq_of_hasType hDeclares.commentLocation hloc with rfl | ⟨floc, rfl, hflocTy⟩
  · exact ⟨.ind "ThreadLocation" "TopLevel" [], rfl,
      .ind hDeclares.threadLocation rfl (by simp) (by simp),
      .EApply _ (.cons "loc" hloc .nil)
        (Eval.Yields.indMatch (.varRef (by yields_lookup)) rfl (.indNew .nil))⟩
  · obtain ⟨n, hn⟩ : ∃ n : Int, floc.field? "startLine" = some (.int n) := by
      obtain ⟨w, hw, hwTy⟩ := Value.hasType_field hflocTy hDeclares.commentFileLocation
        (f := "startLine") (t := .int) rfl
      obtain ⟨n, rfl⟩ := Value.hasType_int_iff.mp hwTy
      exact ⟨n, hw⟩
    refine ⟨.ind "ThreadLocation" "LineNumber" [.int n], by simp [threadLocOf, hn],
      .ind hDeclares.threadLocation rfl (by simp) (fun p hp => by
        obtain rfl : p = (Value.int n, Ty.int) := by simpa using hp
        exact .int n), ?_⟩
    exact .EApply _ (.cons "loc" hloc .nil)
      (Eval.Yields.indMatch (.varRef (by yields_lookup)) rfl
        (.indNew (.cons (.structGet (.varRef (by yields_lookup)) hn) .nil)))

/-- And nothing else: a call to it answers with `threadLocOf`'s value and no other, which is
`Eval.unique` read at this declaration.  This is what lets the statement of the theorem below name
the call where its proof names the function. -/
theorem CommentLocation.asThreadLocation.eq_threadLocOf {td : TypeDecls} {gs : Globals}
    (hDeclares : Model.Declares td gs) {loc l : Value}
    (hloc : loc.HasType td (.ind "CommentLocation"))
    (h : CommentLocation.asThreadLocation.Apply td gs [loc] l) : threadLocOf loc = some l := by
  obtain ⟨l', hl', -, happly⟩ := CommentLocation.asThreadLocation.apply_exists hDeclares hloc
  cases h with
  | EApply _ _ hbody =>
    cases happly with
    | EApply _ _ hbody' =>
      obtain rfl : l = l' := Eval.unique hbody hbody'
      exact hl'

/-- A call to `CommentThread.addChild` on a node puts one more child on the front of it. -/
theorem CommentThread.addChild.apply_of_node {td : TypeDecls} {gs : Globals}
    {ref child : Value} {children : List Value}
    (hnode : (nodeValue ref children).HasType td (.struct "CommentThread"))
    (hchild : child.HasType td (.struct "CommentRef")) :
    CommentThread.addChild.Apply td gs [nodeValue ref children, child]
      (nodeValue ref (child :: children)) :=
  .EApply _ (.cons "tree" hnode (.cons "child" hchild .nil))
    (Eval.Yields.structNew (.cons "value" (.structGet (.varRef (by yields_lookup)) rfl)
      (.cons "children"
        (.lcons (.varRef (by yields_lookup)) (.structGet (.varRef (by yields_lookup)) rfl))
        .nil)))

/-- Two nodes of one ref with the same children are the same node, read backwards: what a node the
pool binds a ref to says about the children under it. -/
theorem nodeValue_children_inj {ref : Value} {ch ch' : List Value}
    (h : nodeValue ref ch = nodeValue ref ch') : ch = ch' := by
  simpa [nodeValue] using h

/-! ## Linking the batch: `linkReplies`

The second walk, and the one that does the work: a reply's ref is put on the children of the node its
parent's server id resolves to, and a root comment's ref is put in the bucket of `locationRoots` its
location keys.

`parentsInBatch` is spent here — through the `serverCommentIds` map `registerServerCommentIds`
built, which is what the hypothesis `hparents` below is — and so is the invariant that every
registered server id has a node, which is what rules out the second `unreachable`. -/

/-- What `linkReplies` keeps true of the node pool: a node is the node of its own key, and every
child under it is the ref of a comment of the batch whose parent resolves, through `fs`, to that
key.

This is the one invariant the whole statement rests on.  It gives
`CommentThreads.WellFormed.rootMatchesKey` directly, `childrenRegistered` through the comment it
names being one the batch registered, and the rank that witnesses `childEdgeWf` through that
comment's parent having been created earlier. -/
def NodesLinked (comments : List Value) (fs fn : Value → Option Value) : Prop :=
  ∀ ref node, fn ref = some node → ∃ ch, node = nodeValue ref ch ∧
    ∀ child ∈ ch, ∃ c ∈ comments, ∃ pid, c.field? "ref" = some child ∧
      c.field? "parent" = some (.option (some pid)) ∧ fs pid = some ref

/-- The bucket of `locationRoots` a root comment is added to, which is the one place either
recursion branches on what a map already holds: a location with no bucket yet gets a new one, and a
location with one gets the ref on the front of it.

Stated under every environment binding what the expression reads (`Env.Describes`) rather than under
the environment the `let`s build, so that the map it produces is in hand before the derivation that
produces it — which is what lets the induction below apply its hypothesis to the new state. -/
private theorem linkReplies.eval_newRoots {td : TypeDecls} {gs : Globals}
    {nodes sids roots : KeyValues} {fr : Value → Option Value} {loc c ref : Value}
    (hd : Model.DeclaresTypes td)
    (hroots : KeyValues.Models td (.ind "ThreadLocation") (.list (.struct "CommentRef")) roots fr)
    (hlocTy : loc.HasType td (.ind "ThreadLocation"))
    (hrefTy : ref.HasType td (.struct "CommentRef"))
    (hrefField : c.field? "ref" = some ref) :
    ∃ roots1 fr1 existing,
      KeyValues.Models td (.ind "ThreadLocation") (.list (.struct "CommentRef")) roots1 fr1 ∧
      (∀ env : Env, Env.Describes env gs
          [("state0", threadsValue nodes sids roots), ("threadLoc", loc), ("comment", c)] [] →
        Eval.Yields td env
          (.optionMatch
            (.hashmapGet (.structGet (.varRef "state0") "locationRoots") (.varRef "threadLoc"))
            (.hashmapPut (.structGet (.varRef "state0") "locationRoots") (.varRef "threadLoc")
              (.lcons (.structGet (.varRef "comment") "ref") (.lnil (.struct "CommentRef"))))
            "refs"
            (.hashmapPut (.structGet (.varRef "state0") "locationRoots") (.varRef "threadLoc")
              (.lcons (.structGet (.varRef "comment") "ref") (.varRef "refs"))))
          (.hashmap roots1)) ∧
      fr1 loc = some (.list (ref :: existing)) ∧
      (∀ w, fr loc = some w → w = .list existing) ∧
      (∀ l, ¬l = loc → fr1 l = fr l) ∧
      (∃ rootsE, roots1 = (loc, .list (ref :: existing)) :: rootsE ∧
        KeyValues.erase? roots loc = some rootsE) ∧
      (existing = [] ∨ fr loc = some (.list existing)) := by
  cases hfr : fr loc with
  | none =>
    have hvalTy : (Value.list [ref]).HasType td (.list (.struct "CommentRef")) := by
      refine .list fun w hw => ?_
      obtain rfl : w = ref := by simpa using hw
      exact hrefTy
    obtain ⟨rootsE, fr1, herase, hroots1, hself, hother⟩ :=
      hroots.put hd.keyTyThreadLocation hlocTy hvalTy
    refine ⟨(loc, .list [ref]) :: rootsE, fr1, [], hroots1, fun env hEnv => ?_, hself,
      fun w hw => absurd hw (by simp), hother, ⟨rootsE, rfl, herase⟩, .inl rfl⟩
    have hstate := hEnv.lookup (x := "state0") (v := threadsValue nodes sids roots) (by simp)
    have hlocLookup := hEnv.lookup (x := "threadLoc") (v := loc) (by simp)
    have hcomment := hEnv.lookup (x := "comment") (v := c) (by simp)
    exact .optionMatch_none
      (.hashmapGet (.structGet (.varRef hstate) rfl) (.varRef hlocLookup)
        (by rw [hroots.lookup loc hlocTy, hfr]))
      (.hashmapPut (.structGet (.varRef hstate) rfl) (.varRef hlocLookup)
        (.lcons (.structGet (.varRef hcomment) hrefField) .lnil) herase)
  | some w =>
    obtain ⟨refs, rfl, hrefsTy⟩ := Value.eq_list_of_hasType (hroots.valueHasType hlocTy hfr)
    have hvalTy : (Value.list (ref :: refs)).HasType td (.list (.struct "CommentRef")) := by
      refine .list fun x hx => ?_
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hrefTy
      · exact hrefsTy x hx'
    obtain ⟨rootsE, fr1, herase, hroots1, hself, hother⟩ :=
      hroots.put hd.keyTyThreadLocation hlocTy hvalTy
    refine ⟨(loc, .list (ref :: refs)) :: rootsE, fr1, refs, hroots1, fun env hEnv => ?_, hself,
      fun w hw => (Option.some.inj hw).symm, hother, ⟨rootsE, rfl, herase⟩, .inr rfl⟩
    have hstate := hEnv.lookup (x := "state0") (v := threadsValue nodes sids roots) (by simp)
    have hlocLookup := hEnv.lookup (x := "threadLoc") (v := loc) (by simp)
    have hcomment := hEnv.lookup (x := "comment") (v := c) (by simp)
    exact .optionMatch_some
      (.hashmapGet (.structGet (.varRef hstate) rfl) (.varRef hlocLookup)
        (by rw [hroots.lookup loc hlocTy, hfr]))
      (.hashmapPut (.structGet (.varRef (by yields_lookup [hstate])) rfl)
        (.varRef (by yields_lookup [hlocLookup]))
        (.lcons (.structGet (.varRef (by yields_lookup [hcomment])) hrefField) (.varRef rfl))
        herase)

/-- What one run of `linkReplies` over `rest` leaves of the pool.

`childKeep` and `rootKeep` are what make this one induction rather than the two `LgtmLean` needs: a
child put on a node, or a ref put in a bucket, has to survive the comments after it, and here the
fact that it does is proved at the same time as the fact that it was put there at all. -/
private structure LinkedFrom (comments rest : List Value)
    (fs fn fr fn' fr' : Value → Option Value) : Prop where
  linked : NodesLinked comments fs fn'
  keys : ∀ ref, (fn ref).isSome ↔ (fn' ref).isSome
  childKeep : ∀ ref ch child, fn ref = some (nodeValue ref ch) → child ∈ ch →
    ∃ ch', fn' ref = some (nodeValue ref ch') ∧ child ∈ ch'
  rootKeep : ∀ loc refs r, fr loc = some (.list refs) → r ∈ refs →
    ∃ refs', fr' loc = some (.list refs') ∧ r ∈ refs'
  childOf : ∀ c ∈ rest, ∀ ref pid, c.field? "ref" = some ref →
    c.field? "parent" = some (.option (some pid)) →
    ∃ pref ch, fs pid = some pref ∧ fn' pref = some (nodeValue pref ch) ∧ ref ∈ ch
  rootOf : ∀ c ∈ rest, ∀ ref loc, c.field? "ref" = some ref →
    c.field? "parent" = some (.option none) → Comment.threadLoc? c = some loc →
    ∃ refs, fr' loc = some (.list refs) ∧ ref ∈ refs
  childrenNodup : ∀ ref ch, fn' ref = some (nodeValue ref ch) → ch.Nodup

/-- The children of every node are duplicate-free and include no ref of a comment still to be
linked: what keeps a child from being put on a node twice. -/
private def ChildrenFresh (rest : List Value) (fn : Value → Option Value) : Prop :=
  ∀ ref ch, fn ref = some (nodeValue ref ch) →
    ch.Nodup ∧ ∀ child ∈ ch, ∀ c ∈ rest, c.field? "ref" = some child → False

private theorem ChildrenFresh.tail {c : Value} {rest : List Value} {fn : Value → Option Value}
    (h : ChildrenFresh (c :: rest) fn) : ChildrenFresh rest fn :=
  fun ref ch hn => ⟨(h ref ch hn).1,
    fun child hch c' hc' => (h ref ch hn).2 child hch c' (List.mem_cons_of_mem _ hc')⟩

/-- `ChildrenFresh`'s counterpart for `locationRoots`: the roots recorded are duplicate-free and
include no ref of a comment still to be linked.  Read off the assoc list itself, since that is what
`CommentThreads.WellFormed.rootsNodup` is about. -/
private def RootsFresh (rest : List Value) (roots : KeyValues) : Prop :=
  (KeyValues.listItems roots).Nodup ∧
    ∀ r ∈ KeyValues.listItems roots, ∀ c ∈ rest, c.field? "ref" = some r → False

private theorem RootsFresh.tail {c : Value} {rest : List Value} {roots : KeyValues}
    (h : RootsFresh (c :: rest) roots) : RootsFresh rest roots :=
  ⟨h.1, fun r hr c' hc' => h.2 r hr c' (List.mem_cons_of_mem _ hc')⟩

/-- Putting a fresh `ref` on the front of the bucket at `loc` keeps the roots duplicate-free, and adds
no root but `ref`: the erase drops the old bucket, and whatever else it drops only shrinks the list. -/
private theorem listItems_put {roots rootsE : KeyValues} {loc ref : Value} {existing : List Value}
    (herase : KeyValues.erase? roots loc = some rootsE)
    (hold : existing = [] ∨ KeyValues.lookup? roots loc = some (some (.list existing)))
    (hnd : (KeyValues.listItems roots).Nodup) (hfresh : ref ∉ KeyValues.listItems roots) :
    (KeyValues.listItems ((loc, .list (ref :: existing)) :: rootsE)).Nodup ∧
      ∀ r ∈ KeyValues.listItems ((loc, .list (ref :: existing)) :: rootsE),
        r = ref ∨ r ∈ KeyValues.listItems roots := by
  obtain ⟨dropped, hperm, hdrop, hkeep⟩ := KeyValues.erase?_perm herase
  have hitems : (KeyValues.listItems rootsE ++ KeyValues.listItems dropped).Perm
      (KeyValues.listItems roots) := by
    simpa [KeyValues.listItems, List.flatMap_append] using hperm.flatMap_right _
  -- the old bucket is among what was dropped, so it and what was kept are disjoint parts of `roots`
  obtain ⟨extra, hP⟩ : ∃ extra, (existing ++ KeyValues.listItems rootsE ++ extra).Perm
      (KeyValues.listItems roots) := by
    rcases hold with rfl | hlk
    · exact ⟨_, by simpa using hitems⟩
    · obtain ⟨k', hmem, hb⟩ := KeyValues.beq_of_lookup? hlk
      have hdmem : (k', Value.list existing) ∈ dropped := by
        rcases List.mem_append.mp (hperm.mem_iff.mpr hmem) with hm | hm
        · exact absurd (hkeep _ hm) (by simp [hb])
        · exact hm
      obtain ⟨s, t, rfl⟩ := List.append_of_mem hdmem
      refine ⟨KeyValues.listItems s ++ KeyValues.listItems t, List.Perm.trans ?_ hitems⟩
      have hd : KeyValues.listItems (s ++ (k', Value.list existing) :: t) =
          KeyValues.listItems s ++ (existing ++ KeyValues.listItems t) := by
        simp [KeyValues.listItems]
      rw [hd]
      simpa [List.append_assoc] using
        (List.perm_append_comm (l₁ := existing)
          (l₂ := KeyValues.listItems rootsE ++ KeyValues.listItems s)).append_right
          (KeyValues.listItems t)
  have hsub : ∀ r ∈ existing ++ KeyValues.listItems rootsE, r ∈ KeyValues.listItems roots :=
    fun r hr => hP.subset (List.mem_append_left _ hr)
  have hnd' : (existing ++ KeyValues.listItems rootsE).Nodup :=
    (hP.nodup_iff.mpr hnd).sublist (List.sublist_append_left _ _)
  have hshape : KeyValues.listItems ((loc, .list (ref :: existing)) :: rootsE) =
      ref :: (existing ++ KeyValues.listItems rootsE) := by
    simp [KeyValues.listItems]
  rw [hshape]
  refine ⟨List.nodup_cons.mpr ⟨fun hm => hfresh (hsub ref hm), hnd'⟩, fun r hr => ?_⟩
  rcases List.mem_cons.mp hr with rfl | hr'
  · exact .inl rfl
  · exact .inr (hsub r hr')

private theorem linkReplies.apply_exists {td : TypeDecls} {gs : Globals}
    (hDeclares : Model.Declares td gs) {comments : List Value}
    (hcTy : ∀ c ∈ comments, c.HasType td (.struct "Comment"))
    {sids : KeyValues} {fs : Value → Option Value}
    (hsids : KeyValues.Models td (.struct "ServerId") (.struct "CommentRef") sids fs)
    {rest : List Value} (hsub : ∀ c ∈ rest, c ∈ comments)
    (hparents : ∀ c ∈ rest, ∀ pid, c.field? "parent" = some (.option (some pid)) →
      (fs pid).isSome)
    {nodes roots : KeyValues} {fn fr : Value → Option Value}
    (hnodes : KeyValues.Models td (.struct "CommentRef") (.struct "CommentThread") nodes fn)
    (hroots : KeyValues.Models td (.ind "ThreadLocation") (.list (.struct "CommentRef")) roots fr)
    (hreg : ∀ sid ref, fs sid = some ref → (fn ref).isSome)
    (hlinked : NodesLinked comments fs fn)
    (hdist : ∀ c ∈ comments, ∀ c' ∈ comments, ∀ ref,
      c.field? "ref" = some ref → c'.field? "ref" = some ref → c = c')
    (hrestNodup : rest.Nodup) (hfresh : ChildrenFresh rest fn)
    (hrootsFresh : RootsFresh rest roots) :
    ∃ nodes' roots' fn' fr',
      linkReplies.Apply td gs [.hashmap sids, .list rest, threadsValue nodes sids roots]
        (threadsValue nodes' sids roots') ∧
      KeyValues.Models td (.struct "CommentRef") (.struct "CommentThread") nodes' fn' ∧
      KeyValues.Models td (.ind "ThreadLocation") (.list (.struct "CommentRef")) roots' fr' ∧
      LinkedFrom comments rest fs fn fr fn' fr' ∧
      (KeyValues.listItems roots').Nodup ∧
      (∀ r ∈ KeyValues.listItems roots', r ∈ KeyValues.listItems roots ∨
        ∃ c ∈ rest, c.field? "ref" = some r) := by
  induction rest generalizing nodes roots fn fr with
  | nil =>
    refine ⟨nodes, roots, fn, fr, ?_, hnodes, hroots,
      ⟨hlinked, fun _ => Iff.rfl, fun _ ch child h hc => ⟨ch, h, hc⟩,
        fun _ refs r h hr => ⟨refs, h, hr⟩, by simp, by simp,
        fun ref ch h => (hfresh ref ch h).1⟩, hrootsFresh.1, fun _ hr => .inl hr⟩
    refine .EApply _ (.cons "serverCommentIds" hsids.hashmapHasType
      (.cons "comments" (.list (by simp))
        (.cons "state0" (threadsValue_hasType hDeclares.toDeclaresTypes hnodes.hashmapHasType
          hsids.hashmapHasType hroots.hashmapHasType) .nil))) ?_
    exact Eval.Yields.listMatch_nil (.varRef (by yields_lookup)) (.varRef (by yields_lookup))
  | cons c rest ih =>
    have hcMem : c ∈ comments := hsub c List.mem_cons_self
    have hcTyC := hcTy c hcMem
    obtain ⟨ref, hrefField, hrefTy⟩ := Comment.hasType_ref hDeclares.toDeclaresTypes hcTyC
    have hargs : ArgsHaveType td linkReplies.parameters
        [.hashmap sids, .list (c :: rest), threadsValue nodes sids roots] :=
      .cons "serverCommentIds" hsids.hashmapHasType
        (.cons "comments" (.list fun w hw => hcTy w (hsub w hw))
          (.cons "state0" (threadsValue_hasType hDeclares.toDeclaresTypes hnodes.hashmapHasType
            hsids.hashmapHasType hroots.hashmapHasType) .nil))
    rcases Comment.parent_cases hDeclares.toDeclaresTypes hcTyC with hparentField | ⟨pid, hparentField⟩
    · -- a root comment: its ref joins the bucket its location keys
      obtain ⟨locv, hlocField, hlocvTy⟩ := Comment.hasType_location hDeclares.toDeclaresTypes hcTyC
      obtain ⟨loc, hlocOf, hlocTy, hlocApply⟩ :=
        CommentLocation.asThreadLocation.apply_exists hDeclares hlocvTy
      obtain ⟨roots1, fr1, existing, hroots1, hnewRoots, hfr1self, hfr1old, hfr1other,
          ⟨rootsE, rfl, herase⟩, hold⟩ :=
        linkReplies.eval_newRoots (gs := gs) (nodes := nodes) (sids := sids)
          hDeclares.toDeclaresTypes hroots hlocTy hrefTy hrefField
      -- the new root is fresh, so the roots stay duplicate-free and fresh for what is left
      have hrootsFresh1 : RootsFresh rest ((loc, .list (ref :: existing)) :: rootsE) := by
        obtain ⟨hnd, hnot⟩ := hrootsFresh
        obtain ⟨hnd1, hsub1⟩ := listItems_put herase
          (hold.imp_right fun h => by rw [hroots.lookup loc hlocTy, h]) hnd
          (fun hm => hnot ref hm c List.mem_cons_self hrefField)
        refine ⟨hnd1, fun r hr c' hc' hc'ref => ?_⟩
        rcases hsub1 r hr with rfl | hr'
        · obtain rfl : c' = c :=
            hdist c' (hsub c' (List.mem_cons_of_mem _ hc')) c hcMem r hc'ref hrefField
          exact (List.nodup_cons.mp hrestNodup).1 hc'
        · exact hnot r hr' c' (List.mem_cons_of_mem _ hc') hc'ref
      obtain ⟨nodes', roots', fn', fr', happly, hnodes', hroots', hpost, hrootsNodup', hfrom'⟩ :=
        ih (fun c' hc' => hsub c' (List.mem_cons_of_mem _ hc'))
          (fun c' hc' => hparents c' (List.mem_cons_of_mem _ hc')) hnodes hroots1 hreg hlinked
          hrestNodup.of_cons hfresh.tail hrootsFresh1
      have hsub1 := (listItems_put herase
          (hold.imp_right fun h => by rw [hroots.lookup loc hlocTy, h]) hrootsFresh.1
          (fun hm => hrootsFresh.2 ref hm c List.mem_cons_self hrefField)).2
      refine ⟨nodes', roots', fn', fr', ?_, hnodes', hroots', ?_, hrootsNodup', fun r hr => ?_⟩
      rotate_right
      · rcases hfrom' r hr with hr1 | ⟨c', hc', hc'r⟩
        · rcases hsub1 r hr1 with rfl | hr2
          · exact .inr ⟨c, List.mem_cons_self, hrefField⟩
          · exact .inl hr2
        · exact .inr ⟨c', List.mem_cons_of_mem _ hc', hc'r⟩
      · refine .EApply _ hargs ?_
        refine Eval.Yields.listMatch_cons (.varRef (by yields_lookup)) ?_
        refine .optionMatch_none (.structGet (.varRef (by yields_lookup)) hparentField) ?_
        refine .let_ (.app_global (by yields_lookup using hDeclares.asThreadLocation)
          (by yields_lookup) (.cons (.structGet (.varRef (by yields_lookup)) hlocField) .nil)
          (by exact hlocApply)) ?_
        refine .let_ (hnewRoots _ ⟨rfl, by simp [lgtm_env, linkReplies], by simp⟩) ?_
        refine .let_ (.structUpdate (.varRef (by yields_lookup))
          (.cons "locationRoots" (.varRef (by yields_lookup)) .nil)) ?_
        exact .app_global (by yields_lookup using hDeclares.linkReplies) (by yields_lookup)
          (.cons (.varRef (by yields_lookup)) (.cons (.varRef (by yields_lookup))
            (.cons (.varRef (by yields_lookup)) .nil)))
          (by exact happly)
      · refine ⟨hpost.linked, hpost.keys, hpost.childKeep, ?_, ?_, ?_, hpost.childrenNodup⟩
        · intro l refs r hl hr
          by_cases hll : l = loc
          · subst hll
            obtain rfl : refs = existing := by simpa using hfr1old _ hl
            exact hpost.rootKeep l (ref :: refs) r hfr1self (List.mem_cons_of_mem _ hr)
          · exact hpost.rootKeep l refs r (by rw [hfr1other l hll]; exact hl) hr
        · intro c' hc' r pid' hr hp
          rcases List.mem_cons.mp hc' with rfl | hc''
          · exact absurd (hparentField.symm.trans hp) (by simp)
          · exact hpost.childOf c' hc'' r pid' hr hp
        · intro c' hc' r l hr hp hl
          rcases List.mem_cons.mp hc' with rfl | hc''
          · obtain rfl : ref = r := Option.some.inj (hrefField.symm.trans hr)
            obtain rfl : loc = l := by
              refine Option.some.inj (Eq.trans ?_ hl)
              simp [Comment.threadLoc?, hlocField, hlocOf]
            exact hpost.rootKeep loc (ref :: existing) ref hfr1self (by simp)
          · exact hpost.rootOf c' hc'' r l hr hp hl
    · -- a reply: its ref joins the children of the node its parent resolves to
      have hpidTy := Comment.hasType_parent hDeclares.toDeclaresTypes hcTyC hparentField
      obtain ⟨pref, hfsp⟩ :=
        Option.isSome_iff_exists.mp (hparents c List.mem_cons_self pid hparentField)
      have hprefTy : pref.HasType td (.struct "CommentRef") := hsids.valueHasType hpidTy hfsp
      obtain ⟨pnode, hpnode⟩ := Option.isSome_iff_exists.mp (hreg pid pref hfsp)
      obtain ⟨ch, rfl, hch⟩ := hlinked pref pnode hpnode
      have hpnodeTy : (nodeValue pref ch).HasType td (.struct "CommentThread") :=
        hnodes.valueHasType hprefTy hpnode
      have hchTy : ∀ w ∈ ch, w.HasType td (.struct "CommentRef") := by
        obtain ⟨w', hw', hw'Ty⟩ := Value.hasType_field hpnodeTy hDeclares.commentThread
          (f := "children") (t := .list (.struct "CommentRef")) rfl
        have hfield : (nodeValue pref ch).field? "children" = some (Value.list ch) := rfl
        obtain rfl : w' = .list ch := (Option.some.inj (hfield.symm.trans hw')).symm
        cases hw'Ty with
        | list hall => exact hall
      have hnewNodeTy : (nodeValue pref (ref :: ch)).HasType td (.struct "CommentThread") := by
        refine nodeValue_hasType hDeclares.toDeclaresTypes hprefTy fun w hw => ?_
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact hrefTy
        · exact hchTy w hw'
      obtain ⟨nodesE, fn1, herase, hnodes1, hfn1self, hfn1other⟩ :=
        hnodes.put hDeclares.keyTyCommentRef hprefTy hnewNodeTy
      have hreg1 : ∀ sid r, fs sid = some r → (fn1 r).isSome := by
        intro sid r h
        by_cases hr : r = pref
        · rw [hr, hfn1self]
          rfl
        · rw [hfn1other r hr]
          exact hreg sid r h
      have hfresh1 : ChildrenFresh rest fn1 := by
        intro r ch0 h
        by_cases hr : r = pref
        · subst hr
          obtain rfl : ch0 = ref :: ch :=
            nodeValue_children_inj (Option.some.inj (h.symm.trans hfn1self))
          obtain ⟨hnd, hnot⟩ := hfresh r ch hpnode
          refine ⟨List.nodup_cons.mpr ⟨fun hmem => hnot ref hmem c List.mem_cons_self hrefField,
            hnd⟩, fun child hchild c' hc' hc'ref => ?_⟩
          rcases List.mem_cons.mp hchild with rfl | hchild'
          · obtain rfl : c' = c :=
              hdist c' (hsub c' (List.mem_cons_of_mem _ hc')) c hcMem child hc'ref hrefField
            exact (List.nodup_cons.mp hrestNodup).1 hc'
          · exact hnot child hchild' c' (List.mem_cons_of_mem _ hc') hc'ref
        · rw [hfn1other r hr] at h
          exact hfresh.tail r ch0 h
      have hlinked1 : NodesLinked comments fs fn1 := by
        intro r node h
        by_cases hr : r = pref
        · subst hr
          obtain rfl : node = nodeValue r (ref :: ch) := Option.some.inj (h.symm.trans hfn1self)
          refine ⟨ref :: ch, rfl, fun child hchild => ?_⟩
          rcases List.mem_cons.mp hchild with rfl | hchild'
          · exact ⟨c, hcMem, pid, hrefField, hparentField, hfsp⟩
          · exact hch child hchild'
        · rw [hfn1other r hr] at h
          exact hlinked r node h
      obtain ⟨nodes', roots', fn', fr', happly, hnodes', hroots', hpost, hrootsNodup', hfrom'⟩ :=
        ih (fun c' hc' => hsub c' (List.mem_cons_of_mem _ hc'))
          (fun c' hc' => hparents c' (List.mem_cons_of_mem _ hc')) hnodes1 hroots hreg1 hlinked1
          hrestNodup.of_cons hfresh1 hrootsFresh.tail
      refine ⟨nodes', roots', fn', fr', ?_, hnodes', hroots', ?_, hrootsNodup', fun r hr => ?_⟩
      rotate_right
      · exact (hfrom' r hr).imp_right fun ⟨c', hc', hc'r⟩ => ⟨c', List.mem_cons_of_mem _ hc', hc'r⟩
      · refine .EApply _ hargs ?_
        refine Eval.Yields.listMatch_cons (.varRef (by yields_lookup)) ?_
        refine .optionMatch_some (.structGet (.varRef (by yields_lookup)) hparentField) ?_
        refine .let_ (.optionMatch_some
          (.hashmapGet (.varRef (by yields_lookup)) (.varRef (by yields_lookup))
            (by rw [hsids.lookup pid hpidTy, hfsp])) (.varRef (by yields_lookup))) ?_
        refine .let_ (.optionMatch_some
          (.hashmapGet (.structGet (.varRef (by yields_lookup)) rfl) (.varRef (by yields_lookup))
            (by rw [hnodes.lookup pref hprefTy, hpnode])) (.varRef (by yields_lookup))) ?_
        refine .let_ (.structUpdate (.varRef (by yields_lookup))
          (.cons "commentTreeNodes"
            (.hashmapPut (.structGet (.varRef (by yields_lookup)) rfl)
              (.varRef (by yields_lookup))
              (.app_global (by yields_lookup using hDeclares.addChild) (by yields_lookup)
                (.cons (.varRef (by yields_lookup))
                  (.cons (.structGet (.varRef (by yields_lookup)) hrefField) .nil))
                (by exact CommentThread.addChild.apply_of_node hpnodeTy hrefTy))
              herase) .nil)) ?_
        exact .app_global (by yields_lookup using hDeclares.linkReplies) (by yields_lookup)
          (.cons (.varRef (by yields_lookup)) (.cons (.varRef (by yields_lookup))
            (.cons (.varRef (by yields_lookup)) .nil)))
          (by exact happly)
      · refine ⟨hpost.linked, ?_, ?_, hpost.rootKeep, ?_, ?_, hpost.childrenNodup⟩
        · intro r
          refine Iff.trans ?_ (hpost.keys r)
          by_cases hr : r = pref
          · subst hr
            simp [hfn1self, hpnode]
          · rw [hfn1other r hr]
        · intro r ch0 child h hchild
          by_cases hr : r = pref
          · subst hr
            obtain rfl : ch0 = ch := nodeValue_children_inj (Option.some.inj (h.symm.trans hpnode))
            exact hpost.childKeep r (ref :: ch0) child hfn1self (List.mem_cons_of_mem _ hchild)
          · exact hpost.childKeep r ch0 child (by rw [hfn1other r hr]; exact h) hchild
        · intro c' hc' r pid' hr hp
          rcases List.mem_cons.mp hc' with rfl | hc''
          · obtain rfl : ref = r := Option.some.inj (hrefField.symm.trans hr)
            obtain rfl : pid = pid' := by simpa using hparentField.symm.trans hp
            obtain ⟨ch', h1, h2⟩ := hpost.childKeep pref (ref :: ch) ref hfn1self (by simp)
            exact ⟨pref, ch', hfsp, h1, h2⟩
          · exact hpost.childOf c' hc'' r pid' hr hp
        · intro c' hc' r l hr hp hl
          rcases List.mem_cons.mp hc' with rfl | hc''
          · exact absurd (hparentField.symm.trans hp) (by simp)
          · exact hpost.rootOf c' hc'' r l hr hp hl

/-! ## Reading a map at a key nothing says is a key

Every clause of `CommentThreads.WellFormed` quantifies over the `Value`s a pool could be read at, not
only over the well-typed ones, where everything above is stated of a key of the key type.  What
closes the gap is that a `CommentRef` is *rigid*: `Value.beq?` answers `true` against it only for the
value itself, so a read that found something was at a key the map holds — and the map holds
`CommentRef`s. -/

/-- An extraction that left nothing behind was from the one-field list holding what it found. -/
theorem FieldValues.extract?_eq_some_nil {f : FieldName} {fbs : FieldValues} {b : Value}
    (h : FieldValues.extract? f fbs = some (b, [])) : fbs = [(f, b)] := by
  cases fbs with
  | nil => simp [FieldValues.extract?] at h
  | cons q fvs =>
    obtain ⟨g, w⟩ := q
    rw [FieldValues.extract?] at h
    split at h
    · next hfg =>
      obtain rfl : f = g := by simpa using hfg
      obtain ⟨rfl, rfl⟩ : w = b ∧ fvs = [] := by simpa using h
      rfl
    · exfalso
      cases hrec : FieldValues.extract? f fvs with
      | none => rw [hrec] at h; simp at h
      | some p => rw [hrec] at h; simp at h

/-- A `true` comparison against a struct value of one `string` field identifies the value it was
compared with.

`Value.KeyTy` is the same answer between two values *of the key type*; this asks nothing of the
second value, which is what the clauses of `CommentThreads.WellFormed` need.  It holds because such
a value has one shape all the way down: the comparison matching its one field by name, and the
fields left over being none, is the other value being it. -/
theorem Value.eq_of_beq?_struct_string {name : String} {f : FieldName} {s : String} {b : Value}
    (h : Value.beq? (.struct name [(f, .string s)]) b = some true) :
    b = .struct name [(f, .string s)] := by
  cases b with
  | struct m fbs =>
    rw [Value.beq?] at h
    split at h
    · next hnm =>
      obtain rfl : name = m := by simpa using hnm
      rw [Value.beqFields?] at h
      split at h
      · rename_i w rest hex
        split at h
        · rename_i x y hb hy
          obtain ⟨rfl, rfl⟩ : x = true ∧ y = true := by simpa using h
          obtain rfl : rest = [] := by
            cases rest with
            | nil => rfl
            | cons q qs => simp [Value.beqFields?] at hy
          obtain rfl : w = Value.string s := by
            cases w with
            | string t =>
              obtain rfl : s = t := by simpa [Value.beq?] using hb
              rfl
            | _ => simp [Value.beq?] at hb
          rw [FieldValues.extract?_eq_some_nil hex]
        · simp at h
      · simp at h
    · simp at h
  | _ => simp [Value.beq?] at h

/-- So a `CommentRef` is rigid. -/
theorem CommentRef.eq_of_beq? {td : TypeDecls} (hd : Model.DeclaresTypes td) (a b : Value)
    (ha : a.HasType td (.struct "CommentRef")) (h : Value.beq? a b = some true) : a = b := by
  obtain ⟨s, rfl⟩ := Value.eq_struct_string_of_hasType hd.commentRef rfl ha
  exact (Value.eq_of_beq?_struct_string h).symm

/-- And so is a `ServerId`. -/
theorem ServerId.eq_of_beq? {td : TypeDecls} (hd : Model.DeclaresTypes td) (a b : Value)
    (ha : a.HasType td (.struct "ServerId")) (h : Value.beq? a b = some true) : a = b := by
  obtain ⟨s, rfl⟩ := Value.eq_struct_string_of_hasType hd.serverId rfl ha
  exact (Value.eq_of_beq?_struct_string h).symm

/-- A lookup that found something was at a key of the key type, provided the key type is rigid: the
comparison that answered `true` was against a key the map holds. -/
theorem KeyValues.keyHasType_of_lookup? {td : TypeDecls} {kt : Ty} {kvs : KeyValues}
    (hrigid : ∀ a b, a.HasType td kt → Value.beq? a b = some true → a = b)
    (hkeys : ∀ p ∈ kvs, p.1.HasType td kt) {k v : Value}
    (hl : KeyValues.lookup? kvs k = some (some v)) : k.HasType td kt := by
  induction kvs with
  | nil => simp [KeyValues.lookup?] at hl
  | cons p kvs ih =>
    obtain ⟨a, w⟩ := p
    have ha := hkeys (a, w) List.mem_cons_self
    rw [KeyValues.lookup?] at hl
    split at hl
    · rename_i hb
      exact hrigid a k ha hb ▸ ha
    · exact ih (fun q hq => hkeys q (List.mem_cons_of_mem _ hq)) hl
    · simp at hl

/-- A node read out of a written-out pool was read at a `CommentRef`, and so at the key the map
models. -/
theorem node?_threadsValue_eq {td : TypeDecls} {nodes sids roots : KeyValues}
    {fn : Value → Option Value} (hd : Model.DeclaresTypes td)
    (hn : KeyValues.Models td (.struct "CommentRef") (.struct "CommentThread") nodes fn)
    {ref node : Value}
    (h : CommentThreads.node? (threadsValue nodes sids roots) ref = some node) :
    ref.HasType td (.struct "CommentRef") ∧ fn ref = some node := by
  have hfield : (threadsValue nodes sids roots).field? "commentTreeNodes" =
      some (.hashmap nodes) := rfl
  have hl : KeyValues.lookup? nodes ref = some (some node) := by
    simp only [CommentThreads.node?, Value.lookupField?, hfield] at h
    simpa [Option.join_eq_some_iff] using h
  have href := KeyValues.keyHasType_of_lookup? (CommentRef.eq_of_beq? hd) hn.keys hl
  exact ⟨href, by rw [← node?_threadsValue (sids := sids) (roots := roots) hn href]; exact h⟩

/-! ## The rank that makes the child links well founded

`CommentThreads.WellFormed.childEdgeWf` is the clause the shallow model's `hAllCommentTreeNodesAreLive`
reachability development pays for, and it is paid for here the same way: by `parentsCreatedBefore`.
A child link runs from a comment's parent to the comment, and the parent was created strictly
earlier, so "how much later than the batch's last comment this node's comment was created" decreases
along every link.

Total, as `refLe` (Properties/Sorted.lean) is and for the same reason —
`CommentThreads.wellFounded_childEdge_of_rank` needs a function — and `refsDistinguish` is what makes
the junk answers unreachable where it is spent. -/

/-- The timestamp a comment records, and `0` where it records none. -/
def CommentBatch.timestamp (c : Value) : Int :=
  match c.field? "createdTimestamp" with
  | some (.int i) => i
  | _ => 0

/-- A timestamp no comment of the batch is later than. -/
def CommentBatch.timeBound (comments : List Value) : Int :=
  comments.foldr (fun c b => max (CommentBatch.timestamp c) b) 0

theorem CommentBatch.timestamp_le_timeBound {comments : List Value} {c : Value} (hc : c ∈ comments) :
    CommentBatch.timestamp c ≤ CommentBatch.timeBound comments := by
  induction comments with
  | nil => simp at hc
  | cons a rest ih =>
    rcases List.mem_cons.mp hc with rfl | hc'
    · simp only [CommentBatch.timeBound, List.foldr_cons]
      omega
    · have := ih hc'
      simp only [CommentBatch.timeBound, List.foldr_cons] at this ⊢
      omega

/-- The timestamp the batch records for the comment with ref `ref`. -/
noncomputable def CommentBatch.refTimestamp (comments : List Value) (ref : Value) : Int :=
  open Classical in
  match comments.find? (fun c => decide (c.field? "ref" = some ref)) with
  | some c => CommentBatch.timestamp c
  | none => 0

theorem CommentBatch.refTimestamp_eq {comments : List Value} {c ref : Value} (hc : c ∈ comments)
    (href : c.field? "ref" = some ref)
    (hdist : ∀ a ∈ comments, ∀ b ∈ comments, ∀ r,
      a.field? "ref" = some r → b.field? "ref" = some r → a = b) :
    CommentBatch.refTimestamp comments ref = CommentBatch.timestamp c := by
  classical
  rw [CommentBatch.refTimestamp]
  cases hfind : comments.find? (fun x => decide (x.field? "ref" = some ref)) with
  | none =>
    exfalso
    have hnone := List.find?_eq_none.mp hfind c hc
    simp [href] at hnone
  | some c₀ =>
    obtain rfl : c₀ = c :=
      hdist c₀ (List.mem_of_find?_eq_some hfind) c hc ref
        (by simpa using List.find?_some hfind) href
    rfl

/-- The rank: how much later than the batch's last comment the comment at this node was created.
A node whose `value` names no comment of the batch ranks at the bound, which is a case no registered
node is in. -/
noncomputable def CommentBatch.nodeRank (comments : List Value) (node : Value) : Nat :=
  match node.field? "value" with
  | some ref => (CommentBatch.timeBound comments - CommentBatch.refTimestamp comments ref).toNat
  | none => 0

theorem CommentBatch.nodeRank_nodeValue {comments : List Value} {ref : Value}
    {children : List Value} :
    CommentBatch.nodeRank comments (nodeValue ref children) =
      (CommentBatch.timeBound comments - CommentBatch.refTimestamp comments ref).toNat := rfl

/-- The thread location a well-typed comment's own location names is a `ThreadLocation`: what a read
of `locationRoots` at it needs, since a map read is only answered at a key of the key type. -/
theorem Comment.hasType_threadLoc {td : TypeDecls} {gs : Globals}
    (hDeclares : Model.Declares td gs) {c loc : Value}
    (hc : c.HasType td (.struct "Comment")) (h : Comment.threadLoc? c = some loc) :
    loc.HasType td (.ind "ThreadLocation") := by
  obtain ⟨locv, hlocField, hlocvTy⟩ := Comment.hasType_location hDeclares.toDeclaresTypes hc
  obtain ⟨l, hl, hlTy, -⟩ := CommentLocation.asThreadLocation.apply_exists hDeclares hlocvTy
  obtain rfl : loc = l := by
    simp only [Comment.threadLoc?, hlocField, Option.bind_some] at h
    exact Option.some.inj (h.symm.trans hl)
  exact hlTy

/-! ## Every comment is in a thread

`hasNode` says a comment has a node; this says the node is part of a *tree* — reachable from a thread
root by following child links, which is `CommentThread.HasRef` (Properties/Sorted.lean).  It is the
counterpart of the shallow model's `hAllCommentTreeNodesAreLive`, and it is proved the way that one
is: by induction on how much later than the batch's earliest comment a comment was created, a reply's
parent being earlier and so already reachable. -/

/-- A timestamp no comment of the batch is earlier than. -/
def CommentBatch.timeFloor (comments : List Value) : Int :=
  comments.foldr (fun c b => min (CommentBatch.timestamp c) b) 0

theorem CommentBatch.timeFloor_le_timestamp {comments : List Value} {c : Value}
    (hc : c ∈ comments) : CommentBatch.timeFloor comments ≤ CommentBatch.timestamp c := by
  induction comments with
  | nil => simp at hc
  | cons a rest ih =>
    rcases List.mem_cons.mp hc with rfl | hc'
    · simp only [CommentBatch.timeFloor, List.foldr_cons]
      omega
    · have := ih hc'
      simp only [CommentBatch.timeFloor, List.foldr_cons] at this ⊢
      omega

/-- A ref one child link below a ref of a thread is itself a ref of that thread.

An induction over `CommentThread.HasRef`: at a child the new link goes below the old one, and at the
root the node *is* the node of the ref it names — which is what `hreg` is for, every node the pool
holds being the node of its own key (`hshape`). -/
theorem CommentThread.hasRef_of_child {threads : Value}
    (hshape : ∀ ref node, CommentThreads.node? threads ref = some node →
      ∃ ch, node = nodeValue ref ch)
    {t a b bnode : Value} {ch : List Value}
    (hhas : CommentThread.HasRef threads t a)
    (hreg : ∃ tref, CommentThreads.node? threads tref = some t)
    (hnode : CommentThreads.node? threads a = some (nodeValue a ch)) (hb : b ∈ ch)
    (hbnode : CommentThreads.node? threads b = some bnode) :
    CommentThread.HasRef threads t b := by
  obtain ⟨chb, rfl⟩ := hshape b bnode hbnode
  induction hhas with
  | @root thread r hvalue =>
    obtain ⟨tref, htref⟩ := hreg
    obtain ⟨cht, rfl⟩ := hshape tref thread htref
    obtain rfl : r = tref := by
      simpa [nodeValue, Value.field?, List.lookup_cons] using hvalue.symm
    obtain rfl : cht = ch := by
      simpa [nodeValue] using Option.some.inj (htref.symm.trans hnode)
    exact .child rfl hb hbnode (.root rfl)
  | @child thread childRef childNode r childRefs hchildField hmem hchildNode hrest ih =>
    exact .child hchildField hmem hchildNode (ih ⟨childRef, hchildNode⟩ hnode)

/-- Every comment of the batch is a comment of the thread rooted at one of the thread roots.

Stated of any pool with the four facts the assembly gives it, so that the strong induction is written
once and the final theorem spends it as one step. -/
private theorem reachable_of_assembled {td : TypeDecls} {comments : List Value} {threads : Value}
    (hd : Model.DeclaresTypes td) (hBatch : CommentBatch.WellFormed td comments)
    (hshape : ∀ ref node, CommentThreads.node? threads ref = some node →
      ∃ ch, node = nodeValue ref ch)
    (hhasNode : ∀ c ∈ comments, ∀ ref, c.field? "ref" = some ref →
      ∃ ch, CommentThreads.node? threads ref = some (nodeValue ref ch))
    (hreply : ∀ c ∈ comments, ∀ ref pid, c.field? "ref" = some ref →
      c.field? "parent" = some (.option (some pid)) →
      ∃ c' ∈ comments, ∃ pref ch, c'.field? "backendId" = some (.option (some pid)) ∧
        c'.field? "ref" = some pref ∧
        CommentThreads.node? threads pref = some (nodeValue pref ch) ∧ ref ∈ ch)
    (hroot : ∀ c ∈ comments, ∀ ref, c.field? "ref" = some ref →
      c.field? "parent" = some (.option none) →
      ∃ loc refs, CommentThreads.rootsAt? threads loc = some (.list refs) ∧ ref ∈ refs) :
    ∀ c ∈ comments, ∀ ref, c.field? "ref" = some ref →
      ∃ loc refs root node, CommentThreads.rootsAt? threads loc = some (.list refs) ∧
        root ∈ refs ∧ CommentThreads.node? threads root = some node ∧
        CommentThread.HasRef threads node ref := by
  suffices h : ∀ n, ∀ c ∈ comments,
      (CommentBatch.timestamp c - CommentBatch.timeFloor comments).toNat = n →
      ∀ ref, c.field? "ref" = some ref →
        ∃ loc refs root node, CommentThreads.rootsAt? threads loc = some (.list refs) ∧
          root ∈ refs ∧ CommentThreads.node? threads root = some node ∧
          CommentThread.HasRef threads node ref by
    intro c hc ref href
    exact h _ c hc rfl ref href
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro c hc hn ref href
    rcases Comment.parent_cases hd (hBatch.hasType c hc) with hparent | ⟨pid, hparent⟩
    · -- a root comment is reachable from itself
      obtain ⟨loc, refs, hrefs, hmem⟩ := hroot c hc ref href hparent
      obtain ⟨ch, hnode⟩ := hhasNode c hc ref href
      exact ⟨loc, refs, ref, nodeValue ref ch, hrefs, hmem, hnode, .root rfl⟩
    · -- and a reply is one link below its parent, which was created earlier
      obtain ⟨c', hc', pref, pch, hb, hpr, hpnode, hmemch⟩ := hreply c hc ref pid href hparent
      obtain ⟨i, hi⟩ := Comment.hasType_createdTimestamp hd (hBatch.hasType c hc)
      obtain ⟨j, hj⟩ := Comment.hasType_createdTimestamp hd (hBatch.hasType c' hc')
      have hlt : j < i := hBatch.parentsCreatedBefore c hc pid i hparent hi c' hc' j hb hj
      have hfloor := CommentBatch.timeFloor_le_timestamp hc'
      have hts : CommentBatch.timestamp c = i := by simp [CommentBatch.timestamp, hi]
      have hts' : CommentBatch.timestamp c' = j := by simp [CommentBatch.timestamp, hj]
      rw [hts'] at hfloor
      obtain ⟨loc, refs, root, rnode, hrefs, hmem, hrnode, hhas⟩ :=
        ih (j - CommentBatch.timeFloor comments).toNat (by rw [← hn, hts]; omega) c' hc'
          (by rw [hts']) pref hpr
      obtain ⟨ch, hrefNode⟩ := hhasNode c hc ref href
      exact ⟨loc, refs, root, rnode, hrefs, hmem, hrnode,
        CommentThread.hasRef_of_child hshape hhas ⟨root, hrnode⟩ hpnode hmemch hrefNode⟩

/-! ## The theorem

`assembleCommentTrees` is the two walks in sequence, started at the empty pool; everything they answer for is already proved of the walks, and
what is left here is to start them — the empty pool models the empty map — and to read the clauses of
`CommentThreads.WellFormed` off `NodesLinked`. -/

/-- What `assembleCommentTrees` answers with, said of the pool it answers with: it is well formed,
every comment of the batch has a node in it, every reply is a child of the node of the comment its
`parent` names, every child in it is such a reply, and every root comment is a thread root at its
location.

`replyIsChild` and `childIsReply` are the two directions of "the pool respects the structure the
batch implies": no parent link the batch records is missing from the pool, and no child in the pool
is one the batch does not record.  `hasNode` and `reachableFromRoot` are the two readings of "every
comment of the batch is in the result": it has a node, and that node is part of a tree.

The location in `rootAtLocation` is `Comment.threadLoc?`, the `ThreadLocation` the comment's own
location names; `CommentLocation.asThreadLocation.eq_threadLocOf` is what reads that off a call to
the declaration the body actually makes. -/
structure CommentThreads.AssembledFrom (td : TypeDecls) (comments : List Value) (threads : Value) :
    Prop where
  wellFormed : CommentThreads.WellFormed td threads
  hasNode : ∀ c ∈ comments, ∀ ref, c.field? "ref" = some ref →
    ∃ node, CommentThreads.node? threads ref = some node
  replyIsChild : ∀ c ∈ comments, ∀ ref pid, c.field? "ref" = some ref →
    c.field? "parent" = some (.option (some pid)) →
    ∃ c' ∈ comments, ∃ pref node children,
      c'.field? "backendId" = some (.option (some pid)) ∧ c'.field? "ref" = some pref ∧
        CommentThreads.node? threads pref = some node ∧
        node.field? "children" = some (.list children) ∧ ref ∈ children
  childIsReply : ∀ ref node children child, CommentThreads.node? threads ref = some node →
    node.field? "children" = some (.list children) → child ∈ children →
    ∃ c ∈ comments, ∃ pid, c.field? "ref" = some child ∧
      c.field? "parent" = some (.option (some pid)) ∧
      ∃ c' ∈ comments, c'.field? "backendId" = some (.option (some pid)) ∧
        c'.field? "ref" = some ref
  rootAtLocation : ∀ c ∈ comments, ∀ ref loc, c.field? "ref" = some ref →
    c.field? "parent" = some (.option none) → Comment.threadLoc? c = some loc →
    ∃ refs, CommentThreads.rootsAt? threads loc = some (.list refs) ∧ ref ∈ refs
  /-- And every comment of the batch is in a thread: a comment of the tree rooted at one of the
  thread roots `locationRoots` records.  `hasNode` says a comment has a node; this says the node is
  part of a tree. -/
  reachableFromRoot : ∀ c ∈ comments, ∀ ref, c.field? "ref" = some ref →
    ∃ loc refs root node, CommentThreads.rootsAt? threads loc = some (.list refs) ∧ root ∈ refs ∧
      CommentThreads.node? threads root = some node ∧ CommentThread.HasRef threads node ref
  /-- Every node is the node of a comment of the batch. -/
  nodeIsComment : ∀ ref node, CommentThreads.node? threads ref = some node →
    ∃ c ∈ comments, c.field? "ref" = some ref
  /-- Every root the pool records has a node. -/
  rootsRegistered : CommentThreads.RootsRegistered threads

/-- A call to `assembleCommentTrees` on a batch the checks accept has a value, and the value is a
pool assembled from that batch.

That the call has a value at all is what the three `unreachable`s cost: `Eval` has no rule for the
form, so this is where `backendIds` and `parentsInBatch` are spent.  `refsDistinguish` and
`parentsCreatedBefore` are spent on `CommentThreads.WellFormed.childEdgeWf` alone, through the rank
above. -/
theorem assembleCommentTrees.apply_exists {td : TypeDecls} {gs : Globals}
    (hDeclares : Model.Declares td gs) {comments : List Value}
    (hBatch : CommentBatch.WellFormed td comments) :
    ∃ threads, assembleCommentTrees.Apply td gs [.list comments] threads ∧
      CommentThreads.AssembledFrom td comments threads := by
  have hemptyTy : ∀ (kt vt : Ty), (Value.hashmap []).HasType td (.hashmap kt vt) :=
    fun _ _ => .hashmap (by simp) (by simp)
  -- the first walk: a childless node and a server id per comment
  obtain ⟨nodes1, sids1, fn1, fs1, hregApply, hnodes1, hsids1, hregPost⟩ :=
    registerServerCommentIds.apply_exists hDeclares (roots := []) (hemptyTy _ _)
      hBatch.hasType hBatch.backendIds .empty .empty
  -- which leaves the second walk what it needs: a node per registered server id, and nodes that are
  -- childless and so trivially linked
  have hparents : ∀ c ∈ comments, ∀ pid, c.field? "parent" = some (.option (some pid)) →
      (fs1 pid).isSome := by
    intro c hc pid hp
    obtain ⟨c', hc', hb⟩ := hBatch.parentsInBatch c hc pid hp
    exact hregPost.sidOf c' hc' pid hb
  have hreg1 : ∀ sid ref, fs1 sid = some ref → (fn1 ref).isSome := by
    intro sid ref h
    rcases hregPost.sidFrom sid ref h with ⟨c, hc, -, href⟩ | h'
    · rw [hregPost.nodeOf c hc ref href]
      rfl
    · exact absurd h' (by simp)
  have hlinked1 : NodesLinked comments fs1 fn1 := by
    intro ref node h
    rcases hregPost.nodeShape ref node h with rfl | h'
    · exact ⟨[], rfl, by simp⟩
    · exact absurd h' (by simp)
  -- the second walk: the children and the thread roots
  obtain ⟨nodes2, roots2, fn2, fr2, hlinkApply, hnodes2, hroots2, hlinkPost, hrootsNodup2,
      hrootsFrom2⟩ :=
    linkReplies.apply_exists hDeclares hBatch.hasType hsids1 (fun c hc => hc) hparents hnodes1
      .empty hreg1 hlinked1 hBatch.refsDistinguish hBatch.nodup (by
        intro ref ch h
        rcases hregPost.nodeShape ref _ h with h' | h'
        · obtain rfl : ch = [] := nodeValue_children_inj h'
          simp
        · exact absurd h' (by simp)) (by simp [RootsFresh, KeyValues.listItems])
  -- what a node read out of the pool is
  have hread : ∀ ref node,
      CommentThreads.node? (threadsValue nodes2 sids1 roots2) ref = some node →
      ref.HasType td (.struct "CommentRef") ∧ ∃ ch, node = nodeValue ref ch ∧
        ∀ child ∈ ch, ∃ c ∈ comments, ∃ pid, c.field? "ref" = some child ∧
          c.field? "parent" = some (.option (some pid)) ∧ fs1 pid = some ref := by
    intro ref node h
    obtain ⟨href, hfn⟩ := node?_threadsValue_eq hDeclares.toDeclaresTypes hnodes2 h
    exact ⟨href, hlinkPost.linked ref node hfn⟩
  -- and that every comment of the batch has one
  have hhasNode : ∀ c ∈ comments, ∀ ref, c.field? "ref" = some ref → ∃ ch,
      CommentThreads.node? (threadsValue nodes2 sids1 roots2) ref = some (nodeValue ref ch) := by
    intro c hc ref href
    obtain ⟨ref', href', hrefTy⟩ :=
      Comment.hasType_ref hDeclares.toDeclaresTypes (hBatch.hasType c hc)
    obtain rfl : ref = ref' := Option.some.inj (href.symm.trans href')
    obtain ⟨node, hnode⟩ := Option.isSome_iff_exists.mp
      ((hlinkPost.keys ref).mp (by rw [hregPost.nodeOf c hc ref href]; rfl))
    obtain ⟨ch, rfl, -⟩ := hlinkPost.linked ref node hnode
    exact ⟨ch, by rw [node?_threadsValue hnodes2 hrefTy]; exact hnode⟩
  -- a child's parent key is the ref of the comment whose server id it resolved
  have hchildIsReply : ∀ ref node children child,
      CommentThreads.node? (threadsValue nodes2 sids1 roots2) ref = some node →
      node.field? "children" = some (.list children) → child ∈ children →
      ∃ c ∈ comments, ∃ pid, c.field? "ref" = some child ∧
        c.field? "parent" = some (.option (some pid)) ∧
        ∃ c' ∈ comments, c'.field? "backendId" = some (.option (some pid)) ∧
          c'.field? "ref" = some ref := by
    intro ref node children child h hch hchild
    obtain ⟨-, ch, rfl, hchild'⟩ := hread ref node h
    obtain rfl : children = ch := by simpa [nodeValue, Value.field?, List.lookup_cons] using hch.symm
    obtain ⟨c, hc, pid, hcref, hcparent, hfsp⟩ := hchild' child hchild
    rcases hregPost.sidFrom pid ref hfsp with ⟨c', hc', hb, hr⟩ | h'
    · exact ⟨c, hc, pid, hcref, hcparent, c', hc', hb, hr⟩
    · exact absurd h' (by simp)
  -- every reply is a child of the node its parent's server id resolves to
  have hreplyNode : ∀ c ∈ comments, ∀ ref pid, c.field? "ref" = some ref →
      c.field? "parent" = some (.option (some pid)) →
      ∃ c' ∈ comments, ∃ pref ch, c'.field? "backendId" = some (.option (some pid)) ∧
        c'.field? "ref" = some pref ∧
        CommentThreads.node? (threadsValue nodes2 sids1 roots2) pref =
          some (nodeValue pref ch) ∧ ref ∈ ch := by
    intro c hc ref pid href hparent
    obtain ⟨pref, ch, hfsp, hnode, hmem⟩ := hlinkPost.childOf c hc ref pid href hparent
    obtain ⟨c', hc', hb, hr⟩ : ∃ c' ∈ comments,
        c'.field? "backendId" = some (.option (some pid)) ∧ c'.field? "ref" = some pref := by
      rcases hregPost.sidFrom pid pref hfsp with ⟨c', hc', hb, hr⟩ | h'
      · exact ⟨c', hc', hb, hr⟩
      · exact absurd h' (by simp)
    refine ⟨c', hc', pref, ch, hb, hr, ?_, hmem⟩
    rw [node?_threadsValue hnodes2 (hsids1.valueHasType
      (Comment.hasType_parent hDeclares.toDeclaresTypes (hBatch.hasType c hc) hparent) hfsp)]
    exact hnode
  -- and every root comment is a thread root at the location its own location names
  have hrootNode : ∀ c ∈ comments, ∀ ref, c.field? "ref" = some ref →
      c.field? "parent" = some (.option none) → ∃ loc refs,
        CommentThreads.rootsAt? (threadsValue nodes2 sids1 roots2) loc = some (.list refs) ∧
          ref ∈ refs := by
    intro c hc ref href hparent
    obtain ⟨locv, hlocField, hlocvTy⟩ :=
      Comment.hasType_location hDeclares.toDeclaresTypes (hBatch.hasType c hc)
    obtain ⟨l, hl, hlTy, -⟩ := CommentLocation.asThreadLocation.apply_exists hDeclares hlocvTy
    have hthreadLoc : Comment.threadLoc? c = some l := by
      simp [Comment.threadLoc?, hlocField, hl]
    obtain ⟨refs, hrefs, hmem⟩ := hlinkPost.rootOf c hc ref l href hparent hthreadLoc
    exact ⟨l, refs, by rw [rootsAt?_threadsValue hroots2 hlTy]; exact hrefs, hmem⟩
  refine ⟨threadsValue nodes2 sids1 roots2, ?_, ?_, ?_, ?_, hchildIsReply, ?_, ?_, ?_, ?_⟩
  · -- the two calls `assembleCommentTrees` makes
    refine .EApply _ (.cons "comments" (.list hBatch.hasType) .nil) ?_
    refine Eval.Yields.let_ (.structNew (.cons "commentTreeNodes" .hashmapEmpty
      (.cons "serverCommentIds" .hashmapEmpty (.cons "locationRoots" .hashmapEmpty .nil)))) ?_
    refine Eval.Yields.let_
      (.app_global (by yields_lookup using hDeclares.registerServerCommentIds) (by yields_lookup)
        (.cons (.varRef (by yields_lookup)) (.cons (.varRef (by yields_lookup)) .nil))
        (by exact hregApply)) ?_
    exact .app_global (by yields_lookup using hDeclares.linkReplies) (by yields_lookup)
      (.cons (.structGet (.varRef (by yields_lookup)) rfl)
        (.cons (.varRef (by yields_lookup)) (.cons (.varRef (by yields_lookup)) .nil)))
      (by exact hlinkApply)
  · -- well formed
    refine ⟨threadsValue_hasType hDeclares.toDeclaresTypes hnodes2.hashmapHasType
      hsids1.hashmapHasType hroots2.hashmapHasType, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro ref node h
      obtain ⟨-, ch, rfl, -⟩ := hread ref node h
      rfl
    · intro ref node childRefs child h hch hchild
      obtain ⟨-, ch, rfl, hchild'⟩ := hread ref node h
      obtain rfl : childRefs = ch := by
        simpa [nodeValue, Value.field?, List.lookup_cons] using hch.symm
      obtain ⟨c, hc, -, hcref, -, -⟩ := hchild' child hchild
      obtain ⟨ch', hnode'⟩ := hhasNode c hc child hcref
      exact ⟨nodeValue child ch', hnode'⟩
    · -- the rank decreases along every child link
      refine CommentThreads.wellFounded_childEdge_of_rank (CommentBatch.nodeRank comments) ?_
      intro child parent hedge
      obtain ⟨parentRef, childRefs, childRef, hparentNode, hchFieldonly, hmem, hchildNode⟩ := hedge
      obtain ⟨-, chp, rfl, hchildren⟩ := hread parentRef parent hparentNode
      obtain rfl : childRefs = chp := by
        simpa [nodeValue, Value.field?, List.lookup_cons] using hchFieldonly.symm
      obtain ⟨c, hc, pid, hcref, hcparent, hfsp⟩ := hchildren childRef hmem
      obtain ⟨-, chc, rfl, -⟩ := hread childRef child hchildNode
      -- the two comments the two nodes are the nodes of, and their timestamps
      obtain ⟨c', hc', hb, hr⟩ : ∃ c' ∈ comments,
          c'.field? "backendId" = some (.option (some pid)) ∧ c'.field? "ref" = some parentRef := by
        rcases hregPost.sidFrom pid parentRef hfsp with ⟨c', hc', hb, hr⟩ | h'
        · exact ⟨c', hc', hb, hr⟩
        · exact absurd h' (by simp)
      obtain ⟨i, hi⟩ :=
        Comment.hasType_createdTimestamp hDeclares.toDeclaresTypes (hBatch.hasType c hc)
      obtain ⟨j, hj⟩ :=
        Comment.hasType_createdTimestamp hDeclares.toDeclaresTypes (hBatch.hasType c' hc')
      have hlt : j < i := hBatch.parentsCreatedBefore c hc pid i hcparent hi c' hc' j hb hj
      have hib : i ≤ CommentBatch.timeBound comments := by
        have := CommentBatch.timestamp_le_timeBound hc
        simpa [CommentBatch.timestamp, hi] using this
      rw [CommentBatch.nodeRank_nodeValue, CommentBatch.nodeRank_nodeValue,
        CommentBatch.refTimestamp_eq hc hcref hBatch.refsDistinguish,
        CommentBatch.refTimestamp_eq hc' hr hBatch.refsDistinguish]
      simp only [CommentBatch.timestamp, hi, hj]
      omega
    · intro ref node childRefs h hch
      have hfn := (node?_threadsValue_eq hDeclares.toDeclaresTypes hnodes2 h).2
      obtain ⟨ch, rfl, -⟩ := hlinkPost.linked ref node hfn
      obtain rfl : childRefs = ch := by
        simpa [nodeValue, Value.field?, List.lookup_cons] using hch.symm
      exact hlinkPost.childrenNodup ref childRefs hfn
    · -- a child's comment is unique, so is its parent
      intro ref₁ node₁ ch₁ ref₂ node₂ ch₂ child h₁ hch₁ hmem₁ h₂ hch₂ hmem₂
      obtain ⟨-, chp₁, rfl, hchildren₁⟩ := hread ref₁ node₁ h₁
      obtain ⟨-, chp₂, rfl, hchildren₂⟩ := hread ref₂ node₂ h₂
      obtain rfl : ch₁ = chp₁ := by
        simpa [nodeValue, Value.field?, List.lookup_cons] using hch₁.symm
      obtain rfl : ch₂ = chp₂ := by
        simpa [nodeValue, Value.field?, List.lookup_cons] using hch₂.symm
      obtain ⟨c₁, hc₁, pid₁, hr₁, hp₁, hf₁⟩ := hchildren₁ child hmem₁
      obtain ⟨c₂, hc₂, pid₂, hr₂, hp₂, hf₂⟩ := hchildren₂ child hmem₂
      obtain rfl : c₁ = c₂ := hBatch.refsDistinguish c₁ hc₁ c₂ hc₂ child hr₁ hr₂
      obtain rfl : pid₁ = pid₂ := by simpa using hp₁.symm.trans hp₂
      exact Option.some.inj (hf₁.symm.trans hf₂)
    · intro kvs h
      obtain rfl : kvs = roots2 := by
        simpa [threadsValue, Value.field?, List.lookup_cons] using h.symm
      exact hrootsNodup2
    · -- a registered server id was registered with a node, which linking keeps
      intro sid ref h
      have hl : KeyValues.lookup? sids1 sid = some (some ref) := by
        simp only [CommentThreads.serverRef?, Value.lookupField?, threadsValue, Value.field?,
          List.lookup_cons] at h
        simpa [Option.join_eq_some_iff] using h
      have hsidTy := KeyValues.keyHasType_of_lookup? (ServerId.eq_of_beq? hDeclares.toDeclaresTypes)
        hsids1.keys hl
      have hfs : fs1 sid = some ref := by
        simpa [hsids1.lookup sid hsidTy] using hl
      obtain ⟨node, hnode⟩ := Option.isSome_iff_exists.mp ((hlinkPost.keys ref).mp (hreg1 sid ref hfs))
      exact ⟨node, by rw [node?_threadsValue hnodes2 (hsids1.valueHasType hsidTy hfs)]; exact hnode⟩
  · intro c hc ref href
    obtain ⟨ch, h⟩ := hhasNode c hc ref href
    exact ⟨nodeValue ref ch, h⟩
  · intro c hc ref pid href hparent
    obtain ⟨c', hc', pref, ch, hb, hr, hnode, hmem⟩ := hreplyNode c hc ref pid href hparent
    exact ⟨c', hc', pref, nodeValue pref ch, ch, hb, hr, hnode, rfl, hmem⟩
  · intro c hc ref loc href hparent hloc
    obtain ⟨refs, hrefs, hmem⟩ := hlinkPost.rootOf c hc ref loc href hparent hloc
    refine ⟨refs, ?_, hmem⟩
    rw [rootsAt?_threadsValue hroots2
      (Comment.hasType_threadLoc hDeclares (hBatch.hasType c hc) hloc)]
    exact hrefs
  · exact reachable_of_assembled hDeclares.toDeclaresTypes hBatch
      (fun ref node h => (hread ref node h).2.imp fun _ h' => h'.1) hhasNode hreplyNode hrootNode
  · intro ref node h
    have hfn := (node?_threadsValue_eq hDeclares.toDeclaresTypes hnodes2 h).2
    obtain ⟨n1, hn1⟩ := Option.isSome_iff_exists.mp ((hlinkPost.keys ref).mpr (by rw [hfn]; rfl))
    rcases hregPost.nodeFrom ref n1 hn1 with h' | h'
    · exact h'
    · exact absurd h' (by simp)
  · intro kvs h r hr
    obtain rfl : kvs = roots2 := by
      simpa [threadsValue, Value.field?, List.lookup_cons] using h.symm
    rcases hrootsFrom2 r hr with h' | ⟨c, hc, hcr⟩
    · simp [KeyValues.listItems] at h'
    · obtain ⟨ch, hnode⟩ := hhasNode c hc r hcr
      exact ⟨_, hnode⟩

/-! ## The model's own tables

`Model.Declares` above is a condition on the two tables, and `modelProgram` meets it in every clause
by `rfl`.  So this is the theorem read as a fact about the model rather than about any table that
happens to declare the right things, and it is what says that hypothesis is not vacuous. -/

theorem assembleCommentTrees.apply_exists_modelProgram {comments : List Value}
    (hBatch : CommentBatch.WellFormed modelProgram.typeDecls comments) :
    ∃ threads, modelProgram.Apply "assembleCommentTrees" [.list comments] threads ∧
      CommentThreads.AssembledFrom modelProgram.typeDecls comments threads := by
  obtain ⟨threads, happly, hassembled⟩ :=
    assembleCommentTrees.apply_exists Model.declares_modelProgram hBatch
  exact ⟨threads, ⟨assembleCommentTrees, rfl, happly⟩, hassembled⟩

/-! ## A batch the checks accept

`CommentBatch.WellFormed` is five conditions at once, and a theorem whose hypothesis cannot be met
proves nothing.  This is one batch that meets it — a top-level comment and a reply to it — so the
theorem above says something about at least this call. -/

private def testRef (id : String) : Value := .struct "CommentRef" [("id", .string id)]

private def testServerId (id : String) : Value := .struct "ServerId" [("id", .string id)]

/-- A top-level comment with ref `ref`, server id `sid`, the given parent, created at `ts`. -/
private def testComment (ref sid : String) (parent : Option String) (ts : Int) : Value :=
  .struct "Comment"
    [("ref", testRef ref), ("backendId", .option (some (testServerId sid))),
      ("location", .ind "CommentLocation" "TopLevel" []), ("author", .string "someone"),
      ("createdTimestamp", .int ts), ("updatedTimestamp", .int ts),
      ("parent", .option (parent.map testServerId)), ("replyToId", .option none),
      ("content", .string "hello")]

private theorem testRef_hasType (id : String) :
    (testRef id).HasType modelProgram.typeDecls (.struct "CommentRef") := by
  refine Value.hasType_struct_of_fields rfl rfl fun p hp => ?_
  obtain rfl : p = (("id", Value.string id), ("id", Ty.string)) := by simpa [CommentRef] using hp
  exact .string id

private theorem testServerId_hasType (id : String) :
    (testServerId id).HasType modelProgram.typeDecls (.struct "ServerId") := by
  refine Value.hasType_struct_of_fields rfl rfl fun p hp => ?_
  obtain rfl : p = (("id", Value.string id), ("id", Ty.string)) := by simpa [ServerId] using hp
  exact .string id

private theorem testComment_hasType (ref sid : String) (parent : Option String) (ts : Int) :
    (testComment ref sid parent ts).HasType modelProgram.typeDecls (.struct "Comment") := by
  refine Value.hasType_struct_of_fields rfl rfl fun p hp => ?_
  simp only [Comment, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
    List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact testRef_hasType ref
  · exact .optionSome (testServerId_hasType sid)
  · exact .ind rfl rfl (by simp) (by simp)
  · exact .string _
  · exact .int _
  · exact .int _
  · cases parent with
    | none => exact .optionNone
    | some q => exact .optionSome (testServerId_hasType q)
  · exact .optionNone
  · exact .string _

/-- A top-level comment and a reply to it. -/
private def testBatch : List Value :=
  [testComment "r1" "s1" none 1, testComment "r2" "s2" (some "s1") 2]

private theorem testBatch_wellFormed :
    CommentBatch.WellFormed modelProgram.typeDecls testBatch := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    rcases (by simpa [testBatch] using hc : c = _ ∨ c = _) with rfl | rfl
    · exact testComment_hasType ..
    · exact testComment_hasType ..
  · intro c hc
    rcases (by simpa [testBatch] using hc : c = _ ∨ c = _) with rfl | rfl
    · exact ⟨testServerId "s1", rfl⟩
    · exact ⟨testServerId "s2", rfl⟩
  · intro c hc pid hp
    rcases (by simpa [testBatch] using hc : c = _ ∨ c = _) with rfl | rfl
    · simp [testComment, Value.field?, List.lookup_cons] at hp
    · obtain rfl : pid = testServerId "s1" := by
        simpa [testComment, Value.field?, List.lookup_cons] using hp.symm
      exact ⟨testComment "r1" "s1" none 1, by simp [testBatch], rfl⟩
  · intro a ha b hb r hra hrb
    rcases (by simpa [testBatch] using ha : a = _ ∨ a = _) with rfl | rfl <;>
      rcases (by simpa [testBatch] using hb : b = _ ∨ b = _) with rfl | rfl
    · rfl
    · exact absurd (hra.trans hrb.symm) (by simp [testComment, testRef, Value.field?])
    · exact absurd (hra.trans hrb.symm) (by simp [testComment, testRef, Value.field?])
    · rfl
  · intro c hc pid i hp hi c' hc' j hb hj
    rcases (by simpa [testBatch] using hc : c = _ ∨ c = _) with rfl | rfl
    · simp [testComment, Value.field?, List.lookup_cons] at hp
    · rcases (by simpa [testBatch] using hc' : c' = _ ∨ c' = _) with rfl | rfl
      · obtain rfl : i = 2 := by simpa [testComment, Value.field?, List.lookup_cons] using hi.symm
        obtain rfl : j = 1 := by simpa [testComment, Value.field?, List.lookup_cons] using hj.symm
        omega
      · obtain rfl : pid = testServerId "s1" := by
          simpa [testComment, Value.field?, List.lookup_cons] using hp.symm
        simp [testComment, testServerId, Value.field?, List.lookup_cons] at hb
  · simp [testBatch, testComment, testRef]

/-- So the assembly of that batch has a value, and the pool it answers with records its one reply as
a child of its one root. -/
private example : ∃ threads, modelProgram.Apply "assembleCommentTrees" [.list testBatch] threads ∧
    CommentThreads.AssembledFrom modelProgram.typeDecls testBatch threads :=
  assembleCommentTrees.apply_exists_modelProgram testBatch_wellFormed

end
