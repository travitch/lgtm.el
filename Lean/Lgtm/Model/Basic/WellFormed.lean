module

public import Lgtm.Model.Basic

/-! # Well-formedness of the model's values

What a `CommentManager` and a `CommentThreads` value have to satisfy.  Each predicate's first clause
is typing: `Value.HasType` says a value is a struct of the right name with a value of the right type
under each field, and the clauses after it are what it cannot say — which *key* a comment is bound
to, or which node a comment ref resolves to — facts that relate two fields of one value to each
other and that every declaration reading a comment out of a manager depends on.

Having typing as a clause is what makes the field types of the model's structs available to the
theorems below rather than something they would each have to assume: a type table these predicates
can be read against is one that declares those structs, which is `Model.DeclaresTypes`.

Extrinsic, in the style of `Value.HasType`: a predicate over the value rather than a field of it.  A
`Value` is what `Eval` builds, and it carries no proofs, so an invariant about one is a hypothesis a
theorem takes rather than something a constructor could have enforced.

The clauses here are the ones the theorems proved so far spend, which is fewer than the shallow
model's `CommentThreads` carries as fields: a clause nothing needs is a hypothesis every theorem
would have to be handed and none would use, so the rest belong here as the theorems that need them
arrive. -/

@[expose] public section

/-- The structure types a table has to declare for the predicates below to be read against it: the
model's own declarations, under the model's own names.

A hypothesis on the table rather than `modelProgram.typeDecls` spelled out, which this module cannot
mention — the model is assembled from modules including this one.  It is also the weaker statement:
a theorem here reads the field types of `Comment` and friends, and any table agreeing with the model
at those names serves.

The types half of `Model.Declares`, which extends this with the declarations a *globals* table has
to hold and is what a theorem about a call takes.  The two are separate because a clause naming a
`FuncDecl` cannot be written here — the modules declaring them import this one — and because the
lemmas below read struct declarations and call nothing, so this is all they can be asked for.
`Model.declares_modelProgram` is where the model's own tables meet both. -/
structure Model.DeclaresTypes (td : TypeDecls) : Prop where
  commentManager : td.ss.lookup "CommentManager" = some CommentManager
  comment : td.ss.lookup "Comment" = some Comment
  commentThreads : td.ss.lookup "CommentThreads" = some CommentThreads
  commentThread : td.ss.lookup "CommentThread" = some CommentThread
  selectedComment : td.ss.lookup "SelectedComment" = some SelectedComment
  commentRef : td.ss.lookup "CommentRef" = some CommentRef
  serverId : td.ss.lookup "ServerId" = some ServerId
  threadLocation : td.is.lookup "ThreadLocation" = some ThreadLocation
  commentLocation : td.is.lookup "CommentLocation" = some CommentLocation
  commentFileLocation : td.ss.lookup "CommentFileLocation" = some CommentFileLocation
  fileVersion : td.is.lookup "FileVersion" = some FileVersion
  state : td.ss.lookup "State" = some State
  configuration : td.ss.lookup "Configuration" = some Configuration
  modifiedFileManager : td.ss.lookup "ModifiedFileManager" = some ModifiedFileManager
  modifiedFileState : td.ss.lookup "ModifiedFileState" = some ModifiedFileState
  modifiedFileRef : td.ss.lookup "ModifiedFileRef" = some ModifiedFileRef
  repositoryRef : td.ss.lookup "RepositoryRef" = some RepositoryRef
  gitRevision : td.ss.lookup "GitRevision" = some GitRevision
  modificationType : td.is.lookup "ModificationType" = some ModificationType
  fileRef : td.ss.lookup "FileRef" = some FileRef

/-- The comment `manager` binds `ref` to: what a call to `CommentManager.get` answers with, read off
the value. -/
def CommentManager.get? (manager ref : Value) : Option Value :=
  manager.lookupField? "comments" ref

/-- The thread node `threads` binds `ref` to: what `threads.commentTreeNodes[ref]` answers with,
read off the value. -/
def CommentThreads.node? (threads ref : Value) : Option Value :=
  threads.lookupField? "commentTreeNodes" ref

/-- The comment ref `threads` binds the server id `sid` to: what `threads.serverCommentIds[sid]`
answers with, read off the value. -/
def CommentThreads.serverRef? (threads sid : Value) : Option Value :=
  threads.lookupField? "serverCommentIds" sid

/-- The timestamp `manager` records for the root comment of the thread node `thread`, where it
records one: the node's `value` resolved to a comment and that comment's `createdTimestamp`.

This is `(manager.get thread.value).createdTimestamp` from the shallow model, with every step it
takes for granted made a `none`: the shallow `get` is total because a `Comment` has a `default`,
where here a node naming a comment the manager does not contain has no timestamp at all. -/
def CommentManager.rootTimestamp? (manager thread : Value) : Option Int :=
  match (thread.field? "value").bind (CommentManager.get? manager) with
  | some c =>
    match c.field? "createdTimestamp" with
    | some (.int i) => some i
    | _ => none
  | none => none

/-- Every comment in `cs` is one `manager` contains.

What reading a list of comments out of a manager leaves a caller with, and what getting back from a
thread node to the comment whose timestamp orders it needs: a comment the manager does not contain
is one `CommentManager.rootTimestamp?` has no answer about. -/
def CommentManager.ContainsComments (manager : Value) (cs : List Value) : Prop :=
  ∀ c ∈ cs, ∃ ref, CommentManager.get? manager ref = some c

/-- Every registered node names a comment the manager has: what `expectComment`'s `unreachable`
branch assumes, and what a sort over the children needs in order to have a comparison for every
pair it asks about. -/
def CommentThreads.NodesCovered (manager threads : Value) : Prop :=
  ∀ ref node, CommentThreads.node? threads ref = some node →
    ∃ c, CommentManager.get? manager ref = some c

/-- What a `CommentManager` value has to be: well typed, and well formed besides.

A `structure ... : Prop` rather than a conjunction, so each clause keeps its name and a proof reads
one off by projection. -/
structure CommentManager.WellFormed (td : TypeDecls) (manager : Value) : Prop where
  /-- The value is a `CommentManager` under `td`.

  A clause rather than a hypothesis beside this predicate because everything stated here is about a
  comment read out of the manager, and typing is what says those comments are `Comment`s — see
  `CommentManager.hasType_get?`, which is where the clause is spent. -/
  hasType : manager.HasType td (.struct "CommentManager")
  /-- A comment is bound to its own ref, so a comment found in the manager says which key found it.
  This is what lets a thread node's `value` be turned back into the comment it names. -/
  refMatchesKey : ∀ ref c, CommentManager.get? manager ref = some c → c.field? "ref" = some ref

/-- One descent of `linearize`: `child` is the node a child ref of the registered node `parent`
resolves to.  Stated node-to-node, because a node is what the recursive call takes, and with the
parent required to be registered so that a rank function witnessing well-foundedness only has to
rank the nodes the pool actually holds. -/
def CommentThreads.ChildEdge (threads child parent : Value) : Prop :=
  ∃ parentRef childRefs childRef,
    CommentThreads.node? threads parentRef = some parent ∧
    parent.field? "children" = some (.list childRefs) ∧ childRef ∈ childRefs ∧
    CommentThreads.node? threads childRef = some child

/-- The elements of every list-valued binding of `kvs`, bucket after bucket in the map's order: the
thread roots a `locationRoots` map holds. -/
def KeyValues.listItems (kvs : KeyValues) : List Value :=
  kvs.flatMap fun p => match p.2 with
    | .list vs => vs
    | _ => []

/-- What a `CommentThreads` value has to be: well typed, and a node bound to the ref of the comment
it is the thread of. -/
structure CommentThreads.WellFormed (td : TypeDecls) (threads : Value) : Prop where
  /-- The value is a `CommentThreads` under `td` -/
  hasType : threads.HasType td (.struct "CommentThreads")
  rootMatchesKey : ∀ ref node,
    CommentThreads.node? threads ref = some node → node.field? "value" = some ref
  /-- There are no dangling child refs.  All children of registered nodes are themselves
  registered. -/
  childrenRegistered : ∀ ref node childRefs child,
    CommentThreads.node? threads ref = some node →
    node.field? "children" = some (.list childRefs) → child ∈ childRefs →
    ∃ childNode, CommentThreads.node? threads child = some childNode
  /-- No cycle of child links: the measure the recursion descends on. -/
  childEdgeWf : WellFounded (CommentThreads.ChildEdge threads)
  /-- No node lists a child twice.  Together with `uniqueParent`, what makes the pool a forest
  rather than a DAG. -/
  childrenNodup : ∀ ref node childRefs,
    CommentThreads.node? threads ref = some node →
    node.field? "children" = some (.list childRefs) → childRefs.Nodup
  /-- A ref is a child of at most one registered node. -/
  uniqueParent : ∀ ref₁ node₁ childRefs₁ ref₂ node₂ childRefs₂ child,
    CommentThreads.node? threads ref₁ = some node₁ →
    node₁.field? "children" = some (.list childRefs₁) → child ∈ childRefs₁ →
    CommentThreads.node? threads ref₂ = some node₂ →
    node₂.field? "children" = some (.list childRefs₂) → child ∈ childRefs₂ →
    ref₁ = ref₂
  /-- No thread root is recorded twice, whether in one bucket or in two. -/
  rootsNodup : ∀ kvs, threads.field? "locationRoots" = some (.hashmap kvs) →
    (KeyValues.listItems kvs).Nodup
  /-- A registered server id resolves to a ref with a node. -/
  serverIdsRegistered : ∀ sid ref, CommentThreads.serverRef? threads sid = some ref →
    ∃ node, CommentThreads.node? threads ref = some node

/-- Every root a pool records has a node in it. -/
def CommentThreads.RootsRegistered (threads : Value) : Prop :=
  ∀ kvs, threads.field? "locationRoots" = some (.hashmap kvs) →
    ∀ r ∈ KeyValues.listItems kvs, ∃ node, CommentThreads.node? threads r = some node

/-- The thread pool of `state` that the comment `c` is added to: the top-level pool for a `TopLevel`
comment, and otherwise the pool for its version in the state of its file.  `none` for a file the
manager does not track. -/
def State.threadsFor? (state c : Value) : Option Value :=
  match c.field? "location" with
  | some (.ind "CommentLocation" "TopLevel" []) =>
    (state.field? "commentManager").bind (·.field? "topLevelThreads")
  | some (.ind "CommentLocation" "FileLocation" [loc]) =>
    match state.field? "fileManager", loc.field? "fileRef" with
    | some fm, some fileRef =>
      match fm.field? "state" with
      | some (.hashmap kvs) =>
        match KeyValues.lookup? kvs fileRef, loc.field? "version" with
        | some (some fs), some (.ind "FileVersion" "Base" []) => fs.field? "baseThreads"
        | some (some fs), some (.ind "FileVersion" "Current" []) => fs.field? "currentThreads"
        | _, _ => none
      | _ => none
    | _, _ => none
  | _ => none

/-- `ref` names a comment of the thread rooted at `thread`. -/
inductive CommentThread.HasRef (threads : Value) : Value → Value → Prop where
  | root {thread ref : Value} :
    thread.field? "value" = some ref → CommentThread.HasRef threads thread ref
  | child {thread childRef childNode ref : Value} {childRefs : List Value} :
    thread.field? "children" = some (.list childRefs) → childRef ∈ childRefs →
    CommentThreads.node? threads childRef = some childNode →
    CommentThread.HasRef threads childNode ref →
    CommentThread.HasRef threads thread ref

/-- Both pools of every tracked file name only comments the manager holds, and every root they record
has a node. -/
def State.FilePoolsCovered (state : Value) : Prop :=
  ∀ cm fm kvs, state.field? "commentManager" = some cm → state.field? "fileManager" = some fm →
    fm.field? "state" = some (.hashmap kvs) →
    ∀ p ∈ kvs, ∀ t, p.2.field? "baseThreads" = some t ∨ p.2.field? "currentThreads" = some t →
      CommentThreads.NodesCovered cm t ∧ CommentThreads.RootsRegistered t

/-- The selection of every tracked file is in the pool for its version: its thread is a node the
pool holds, and its comment is in that thread. -/
def State.SelectionsValid (state : Value) : Prop :=
  ∀ fm kvs, state.field? "fileManager" = some fm → fm.field? "state" = some (.hashmap kvs) →
    ∀ p ∈ kvs, ∀ sel v t, p.2.field? "selectedComment" = some (.option (some sel)) →
      sel.field? "version" = some v →
      (v = .ind "FileVersion" "Base" [] ∧ p.2.field? "baseThreads" = some t) ∨
        (v = .ind "FileVersion" "Current" [] ∧ p.2.field? "currentThreads" = some t) →
      ∃ thread ref rootRef, sel.field? "thread" = some thread ∧ sel.field? "comment" = some ref ∧
        CommentThreads.node? t rootRef = some thread ∧ CommentThread.HasRef t thread ref

/-- What a `State` value has to be: well typed, with a well-formed comment manager and thread pools,
and a comment being edited that can be added to its pool. -/
structure State.WellFormed (td : TypeDecls) (state : Value) : Prop where
  hasType : state.HasType td (.struct "State")
  commentManager : ∀ cm, state.field? "commentManager" = some cm → CommentManager.WellFormed td cm
  /-- The top-level thread pool is well formed. -/
  topLevel : ∀ cm t, state.field? "commentManager" = some cm →
    cm.field? "topLevelThreads" = some t → CommentThreads.WellFormed td t
  /-- Both thread pools of every tracked file are well formed. -/
  files : ∀ fm kvs, state.field? "fileManager" = some fm → fm.field? "state" = some (.hashmap kvs) →
    ∀ p ∈ kvs, ∀ t, p.2.field? "baseThreads" = some t ∨ p.2.field? "currentThreads" = some t →
      CommentThreads.WellFormed td t
  /-- A reply being edited replies to a comment registered in its pool: what keeps
  `CommentThreads.addComment` off its `unreachable`s. -/
  parentRegistered : ∀ c t pid, state.field? "commentBeingEdited" = some (.option (some c)) →
    State.threadsFor? state c = some t → c.field? "parent" = some (.option (some pid)) →
    ∃ ref, CommentThreads.serverRef? t pid = some ref
  /-- Adding a registered ref again would overwrite its node, or record it twice as a root. -/
  editedFresh : ∀ c t ref, state.field? "commentBeingEdited" = some (.option (some c)) →
    State.threadsFor? state c = some t → c.field? "ref" = some ref →
    CommentThreads.node? t ref = none ∧
      ∀ kvs, t.field? "locationRoots" = some (.hashmap kvs) → ref ∉ KeyValues.listItems kvs
  /-- The active reviewed file, if any, has a state in the file manager. -/
  activeFileTracked : ∀ fileRef fm kvs,
    state.field? "activeReviewedFile" = some (.option (some fileRef)) →
    state.field? "fileManager" = some fm → fm.field? "state" = some (.hashmap kvs) →
    ∃ fs, KeyValues.lookup? kvs fileRef = some (some fs)
  /-- The file pools' nodes and roots resolve. -/
  filePoolsCovered : State.FilePoolsCovered state
  /-- Every file's selection is in the pool for its version. -/
  selectionsValid : State.SelectionsValid state
  /-- Every root the top-level pool records has a node. -/
  topLevelRootsRegistered : ∀ cm t, state.field? "commentManager" = some cm →
    cm.field? "topLevelThreads" = some t → CommentThreads.RootsRegistered t

/-- A rank function decreasing across every descent is enough to witness `childEdgeWf`: a construction
proof has a rank in hand rather than a `WellFounded` already assembled. -/
theorem CommentThreads.wellFounded_childEdge_of_rank {threads : Value} (rank : Value → Nat)
    (h : ∀ child parent, CommentThreads.ChildEdge threads child parent → rank child < rank parent) :
    WellFounded (CommentThreads.ChildEdge threads) :=
  Subrelation.wf (fun {_ _} hxy => h _ _ hxy) (InvImage.wf rank Nat.lt_wfRel.wf)

/-! ## What typing gives about what is read out

The invariants above say which key a value was found under; these say what the value found is.  Each
is one application of `Value.hasType_lookupField` to the typing clause and the declaration the
table holds the struct to: `comments` and `commentTreeNodes` are hashmap fields, so whatever a
lookup in one of them answers with is of that map's value type, which is all the type of a value
read out of a manager or a thread pool can be known to be. -/

/-- A comment read out of a well-formed manager is a `Comment`. -/
theorem CommentManager.hasType_get? {td : TypeDecls} {manager : Value}
    (hd : Model.DeclaresTypes td)
    (hwf : CommentManager.WellFormed td manager) {ref c : Value}
    (h : CommentManager.get? manager ref = some c) : c.HasType td (.struct "Comment") :=
  Value.hasType_lookupField hwf.hasType hd.commentManager rfl h

/-- A thread node read out of a well-formed thread pool is a `CommentThread`. -/
theorem CommentThreads.hasType_node? {td : TypeDecls} {threads : Value}
    (hd : Model.DeclaresTypes td)
    (hwf : CommentThreads.WellFormed td threads) {ref node : Value}
    (h : CommentThreads.node? threads ref = some node) :
    node.HasType td (.struct "CommentThread") :=
  Value.hasType_lookupField hwf.hasType hd.commentThreads rfl h

/-- Every comment in the manager records its timestamp as an `int`.

A consequence of the typing clause of `CommentManager.WellFormed`, so a caller of
`CommentThreads.asAlist` need not be handed it separately.  `createdTimestamp` is an `int` field of
`Comment`, and `CommentManager.hasType_get?` says the comment is one. -/
theorem CommentManager.timestampIsInt {td : TypeDecls} {manager : Value}
    (hd : Model.DeclaresTypes td)
    (hwf : CommentManager.WellFormed td manager) {ref c : Value}
    (h : CommentManager.get? manager ref = some c) :
    ∃ i : Int, c.field? "createdTimestamp" = some (.int i) := by
  have hc := CommentManager.hasType_get? hd hwf h
  obtain ⟨i, hi⟩ :=
    Value.hasType_int_iff.mp (Value.hasType_fieldOf hc hd.comment "createdTimestamp")
  exact ⟨i, hi ▸ Value.field?_fieldOf hc hd.comment "createdTimestamp"⟩

end
