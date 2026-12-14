module

public import Lgtm.Model.Basic

/-! # Well-formedness of the model's values

Invariants of `CommentManager`, `CommentThreads` and `State` values.  Each predicate's first clause
is typing (`Value.HasType`); the rest relate fields to each other, e.g. which key a comment is bound
to, which typing cannot express.

`Value`s carry no proofs, so these are extrinsic predicates that theorems take as hypotheses.  Only
clauses some theorem needs are included. -/

@[expose] public section

/-- `td` declares the model's types under their own names.

A hypothesis rather than `modelProgram.typeDecls`, which this module cannot import.  This is the
types half of `Model.Declares` [ref:model_declares]; it is separate because the `FuncDecl`s are
declared in modules importing this one, and lemmas that only read field types need no more. -/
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

/-- The comment `manager` binds `ref` to; the value-level `CommentManager.get`. -/
def CommentManager.get? (manager ref : Value) : Option Value :=
  manager.lookupField? "comments" ref

/-- `threads.commentTreeNodes[ref]`. -/
def CommentThreads.node? (threads ref : Value) : Option Value :=
  threads.lookupField? "commentTreeNodes" ref

/-- `threads.serverCommentIds[sid]`. -/
def CommentThreads.serverRef? (threads sid : Value) : Option Value :=
  threads.lookupField? "serverCommentIds" sid

/-- `(manager.get thread.value).createdTimestamp`, or `none` if the node's comment is not in the
manager or has no `int` timestamp. -/
def CommentManager.rootTimestamp? (manager thread : Value) : Option Int :=
  match (thread.field? "value").bind (CommentManager.get? manager) with
  | some c =>
    match c.field? "createdTimestamp" with
    | some (.int i) => some i
    | _ => none
  | none => none

/-- Every comment in `cs` is in `manager`, so `CommentManager.rootTimestamp?` has an answer for
it. -/
def CommentManager.ContainsComments (manager : Value) (cs : List Value) : Prop :=
  ∀ c ∈ cs, ∃ ref, CommentManager.get? manager ref = some c

/-- Every registered node names a comment the manager has.  Keeps `expectComment` off its
`unreachable` branch and gives sorting a timestamp for every node. -/
def CommentThreads.NodesCovered (manager threads : Value) : Prop :=
  ∀ ref node, CommentThreads.node? threads ref = some node →
    ∃ c, CommentManager.get? manager ref = some c

/-- Invariants of a `CommentManager` value. -/
structure CommentManager.WellFormed (td : TypeDecls) (manager : Value) : Prop where
  /-- Gives the type of comments read out (`CommentManager.hasType_get?`). -/
  hasType : manager.HasType td (.struct "CommentManager")
  /-- A comment is bound to its own ref, so a thread node's `value` leads back to its comment. -/
  refMatchesKey : ∀ ref c, CommentManager.get? manager ref = some c → c.field? "ref" = some ref

/-- One recursive step of `linearize`: `child` is the node of a child ref of the registered node
`parent`.  Requiring `parent` to be registered means a rank function need only rank the pool's
nodes. -/
def CommentThreads.ChildEdge (threads child parent : Value) : Prop :=
  ∃ parentRef childRefs childRef,
    CommentThreads.node? threads parentRef = some parent ∧
    parent.field? "children" = some (.list childRefs) ∧ childRef ∈ childRefs ∧
    CommentThreads.node? threads childRef = some child

/-- The concatenated list-valued bindings of `kvs`, in map order: the thread roots of a
`locationRoots` map. -/
def KeyValues.listItems (kvs : KeyValues) : List Value :=
  kvs.flatMap fun p => match p.2 with
    | .list vs => vs
    | _ => []

/-- Invariants of a `CommentThreads` value: the node pool is a well-founded forest keyed by each
node's root comment ref. -/
structure CommentThreads.WellFormed (td : TypeDecls) (threads : Value) : Prop where
  hasType : threads.HasType td (.struct "CommentThreads")
  rootMatchesKey : ∀ ref node,
    CommentThreads.node? threads ref = some node → node.field? "value" = some ref
  /-- No dangling child refs. -/
  childrenRegistered : ∀ ref node childRefs child,
    CommentThreads.node? threads ref = some node →
    node.field? "children" = some (.list childRefs) → child ∈ childRefs →
    ∃ childNode, CommentThreads.node? threads child = some childNode
  /-- No cycles: what `linearize`'s recursion descends on. -/
  childEdgeWf : WellFounded (CommentThreads.ChildEdge threads)
  /-- No node lists a child twice.  With `uniqueParent`, makes the pool a forest, not a DAG. -/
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
  /-- No thread root is recorded twice, in one bucket or across two. -/
  rootsNodup : ∀ kvs, threads.field? "locationRoots" = some (.hashmap kvs) →
    (KeyValues.listItems kvs).Nodup
  /-- A registered server id resolves to a ref with a node. -/
  serverIdsRegistered : ∀ sid ref, CommentThreads.serverRef? threads sid = some ref →
    ∃ node, CommentThreads.node? threads ref = some node

/-- Every root a pool records has a node in it. -/
def CommentThreads.RootsRegistered (threads : Value) : Prop :=
  ∀ kvs, threads.field? "locationRoots" = some (.hashmap kvs) →
    ∀ r ∈ KeyValues.listItems kvs, ∃ node, CommentThreads.node? threads r = some node

/-- The thread pool `c` is added to: the top-level pool, or its file's pool for its version.  `none`
for an untracked file. -/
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
has a node.  [tag:file_pools_covered] -/
def State.FilePoolsCovered (state : Value) : Prop :=
  ∀ cm fm kvs, state.field? "commentManager" = some cm → state.field? "fileManager" = some fm →
    fm.field? "state" = some (.hashmap kvs) →
    ∀ p ∈ kvs, ∀ t, p.2.field? "baseThreads" = some t ∨ p.2.field? "currentThreads" = some t →
      CommentThreads.NodesCovered cm t ∧ CommentThreads.RootsRegistered t

/-- Every tracked file's selection is in the pool for its version: its thread is a node of the
pool, and its comment is in that thread. -/
def State.SelectionsValid (state : Value) : Prop :=
  ∀ fm kvs, state.field? "fileManager" = some fm → fm.field? "state" = some (.hashmap kvs) →
    ∀ p ∈ kvs, ∀ sel v t, p.2.field? "selectedComment" = some (.option (some sel)) →
      sel.field? "version" = some v →
      (v = .ind "FileVersion" "Base" [] ∧ p.2.field? "baseThreads" = some t) ∨
        (v = .ind "FileVersion" "Current" [] ∧ p.2.field? "currentThreads" = some t) →
      ∃ thread ref rootRef, sel.field? "thread" = some thread ∧ sel.field? "comment" = some ref ∧
        CommentThreads.node? t rootRef = some thread ∧ CommentThread.HasRef t thread ref

/-- Invariants of a `State` value. -/
structure State.WellFormed (td : TypeDecls) (state : Value) : Prop where
  hasType : state.HasType td (.struct "State")
  commentManager : ∀ cm, state.field? "commentManager" = some cm → CommentManager.WellFormed td cm
  topLevel : ∀ cm t, state.field? "commentManager" = some cm →
    cm.field? "topLevelThreads" = some t → CommentThreads.WellFormed td t
  /-- Both thread pools of every tracked file are well formed. -/
  files : ∀ fm kvs, state.field? "fileManager" = some fm → fm.field? "state" = some (.hashmap kvs) →
    ∀ p ∈ kvs, ∀ t, p.2.field? "baseThreads" = some t ∨ p.2.field? "currentThreads" = some t →
      CommentThreads.WellFormed td t
  /-- A reply being edited replies to a comment registered in its pool; keeps
  `CommentThreads.addComment` off its `unreachable`s. -/
  parentRegistered : ∀ c t pid, state.field? "commentBeingEdited" = some (.option (some c)) →
    State.threadsFor? state c = some t → c.field? "parent" = some (.option (some pid)) →
    ∃ ref, CommentThreads.serverRef? t pid = some ref
  /-- The edited comment's ref is not yet in its pool; adding it again would overwrite its node or
  record it twice as a root. -/
  editedFresh : ∀ c t ref, state.field? "commentBeingEdited" = some (.option (some c)) →
    State.threadsFor? state c = some t → c.field? "ref" = some ref →
    CommentThreads.node? t ref = none ∧
      ∀ kvs, t.field? "locationRoots" = some (.hashmap kvs) → ref ∉ KeyValues.listItems kvs
  /-- The active reviewed file, if any, has a state in the file manager. -/
  activeFileTracked : ∀ fileRef fm kvs,
    state.field? "activeReviewedFile" = some (.option (some fileRef)) →
    state.field? "fileManager" = some fm → fm.field? "state" = some (.hashmap kvs) →
    ∃ fs, KeyValues.lookup? kvs fileRef = some (some fs)
  filePoolsCovered : State.FilePoolsCovered state
  selectionsValid : State.SelectionsValid state
  /-- Every root the top-level pool records has a node. -/
  topLevelRootsRegistered : ∀ cm t, state.field? "commentManager" = some cm →
    cm.field? "topLevelThreads" = some t → CommentThreads.RootsRegistered t
  /-- Every modified file has a state in the file manager. -/
  filesTracked : ∀ fm kvs refs fileRef, state.field? "fileManager" = some fm →
    fm.field? "state" = some (.hashmap kvs) → fm.field? "modifiedFiles" = some (.list refs) →
    fileRef ∈ refs → ∃ fs, KeyValues.lookup? kvs fileRef = some (some fs)

/-- Proves `childEdgeWf` from a rank function that decreases along every edge. -/
theorem CommentThreads.wellFounded_childEdge_of_rank {threads : Value} (rank : Value → Nat)
    (h : ∀ child parent, CommentThreads.ChildEdge threads child parent → rank child < rank parent) :
    WellFounded (CommentThreads.ChildEdge threads) :=
  Subrelation.wf (fun {_ _} hxy => h _ _ hxy) (InvImage.wf rank Nat.lt_wfRel.wf)

/-! ## Types of values read out of a manager or pool -/

theorem CommentManager.hasType_get? {td : TypeDecls} {manager : Value}
    (hd : Model.DeclaresTypes td)
    (hwf : CommentManager.WellFormed td manager) {ref c : Value}
    (h : CommentManager.get? manager ref = some c) : c.HasType td (.struct "Comment") :=
  Value.hasType_lookupField hwf.hasType hd.commentManager rfl h

theorem CommentThreads.hasType_node? {td : TypeDecls} {threads : Value}
    (hd : Model.DeclaresTypes td)
    (hwf : CommentThreads.WellFormed td threads) {ref node : Value}
    (h : CommentThreads.node? threads ref = some node) :
    node.HasType td (.struct "CommentThread") :=
  Value.hasType_lookupField hwf.hasType hd.commentThreads rfl h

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
