module

public import Lgtm.Model.Basic
public import Lgtm.Model.Basic.WellFormed
public import Lgtm.Model.CommentThreads.Helpers
public import Lgtm.Model.CommentThreads.Operations
public import Lgtm.Model.CommentManager.Operations
public import Lgtm.Model.Files.Operations
public import Lgtm.Model.Interface.Operations
public import Lgtm.Model.Location.Operations
public import Lgtm.Model.Repositories.Operations

/-! # The model as one program

The model is written across modules, one subject to a module, but the type checker and the
relational semantics are both stated about a `Program`: one table of types and one table of globals
that every body is checked and run against.  `modelProgram` is that `Program` — the model's
declarations, all of them, collected into the artifact the rest of the language is about.

This is not where anything is checked; `Lgtm.Model.Tests` is.  Collecting the declarations
and running the checker over them are separate so that a caller wanting the model as a `Program` —
to evaluate a call, to state a theorem about a declaration under the globals it is really checked
against — does not import a module of tests to get it.

## Adding a module

A new `Lgtm/Model/Foo.lean` joins the model in two steps:

1. In `Foo.lean`, list what it declares as `Model.Foo.structDecls`, `Model.Foo.inductiveDecls` and
   `Model.Foo.funcDecls`, leaving out the lists for kinds it declares none of.
2. Here, `public import` it and append its lists to the fields below.

Nothing in `Model.Tests`, which checks `modelProgram`, and nothing in `Model.WellTyped`, whose
theorem runs that same check: both are about whatever this is, and neither names a declaration.  A
new struct that a well-formedness predicate is stated about does belong in `Model.DeclaresTypes`,
and a new declaration that a theorem about a call names belongs in `Model.Declares` below — those
are the one place a name is written down twice.

Appending rather than keying by name is deliberate.  `Program` is a list per kind and the tables are
derived from it by `Program.globals` and friends; whether two modules declared the same name twice
is then a condition on the program, which is what `Model.Tests` decides rather than something this
assembly could quietly resolve. -/

@[expose] public section

/-- Every declaration of the model, under the tables they are all checked and run against.

The order is the order the modules are imported in and, within a module, the order its lists are
written in.  Order means nothing to the type checker — every body is checked against all of the
globals, its own and those declared after it alike — but extraction preserves it, so it is the
declaration order of the model and worth keeping stable. -/
def modelProgram : Program where
  structDecls := List.flatten [
    Model.Basic.structDecls,
    Model.CommentThreads.Helpers.structDecls,
    Model.Repositories.Helpers.structDecls,
    Model.Repositories.structDecls,
    Model.Interface.Helpers.structDecls]
  inductiveDecls := Model.Basic.inductiveDecls
  funcDecls := List.flatten [
    Model.Basic.funcDecls,
    Model.CommentThreads.funcDecls,
    Model.CommentThreads.Helpers.funcDecls,
    Model.CommentManager.funcDecls,
    Model.Location.funcDecls,
    Model.Files.funcDecls,
    Model.Interface.funcDecls,
    Model.Repositories.Helpers.funcDecls,
    Model.Repositories.funcDecls,
    Model.Interface.Helpers.funcDecls]

/-- The tables a theorem about a call into the model is read against: the model's structs under the
model's names, and the model's declarations under theirs.

`Model.DeclaresTypes` is the first half, extended here rather than restated because the two are
wanted in different places.  A lemma reading a field type calls nothing and takes the parent
(`CommentManager.hasType_get?` and the lemmas beside it); a theorem about a call needs both, since a
body calls another declaration by *mentioning its name* and a `varRef` resolves through the globals
table the body is run under (`FuncDecl.apply_of_eval_app`) — nothing ties the name a body writes to
the `FuncDecl` this module collected, and a table holding something else under
`"CommentManager.get"` runs a different program.  So the clauses below are the other half of what it
means for a table to be the model's, and this is the one hypothesis that says it.

Bundled because unbundled it is a line per name in every signature.  The cost
is that a theorem taking this asks for every name in it, including those its own proof never calls;
it comes to nothing where the tables are the model's, which is where they are really wanted, and
`Model.declares_modelProgram` discharges every clause at once.  A theorem that wants to be read
against an arbitrary table can still take the single lookup it needs — the clauses are projections,
so `hDeclares.get` is what it is passed, and `hDeclares.toDeclaresTypes` is what a lemma asking for
the parent gets.

Clauses arrive as the theorems that read a struct or call a name arrive. -/
structure Model.Declares (td : TypeDecls) (gs : Globals) : Prop extends Model.DeclaresTypes td where
  get : gs.lookup "CommentManager.get" = some CommentManager.get
  asAlist : gs.lookup "CommentThreads.asAlist" = some CommentThreads.asAlist
  sortThreadLists : gs.lookup "CommentThreads.asAlist.sortThreadLists" =
    some CommentThreads.asAlist.sortThreadLists
  linearize : gs.lookup "CommentThread.linearize" = some CommentThread.linearize
  linearizeWithDepth :
    gs.lookup "CommentThread.linearizeWithDepth" = some CommentThread.linearizeWithDepth
  assembleCommentTrees : gs.lookup "assembleCommentTrees" = some assembleCommentTrees
  registerServerCommentIds :
    gs.lookup "registerServerCommentIds" = some registerServerCommentIds
  linkReplies : gs.lookup "linkReplies" = some linkReplies
  addChild : gs.lookup "CommentThread.addChild" = some CommentThread.addChild
  asThreadLocation : gs.lookup "CommentLocation.asThreadLocation" =
    some CommentLocation.asThreadLocation
  toThreadsOrdered : gs.lookup "CommentThreads.toThreadsOrdered" =
    some CommentThreads.toThreadsOrdered
  addComment : gs.lookup "CommentThreads.addComment" = some CommentThreads.addComment
  threadsFor : gs.lookup "ModifiedFileState.threadsFor" = some ModifiedFileState.threadsFor
  finalizeTopLevel : gs.lookup "completeCommentWithContent.finalizeTopLevel" =
    some completeCommentWithContent.finalizeTopLevel
  finalizeFileScoped : gs.lookup "completeCommentWithContent.finalizeFileScoped" =
    some completeCommentWithContent.finalizeFileScoped
  batchScan : td.ss.lookup "BatchScan" = some BatchScan
  commentBootstrapState : td.ss.lookup "CommentBootstrapState" = some CommentBootstrapState
  fileThreadsBootstrapState :
    td.ss.lookup "FileThreadsBootstrapState" = some FileThreadsBootstrapState
  isWellFormed : gs.lookup "CommentBatch.isWellFormed" = some CommentBatch.isWellFormed
  groupComments : gs.lookup "addRemoteComments.groupComments" = some addRemoteComments.groupComments
  commentsByRef : gs.lookup "CommentBootstrapState.commentsByRef" =
    some CommentBootstrapState.commentsByRef
  toCommentManager : gs.lookup "CommentBootstrapState.toCommentManager" =
    some CommentBootstrapState.toCommentManager
  allComments : gs.lookup "CommentBootstrapState.allComments" =
    some CommentBootstrapState.allComments
  allEntries : gs.lookup "CommentBootstrapState.allEntries" = some CommentBootstrapState.allEntries
  checkFileCommentBatchesWellFormed :
    gs.lookup "CommentBootstrapState.checkFileCommentBatchesWellFormed" =
      some CommentBootstrapState.checkFileCommentBatchesWellFormed
  applyBaseThreads : gs.lookup "FileThreadsBootstrapState.applyBaseThreads" =
    some FileThreadsBootstrapState.applyBaseThreads
  applyCurrentThreads : gs.lookup "FileThreadsBootstrapState.applyCurrentThreads" =
    some FileThreadsBootstrapState.applyCurrentThreads
  toModifiedFileManager : gs.lookup "FileThreadsBootstrapState.toModifiedFileManager" =
    some FileThreadsBootstrapState.toModifiedFileManager
  resetCommentState : gs.lookup "ModifiedFileManager.resetCommentState" =
    some ModifiedFileManager.resetCommentState
  resetFileState : gs.lookup "ModifiedFileState.resetFileState" =
    some ModifiedFileState.resetFileState
  empty : gs.lookup "CommentThreads.empty" = some CommentThreads.empty
  compare : gs.lookup "ThreadLocation.compare" = some ThreadLocation.compare
  nextThread : gs.lookup "CommentThreads.nextThread" = some CommentThreads.nextThread
  previousThread : gs.lookup "CommentThreads.previousThread" = some CommentThreads.previousThread
  nextCommentInThread : gs.lookup "CommentThreads.nextCommentInThread" =
    some CommentThreads.nextCommentInThread
  previousCommentInThread : gs.lookup "CommentThreads.previousCommentInThread" =
    some CommentThreads.previousCommentInThread
  withFileSelection : gs.lookup "State.withFileSelection" = some State.withFileSelection
  initial : gs.lookup "State.initial" = some State.initial
  setActiveReviewedFile : gs.lookup "setActiveReviewedFile" = some setActiveReviewedFile
  beginCommentCreation : gs.lookup "beginCommentCreation" = some beginCommentCreation
  clearSelection : gs.lookup "clearSelection" = some clearSelection
  perRepositoryInfo : td.ss.lookup "PerRepositoryInfo" = some PerRepositoryInfo
  repository : td.ss.lookup "Repository" = some Repository
  repositoryErrors : td.ss.lookup "RepositoryErrors" = some RepositoryErrors
  addCommitRef : gs.lookup "addCommitRef" = some addCommitRef
  findCommitRepoIndex : gs.lookup "assignCommitsToRepositoryHistories.findCommitRepoIndex" =
    some assignCommitsToRepositoryHistories.findCommitRepoIndex
  lastIndex : gs.lookup "assignCommitsToRepositoryHistories.lastIndex" =
    some assignCommitsToRepositoryHistories.lastIndex
  assignCommitsToRepositoryHistories : gs.lookup "assignCommitsToRepositoryHistories" =
    some assignCommitsToRepositoryHistories

/-- Prove the relationship between Lean-level declarations and
the names they are referenced by in the model. -/
theorem Model.declares_modelProgram :
    Model.Declares modelProgram.typeDecls modelProgram.globals :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end
