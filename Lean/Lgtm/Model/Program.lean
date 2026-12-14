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

`modelProgram` collects the declarations of every model module into one `Program`.  It is checked
in `Lgtm.Model.Tests`, kept separate so users of the program need not import the tests.

## Adding a module

1. In `Foo.lean`, list its declarations as `Model.Foo.structDecls`, `Model.Foo.inductiveDecls` and
   `Model.Foo.funcDecls` (omitting empty ones).
2. Here, `public import` it and append its lists below.

`Model.Tests` and `Model.WellTyped` need no change.  Add a struct to `Model.DeclaresTypes` if a
well-formedness predicate reads it, and a declaration to `Model.Declares` if a theorem calls it.

Lists are appended rather than keyed by name, so duplicate names are reported by `Model.Tests`
rather than silently resolved. -/

@[expose] public section

/-- Every declaration of the model.  Order is irrelevant to type checking but extraction preserves
it, so keep it stable. -/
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

/-- `td` and `gs` hold the model's declarations under their own names.  [tag:model_declares]

Theorems about calls take this because a body calls another declaration by name, and a `varRef`
resolves through whatever globals table it runs under (`FuncDecl.apply_of_eval_app`); nothing else
ties that name to the model's `FuncDecl`.  `Model.declares_modelProgram` discharges it for the
model's own tables.

Bundled to keep signatures short, at the cost of asking for names a proof may not use.  Clauses are
added as theorems need them. -/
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
  commentCount : gs.lookup "CommentThreads.commentCount" = some CommentThreads.commentCount

theorem Model.declares_modelProgram :
    Model.Declares modelProgram.typeDecls modelProgram.globals :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end
