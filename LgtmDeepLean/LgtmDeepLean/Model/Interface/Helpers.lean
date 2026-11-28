module

public import LgtmDeepLean.Model.Basic
meta import LgtmDeepLean.Lang.Syntax

public import LgtmDeepLean.Model.CommentThreads.Helpers
public import LgtmDeepLean.Model.CommentThreads.Operations
public import LgtmDeepLean.Model.Files.Operations

/-! Internal helpers of `Model.Interface.Operations`; not part of the interface and never to be
called directly. -/

@[expose] public section

@[lgtm] def completeCommentWithContent.finalizeTopLevel (state0 : struct State) (comment0 : struct Comment) : struct State :=
  let comments1 := Map.insert(state0.commentManager.comments, comment0.ref, comment0);
  let topLevelThreads1 := CommentThreads.addComment(state0.commentManager.topLevelThreads, comment0);
  let commentManager1 := { state0.commentManager with comments := comments1,
                                                      topLevelThreads := topLevelThreads1,
                                                      selectedComment := none : struct SelectedComment };
  { state0 with commentBeingEdited := none : struct Comment,
                commentManager := commentManager1 }

@[lgtm] def completeCommentWithContent.finalizeFileScoped (state0 : struct State) (comment0 : struct Comment) (loc : struct CommentFileLocation) (fileRef : struct ModifiedFileRef) (modifiedFileState : struct ModifiedFileState) : struct State :=
  let comments1 := Map.insert(state0.commentManager.comments, comment0.ref, comment0);
  let threadsForFile0 := ModifiedFileState.threadsFor(modifiedFileState, loc.version);
  let threadsForFile1 := CommentThreads.addComment(threadsForFile0, comment0);
  let commentManager1 := { state0.commentManager with comments := comments1 };
  match loc.version with
    | Base =>
      let modifiedFileState1 := { modifiedFileState with baseThreads := threadsForFile1,
                                                         selectedComment := none : struct SelectedComment };
      let newFileManagerState := Map.insert(state0.fileManager.state, fileRef, modifiedFileState1);
      let fileManager1 := { state0.fileManager with state := newFileManagerState };
      { state0 with commentBeingEdited := none : struct Comment,
                    commentManager := commentManager1,
                    fileManager := fileManager1 }
    | Current =>
      let modifiedFileState1 := { modifiedFileState with currentThreads := threadsForFile1,
                                                         selectedComment := none : struct SelectedComment };
      let newFileManagerState := Map.insert(state0.fileManager.state, fileRef, modifiedFileState1);
      let fileManager1 := { state0.fileManager with state := newFileManagerState };
      { state0 with commentBeingEdited := none : struct Comment,
                    commentManager := commentManager1,
                    fileManager := fileManager1 }

/-- An intermediate structure to group comments by file or top-level. -/
@[lgtm] structure CommentBootstrapState where
  topLevelComments : list (struct Comment)
  baseComments : hashmap (struct ModifiedFileRef) (list (struct Comment))
  currentComments : hashmap (struct ModifiedFileRef) (list (struct Comment))

@[lgtm, forward] def CommentBootstrapState.commentsByRef (comments : list (struct Comment)) (accum : hashmap (struct CommentRef) (struct Comment)) : hashmap (struct CommentRef) (struct Comment)

@[lgtm] def CommentBootstrapState.commentsByRef (comments : list (struct Comment)) (accum : hashmap (struct CommentRef) (struct Comment)) : hashmap (struct CommentRef) (struct Comment) :=
  match comments with
    | [] => accum
    | c :: rest =>
      CommentBootstrapState.commentsByRef(rest, Map.insert(accum, c.ref, c))

@[lgtm] def CommentBootstrapState.allComments (bootstrapState : struct CommentBootstrapState) : list (struct Comment) :=
  let baseComments := List.flatMap(Map.toList(bootstrapState.baseComments), fun (entry : tuple(struct ModifiedFileRef, list (struct Comment))) => entry.1);
  let currentComments := List.flatMap(Map.toList(bootstrapState.currentComments), fun (entry : tuple(struct ModifiedFileRef, list (struct Comment))) => entry.1);
  List.flatMap([bootstrapState.topLevelComments, baseComments, currentComments : list (struct Comment)], fun (l : list (struct Comment)) => l)

@[lgtm] def CommentBootstrapState.toCommentManager (bootstrapState : struct CommentBootstrapState) : struct CommentManager :=
  new CommentManager { comments = CommentBootstrapState.commentsByRef(CommentBootstrapState.allComments(bootstrapState), hashmap(struct CommentRef, struct Comment)),
                       topLevelThreads = assembleCommentTrees(bootstrapState.topLevelComments),
                       selectedComment = (none : struct SelectedComment) }

@[lgtm, forward] def addRemoteComments.groupComments (bootstrapState : struct CommentBootstrapState) (comments : list (struct Comment)) : struct CommentBootstrapState

@[lgtm] def addRemoteComments.groupComments (bootstrapState0 : struct CommentBootstrapState) (comments : list (struct Comment)) : struct CommentBootstrapState :=
  match comments with
    | [] => bootstrapState0
    | c :: rest =>
      match c.location with
        | TopLevel =>
          let bootstrapState1 := { bootstrapState0 with topLevelComments := c :: bootstrapState0.topLevelComments };
          addRemoteComments.groupComments(bootstrapState1, rest)
        | FileLocation(loc) =>
          match loc.version with
            | Base =>
              let newBaseCommentsAt := match bootstrapState0.baseComments[loc.fileRef] with
                | none => [c : struct Comment]
                | some(cs) => c :: cs;
              let bootstrapState1 := { bootstrapState0 with baseComments := Map.insert(bootstrapState0.baseComments, loc.fileRef, newBaseCommentsAt) };
              addRemoteComments.groupComments(bootstrapState1, rest)
            | Current =>
              let newCurrentCommentsAt := match bootstrapState0.currentComments[loc.fileRef] with
                | none => [c : struct Comment]
                | some(cs) => c :: cs;
              let bootstrapState1 := { bootstrapState0 with currentComments := Map.insert(bootstrapState0.currentComments, loc.fileRef, newCurrentCommentsAt) };
              addRemoteComments.groupComments(bootstrapState1, rest)

@[lgtm] structure FileThreadsBootstrapState where
  state : hashmap (struct ModifiedFileRef) (struct ModifiedFileState)

@[lgtm] def FileThreadsBootstrapState.toModifiedFileManager (bootstrapState : struct FileThreadsBootstrapState) (fileManager : struct ModifiedFileManager) : struct ModifiedFileManager :=
  new ModifiedFileManager { state = bootstrapState.state, modifiedFiles = fileManager.modifiedFiles }

@[lgtm, forward] def FileThreadsBootstrapState.applyBaseThreads (bootstrapState0 : struct FileThreadsBootstrapState) (entries : list(tuple(struct ModifiedFileRef, list (struct Comment)))) : struct FileThreadsBootstrapState

@[lgtm] def FileThreadsBootstrapState.applyBaseThreads (bootstrapState0 : struct FileThreadsBootstrapState) (entries : list(tuple(struct ModifiedFileRef, list (struct Comment)))) : struct FileThreadsBootstrapState :=
  match entries with
    | [] => bootstrapState0
    | entry :: rest =>
      let fileRef := entry.0;
      let commentsInFile := entry.1;
      let oldFileState := match bootstrapState0.state[fileRef] with
        | none => (unreachable "All files must have an existing file state" : struct ModifiedFileState)
        | some(oldFileState) => oldFileState;
      let newBaseThreads := assembleCommentTrees(commentsInFile);
      let newFileState := { oldFileState with selectedComment := (none : struct SelectedComment),
                                              baseThreads := newBaseThreads };
      let bootstrapState1 := { bootstrapState0 with state := Map.insert(bootstrapState0.state, fileRef, newFileState) };
      FileThreadsBootstrapState.applyBaseThreads(bootstrapState1, rest)

@[lgtm, forward] def FileThreadsBootstrapState.applyCurrentThreads (bootstrapState0 : struct FileThreadsBootstrapState) (entries : list(tuple(struct ModifiedFileRef, list (struct Comment)))) : struct FileThreadsBootstrapState

@[lgtm] def FileThreadsBootstrapState.applyCurrentThreads (bootstrapState0 : struct FileThreadsBootstrapState) (entries : list(tuple(struct ModifiedFileRef, list (struct Comment)))) : struct FileThreadsBootstrapState :=
  match entries with
    | [] => bootstrapState0
    | entry :: rest =>
      let fileRef := entry.0;
      let commentsInFile := entry.1;
      let oldFileState := match bootstrapState0.state[fileRef] with
        | none => (unreachable "All files must have an existing file state" : struct ModifiedFileState)
        | some(oldFileState) => oldFileState;
      let newCurrentThreads := assembleCommentTrees(commentsInFile);
      let newFileState := { oldFileState with selectedComment := (none : struct SelectedComment),
                                              currentThreads := newCurrentThreads };
      let bootstrapState1 := { bootstrapState0 with state := Map.insert(bootstrapState0.state, fileRef, newFileState) };
      FileThreadsBootstrapState.applyCurrentThreads(bootstrapState1, rest)

/-- Whether `p` holds of every entry of `xs`; `List.all` specialized to the entries of a
`hashmap (struct ModifiedFileRef) (list (struct Comment))`. -/
@[lgtm] def CommentBootstrapState.allEntries (xs : list(tuple(struct ModifiedFileRef, list (struct Comment)))) (p : (tuple(struct ModifiedFileRef, list (struct Comment))) -> bool) : bool :=
  List.foldl(xs, true, fun (acc : bool) (x : tuple(struct ModifiedFileRef, list (struct Comment))) => acc && p(x))

@[lgtm] def CommentBootstrapState.checkFileCommentBatchesWellFormed (fileStates : hashmap (struct ModifiedFileRef) (struct ModifiedFileState)) (entries : list (tuple(struct ModifiedFileRef, list (struct Comment)))) : bool :=
  CommentBootstrapState.allEntries(entries, fun (entry : tuple(struct ModifiedFileRef, list (struct Comment))) =>
    match fileStates[entry.0] with
    | none => false
    | some(_fs) => CommentBatch.isWellFormed(entry.1))

/-- Replace the selection of the file FILEREF (whose state is FILESTATE0) with SELECTION. -/
@[lgtm] def State.withFileSelection (state0 : struct State) (fileRef : struct ModifiedFileRef) (fileState0 : struct ModifiedFileState) (selection : option (struct SelectedComment)) : struct State :=
  let fileState1 := { fileState0 with selectedComment := selection };
  let fileManager1 := { state0.fileManager with state := Map.insert(state0.fileManager.state, fileRef, fileState1) };
  { state0 with fileManager := fileManager1 }

def Model.Interface.Helpers.structDecls : List StructDecl :=
  [CommentBootstrapState, FileThreadsBootstrapState]

def Model.Interface.Helpers.funcDecls : List FuncDecl :=
  [completeCommentWithContent.finalizeTopLevel
  , completeCommentWithContent.finalizeFileScoped
  , addRemoteComments.groupComments
  , CommentBootstrapState.commentsByRef
  , CommentBootstrapState.toCommentManager
  , CommentBootstrapState.allComments
  , CommentBootstrapState.allEntries
  , CommentBootstrapState.checkFileCommentBatchesWellFormed
  , FileThreadsBootstrapState.applyBaseThreads
  , FileThreadsBootstrapState.applyCurrentThreads
  , FileThreadsBootstrapState.toModifiedFileManager
  , State.withFileSelection]

end
