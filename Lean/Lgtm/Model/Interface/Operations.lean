module

public import Lgtm.Model.Basic
meta import Lgtm.Lang.Syntax

public import Lgtm.Model.CommentThreads.Helpers
public import Lgtm.Model.CommentThreads.Operations
public import Lgtm.Model.Files.Operations
public import Lgtm.Model.Interface.Helpers

@[expose] public section

@[lgtm, public_api] def cancelCommentCreation (state0 : struct State) : except string (struct State) :=
  let state1 := { state0 with commentBeingEdited := none : struct Comment };
  ok(state1) : string

@[lgtm, public_api] def completeCommentWithContent (state0 : struct State) (newContent : string) : except string tuple(struct State, struct Comment) :=
  match state0.commentBeingEdited with
    | none => error("No active comment") : tuple(struct State, struct Comment)
    | some(comment0) =>
      if String.length(newContent) == 0 then (error("Comments cannot be empty") : tuple(struct State, struct Comment))
      else (
        let comment1 := { comment0 with content := newContent };
        match state0.configuration.createReviewCommentFunction(state0.fileManager, comment1) with
          | none => error("Failed to create the comment on the server") : tuple(struct State, struct Comment)
          | some(serverId) =>
            let comment2 := { comment1 with backendId := some(serverId) };
            match comment2.location with
              | TopLevel =>
                let state1 := completeCommentWithContent.finalizeTopLevel(state0, comment2);
                ok(tuple(state1, comment2)) : string
              | FileLocation(loc) =>
                let fileRef := loc.fileRef;
                match state0.fileManager.state[fileRef] with
                  | none => error("Unexpected file") : tuple(struct State, struct Comment)
                  | some(modifiedFileState) =>
                    let state1 := completeCommentWithContent.finalizeFileScoped(state0, comment2, loc, fileRef, modifiedFileState);
                    ok(tuple(state1, comment2)) : string
      )

/-- Bulk-loads all comments from the server.

    This creates a new state based on STATE0.  Fails (leaving the state unchanged)
    if the server's batch doesn't satisfy the structural invariants that we
    expect (see `lgtm--assemble-comment-trees`). -/
@[lgtm, public_api] def addRemoteComments (state0 : struct State) : except string (struct State) :=
  let maybeConversations := state0.configuration.getRemoteConversationsFunction(state0.fileManager);
  match maybeConversations with
    | none => error("Failed to fetch remote conversations") : struct State
    | some(comments) =>
      let bootstrapState0 := new CommentBootstrapState { topLevelComments = [:struct Comment],
                                                         baseComments = hashmap(struct ModifiedFileRef, list(struct Comment)),
                                                         currentComments = hashmap(struct ModifiedFileRef, list(struct Comment))};
      let bootstrapState1 := addRemoteComments.groupComments(bootstrapState0, comments);
      if CommentBatch.isWellFormed(bootstrapState1.topLevelComments) &&
         CommentBootstrapState.checkFileCommentBatchesWellFormed(state0.fileManager.state, Map.toList(bootstrapState1.baseComments)) &&
         CommentBootstrapState.checkFileCommentBatchesWellFormed(state0.fileManager.state, Map.toList(bootstrapState1.currentComments)) then (
        let noCommentFileManager := ModifiedFileManager.resetCommentState(state0.fileManager);
        let fileBootstrapState0 := new FileThreadsBootstrapState { state = noCommentFileManager.state };
        let fileBootstrapState1 := FileThreadsBootstrapState.applyBaseThreads(fileBootstrapState0, Map.toList(bootstrapState1.baseComments));
        let fileBootstrapState2 := FileThreadsBootstrapState.applyCurrentThreads(fileBootstrapState1, Map.toList(bootstrapState1.currentComments));
        let state1 := { state0 with commentBeingEdited := (none : struct Comment),
                                    commentManager := CommentBootstrapState.toCommentManager(bootstrapState1),
                                    fileManager := FileThreadsBootstrapState.toModifiedFileManager(fileBootstrapState2, state0.fileManager) };
        ok(state1) : string
      ) else (
        error("Malformed comments returned by the server violated the required structural invariants") : struct State
      )

/-- Select the next thread in VERSION of the active reviewed file.

    A no-op if there is no active reviewed file.  With no selected comment,
    selects the first thread. -/
@[lgtm, public_api] def selectNextThread (state0 : struct State) (version : inductive FileVersion) : struct State :=
  match state0.activeReviewedFile with
    | none => state0
    | some(fileRef) =>
      match state0.fileManager.state[fileRef] with
        | none => (unreachable "The active reviewed file must be in the file manager" : struct State)
        | some(fileState0) =>
          let threads := ModifiedFileState.threadsFor(fileState0, version);
          let selection1 := CommentThreads.nextThread(threads, state0.commentManager, version, fileState0.selectedComment);
          State.withFileSelection(state0, fileRef, fileState0, selection1)

/-- Select the previous thread in VERSION of the active reviewed file.

    A no-op if there is no active reviewed file.  With no selected comment,
    selects the last thread. -/
@[lgtm, public_api] def selectPreviousThread (state0 : struct State) (version : inductive FileVersion) : struct State :=
  match state0.activeReviewedFile with
    | none => state0
    | some(fileRef) =>
      match state0.fileManager.state[fileRef] with
        | none => (unreachable "The active reviewed file must be in the file manager" : struct State)
        | some(fileState0) =>
          let threads := ModifiedFileState.threadsFor(fileState0, version);
          let selection1 := CommentThreads.previousThread(threads, state0.commentManager, version, fileState0.selectedComment);
          State.withFileSelection(state0, fileRef, fileState0, selection1)

/-- Select the next comment in the selected thread of the active reviewed file.

    A no-op if there is no active reviewed file or no selected comment. -/
@[lgtm, public_api] def selectNextComment (state0 : struct State) : struct State :=
  match state0.activeReviewedFile with
    | none => state0
    | some(fileRef) =>
      match state0.fileManager.state[fileRef] with
        | none => (unreachable "The active reviewed file must be in the file manager" : struct State)
        | some(fileState0) =>
          match fileState0.selectedComment with
            | none => state0
            | some(selection0) =>
              let threads := ModifiedFileState.threadsFor(fileState0, selection0.version);
              let selection1 := CommentThreads.nextCommentInThread(threads, state0.commentManager, selection0);
              State.withFileSelection(state0, fileRef, fileState0, some(selection1))

/-- Select the previous comment in the selected thread of the active reviewed file.

    A no-op if there is no active reviewed file or no selected comment. -/
@[lgtm, public_api] def selectPreviousComment (state0 : struct State) : struct State :=
  match state0.activeReviewedFile with
    | none => state0
    | some(fileRef) =>
      match state0.fileManager.state[fileRef] with
        | none => (unreachable "The active reviewed file must be in the file manager" : struct State)
        | some(fileState0) =>
          match fileState0.selectedComment with
            | none => state0
            | some(selection0) =>
              let threads := ModifiedFileState.threadsFor(fileState0, selection0.version);
              let selection1 := CommentThreads.previousCommentInThread(threads, state0.commentManager, selection0);
              State.withFileSelection(state0, fileRef, fileState0, some(selection1))

/-- The state a review of MODIFIEDFILES under CONFIGURATION starts in: every file
    tracked with no comments, and no selection, active file or comment being edited. -/
@[lgtm, private_api] def State.initial (configuration : struct Configuration) (modifiedFiles : list (struct ModifiedFileRef)) : struct State :=
  let fileStates := List.foldl(modifiedFiles, hashmap(struct ModifiedFileRef, struct ModifiedFileState),
    fun (acc : hashmap (struct ModifiedFileRef) (struct ModifiedFileState)) (f : struct ModifiedFileRef) =>
      Map.insert(acc, f, new ModifiedFileState { ref = f,
                                                 fileRef = new FileRef { path = f.currentFileName },
                                                 selectedComment = (none : struct SelectedComment),
                                                 baseThreads = CommentThreads.empty(),
                                                 currentThreads = CommentThreads.empty() }));
  new State { configuration = configuration,
              activeReviewedFile = (none : struct ModifiedFileRef),
              commentBeingEdited = (none : struct Comment),
              commentManager = new CommentManager { comments = hashmap(struct CommentRef, struct Comment),
                                                    topLevelThreads = CommentThreads.empty(),
                                                    selectedComment = (none : struct SelectedComment) },
              fileManager = new ModifiedFileManager { state = fileStates, modifiedFiles = modifiedFiles } }

/-- Make FILEREF the active reviewed file, or clear it if FILEREF is none.

    Fails if FILEREF is not tracked by the file manager. -/
@[lgtm, private_api] def setActiveReviewedFile (state0 : struct State) (fileRef : option (struct ModifiedFileRef)) : except string (struct State) :=
  match fileRef with
    | none => ok({ state0 with activeReviewedFile := (none : struct ModifiedFileRef) }) : string
    | some(ref) =>
      match state0.fileManager.state[ref] with
        | none => error("The file is not part of the review") : struct State
        | some(_fileState) => ok({ state0 with activeReviewedFile := some(ref) }) : string

/-- Start editing COMMENT, which is not yet on the server.

    Fails if COMMENT's file is not part of the review, if its ref is already in
    the threads it would be added to, or if it replies to something those
    threads do not hold. -/
@[lgtm, private_api] def beginCommentCreation (state0 : struct State) (comment : struct Comment) : except string (struct State) :=
  let pool := match comment.location with
    | TopLevel => some(state0.commentManager.topLevelThreads)
    | FileLocation(loc) =>
      ( match state0.fileManager.state[loc.fileRef] with
          | none => (none : struct CommentThreads)
          | some(fileState) => some(ModifiedFileState.threadsFor(fileState, loc.version)) );
  match pool with
    | none => error("The comment's file is not part of the review") : struct State
    | some(threads) =>
      match threads.commentTreeNodes[comment.ref] with
        | none =>
          ( match comment.parent with
              | none => ok({ state0 with commentBeingEdited := some(comment) }) : string
              | some(pid) =>
                match threads.serverCommentIds[pid] with
                  | none => error("The comment replies to an unknown comment") : struct State
                  | some(_parentRef) => ok({ state0 with commentBeingEdited := some(comment) }) : string )
        | some(_node) => error("The comment is already registered") : struct State

/-- Clear the selected comment of the active reviewed file.

    A no-op if there is no active reviewed file. -/
@[lgtm, private_api] def clearSelection (state0 : struct State) : struct State :=
  match state0.activeReviewedFile with
    | none => state0
    | some(fileRef) =>
      match state0.fileManager.state[fileRef] with
        | none => (unreachable "The active reviewed file must be in the file manager" : struct State)
        | some(fileState0) => State.withFileSelection(state0, fileRef, fileState0, (none : struct SelectedComment))

def Model.Interface.funcDecls : List FuncDecl :=
  [cancelCommentCreation, completeCommentWithContent, addRemoteComments,
   selectNextThread, selectPreviousThread, selectNextComment, selectPreviousComment,
   State.initial, setActiveReviewedFile, beginCommentCreation, clearSelection]


end
