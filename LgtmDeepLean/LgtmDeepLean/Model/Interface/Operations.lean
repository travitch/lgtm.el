module

public import LgtmDeepLean.Model.Basic
meta import LgtmDeepLean.Lang.Syntax

public import LgtmDeepLean.Model.CommentThreads.Helpers
public import LgtmDeepLean.Model.CommentThreads.Operations
public import LgtmDeepLean.Model.Files.Operations
public import LgtmDeepLean.Model.Interface.Helpers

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
        match state0.configuration.createComment(comment1) with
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
  let maybeConversations := state0.configuration.getRemoteConversations(state0.fileManager);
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

    A no-op if there is no active reviewed file or no selected comment. -/
@[lgtm, public_api] def selectNextThread (state0 : struct State) (version : inductive FileVersion) : struct State :=
  match state0.activeReviewedFile with
    | none => state0
    | some(fileRef) =>
      match state0.fileManager.state[fileRef] with
        | none => (unreachable "The active reviewed file must be in the file manager" : struct State)
        | some(fileState0) =>
          match fileState0.selectedComment with
            | none => state0
            | some(selection0) =>
              let threads := ModifiedFileState.threadsFor(fileState0, version);
              let selection1 := CommentThreads.nextThread(threads, state0.commentManager, version, selection0);
              State.withFileSelection(state0, fileRef, fileState0, selection1)

/-- Select the previous thread in VERSION of the active reviewed file.

    A no-op if there is no active reviewed file or no selected comment. -/
@[lgtm, public_api] def selectPreviousThread (state0 : struct State) (version : inductive FileVersion) : struct State :=
  match state0.activeReviewedFile with
    | none => state0
    | some(fileRef) =>
      match state0.fileManager.state[fileRef] with
        | none => (unreachable "The active reviewed file must be in the file manager" : struct State)
        | some(fileState0) =>
          match fileState0.selectedComment with
            | none => state0
            | some(selection0) =>
              let threads := ModifiedFileState.threadsFor(fileState0, version);
              let selection1 := CommentThreads.previousThread(threads, state0.commentManager, version, selection0);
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

def Model.Interface.funcDecls : List FuncDecl :=
  [cancelCommentCreation, completeCommentWithContent, addRemoteComments,
   selectNextThread, selectPreviousThread, selectNextComment, selectPreviousComment]


end
