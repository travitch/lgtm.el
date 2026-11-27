module

public import LgtmDeepLean.Model.Basic
meta import LgtmDeepLean.Lang.Syntax

public import LgtmDeepLean.Model.CommentThreads.Operations
public import LgtmDeepLean.Model.Files.Operations

@[expose] public section

@[lgtm] def cancelCommentCreation (state0 : struct State) : except string (struct State) :=
  let state1 := { state0 with commentBeingEdited := none : struct Comment };
  ok(state1) : string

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
      let modifiedFileState1 := { modifiedFileState with baseThreads := threadsForFile1 };
      let newFileManagerState := Map.insert(state0.fileManager.state, fileRef, modifiedFileState1);
      let fileManager1 := { state0.fileManager with state := newFileManagerState };
      { state0 with commentBeingEdited := none : struct Comment,
                    commentManager := commentManager1,
                    fileManager := fileManager1 }
    | Current =>
      let modifiedFileState1 := { modifiedFileState with currentThreads := threadsForFile1 };
      let newFileManagerState := Map.insert(state0.fileManager.state, fileRef, modifiedFileState1);
      let fileManager1 := { state0.fileManager with state := newFileManagerState };
      { state0 with commentBeingEdited := none : struct Comment,
                    commentManager := commentManager1,
                    fileManager := fileManager1 }

@[lgtm] def completeCommentWithContent (state0 : struct State) (newContent : string) : except string tuple(struct State, struct Comment) :=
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

def Model.Interface.funcDecls : List FuncDecl :=
  [cancelCommentCreation, completeCommentWithContent, completeCommentWithContent.finalizeTopLevel, completeCommentWithContent.finalizeFileScoped]


end
