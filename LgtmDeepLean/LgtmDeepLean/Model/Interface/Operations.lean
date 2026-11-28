module

public import LgtmDeepLean.Model.Basic
meta import LgtmDeepLean.Lang.Syntax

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

def Model.Interface.funcDecls : List FuncDecl :=
  [cancelCommentCreation, completeCommentWithContent]


end
