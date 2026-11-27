module

public import LgtmDeepLean.Model.Basic
meta import LgtmDeepLean.Lang.Syntax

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

def Model.Interface.Helpers.funcDecls : List FuncDecl :=
  [completeCommentWithContent.finalizeTopLevel, completeCommentWithContent.finalizeFileScoped]

end
