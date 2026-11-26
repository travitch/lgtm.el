module

public import LgtmDeepLean.Model.Basic
meta import LgtmDeepLean.Lang.Syntax

public import LgtmDeepLean.Model.CommentThreads.Operations

@[expose] public section

/-- Return the path of VERSION of the MODIFIED-FILE. -/
@[lgtm] def pathOfFileAtVersion (version : inductive FileVersion) (modifiedFile : struct ModifiedFileRef) : string :=
  match version with
  | Base => modifiedFile.baseFileName
  | Current => modifiedFile.currentFileName

@[lgtm] def ModifiedFileState.resetFileState (fileState : struct ModifiedFileState) : struct ModifiedFileState :=
  new ModifiedFileState { ref = fileState.ref
                        ,  fileRef = fileState.fileRef
                        ,  selectedComment = (none : struct SelectedComment)
                        ,  baseThreads = CommentThreads.empty()
                        ,  currentThreads = CommentThreads.empty()
                        }

@[lgtm] def ModifiedFileManager.resetCommentState (fileState : struct ModifiedFileManager) : struct ModifiedFileManager :=
  let newState := Map.map(fileState.state, fun (_r : struct ModifiedFileRef) (s : struct ModifiedFileState) => ModifiedFileState.resetFileState(s));
  new ModifiedFileManager { modifiedFiles = fileState.modifiedFiles
                          , state = newState
                          }

@[lgtm] def ModifiedFileManager.modifiedFileCommentCount (manager : struct ModifiedFileManager) (fileRef : struct ModifiedFileRef) : int :=
  let fileState := match manager.state[fileRef] with
    | none => (unreachable "All modified files are required to be present in the ModifiedFileManager" : struct ModifiedFileState)
    | some(s) => s;
  CommentThreads.commentCount(fileState.baseThreads) + CommentThreads.commentCount(fileState.currentThreads)

@[lgtm] def ModifiedFileState.threadsFor (modifiedFileState : struct ModifiedFileState) (v : inductive FileVersion) : struct CommentThreads :=
  match v with
    | Base => modifiedFileState.baseThreads
    | Current => modifiedFileState.currentThreads

def Model.Files.funcDecls : List FuncDecl :=
  [pathOfFileAtVersion, ModifiedFileState.resetFileState, ModifiedFileManager.resetCommentState, ModifiedFileManager.modifiedFileCommentCount, ModifiedFileState.threadsFor]

end
