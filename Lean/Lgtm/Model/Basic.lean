module

public import Lgtm.Lang.Eval
public import Lgtm.Lang.Syntax
meta import Lgtm.Lang.Syntax

/-! Public and exposed: proofs unfold these declarations to reach their `Expression`s, and type
tables built from them are read by `rfl`. -/
@[expose] public section

@[lgtm, public_api] structure CommentRef where
  id : string

@[lgtm] structure FileRef where
  path : string

@[lgtm, public_api] inductive FileVersion where
  | Base
  | Current

@[lgtm] inductive ThreadLocation where
  | TopLevel
  | LineNumber(int)

@[lgtm] def ThreadLocation.isTopLevel (l : inductive ThreadLocation) : bool :=
  match l with
  | TopLevel => true
  | LineNumber(_n) => false

@[lgtm] structure GitRevision where
  hash : string

@[lgtm] structure RepositoryRef where
  name : string
  path : string
  baseRevision: struct GitRevision

@[lgtm, public_api] inductive ModificationType where
  | Modified
  | Added
  | Deleted
  | Renamed
  | Copied
  | TypeChange

@[lgtm] structure ModifiedFileRef where
  repositoryRef : struct RepositoryRef
  modificationType : inductive ModificationType
  baseFileName : string
  -- `none` when there is no such version (an added or deleted file)
  baseFileHash : option (struct GitRevision)
  currentFileName : string
  currentFileHash : option (struct GitRevision)

@[lgtm, public_api] structure CommentFileLocation where
  version : inductive FileVersion
  fileRef : struct ModifiedFileRef
  startLine : int
  -- `none` when the backend does not track columns
  startColumn : option int
  endLine : int
  endColumn : option int

@[lgtm, public_api] inductive CommentLocation where
  | TopLevel
  | FileLocation(struct CommentFileLocation)

@[lgtm, public_api] structure ServerId where
  id : string

@[lgtm, public_api] structure Comment where
  ref : struct CommentRef
  backendId : option (struct ServerId)
  location : inductive CommentLocation
  author : string
  createdTimestamp : int
  updatedTimestamp : int
  parent : option (struct ServerId)
  replyToId : option (struct ServerId)
  content : string
  isPublished : bool

@[lgtm] def Comment.isPersistedToServer (c : struct Comment) : bool :=
  match c.backendId with
  | none => false
  | some(_t) => true

@[lgtm] structure CommentThread where
  value : struct CommentRef
  children : list (struct CommentRef)

@[lgtm] structure CommentThreads where
  commentTreeNodes : hashmap (struct CommentRef) (struct CommentThread)
  serverCommentIds : hashmap (struct ServerId) (struct CommentRef)
  locationRoots : hashmap (inductive ThreadLocation) (list (struct CommentRef))

@[lgtm] def CommentThreads.empty : struct CommentThreads :=
   new CommentThreads { commentTreeNodes = hashmap(struct CommentRef, struct CommentThread),
                        serverCommentIds = hashmap(struct ServerId, struct CommentRef),
                        locationRoots = hashmap(inductive ThreadLocation, list (struct CommentRef))
                      }

@[lgtm] structure SelectedComment where
  version : inductive FileVersion
  thread : struct CommentThread
  comment : struct CommentRef

@[lgtm] structure CommentManager where
  comments : hashmap (struct CommentRef) (struct Comment)
  topLevelThreads : struct CommentThreads
  selectedComment : option (struct SelectedComment)

@[lgtm, public_api] structure Repository where
  name : string
  path : string
  baseRevision : struct GitRevision
  commits : list (tuple(struct GitRevision, string))

-- TODO: Need boolean conjunction
--
-- @[lgtm] def repositoryRefMatches (repository : struct Repository)
--   (ref : struct RepositoryRef) : bool

@[lgtm] structure ModifiedFileState where
  ref : struct ModifiedFileRef
  fileRef : struct FileRef
  selectedComment : option (struct SelectedComment)
  baseThreads : struct CommentThreads
  currentThreads : struct CommentThreads

@[lgtm] structure ModifiedFileManager where
  state : hashmap (struct ModifiedFileRef) (struct ModifiedFileState)
  modifiedFiles : list (struct ModifiedFileRef)

@[lgtm, public_api] structure ChangesetStatus where
  status : string

@[lgtm, public_api] structure Configuration where
  user : string
  changesetId : string
  repositories : list (struct Repository)
  author : string
  changesetUrl : string
  createdAt : int
  state : struct ChangesetStatus
  changesetTitle : string
  changesetDescription : string
  reviewStateBackend : opaque
  createReviewCommentFunction : (struct ModifiedFileManager, struct Comment) -> option (struct ServerId)
  getRemoteConversationsFunction : (struct ModifiedFileManager) -> option (list (struct Comment))
  updateReviewCommentFunction : (struct Comment) -> option (struct ServerId)
  deleteReviewCommentFunction : (struct Comment) -> string
  submitReviewFunction : () -> string
  approveReviewFunction : () -> string
  shutdownHook : () -> string


@[lgtm] structure State where
  configuration : struct Configuration
  activeReviewedFile : option (struct ModifiedFileRef)
  commentBeingEdited : option (struct Comment)
  commentManager : struct CommentManager
  fileManager : struct ModifiedFileManager

/-! ## Declarations collected into `modelProgram`

Add new declarations to the list for their kind; `Model.Tests` reports any left out. -/

def Model.Basic.structDecls : List StructDecl :=
  [CommentRef, FileRef, GitRevision, RepositoryRef, ModifiedFileRef,
   CommentFileLocation, ServerId, Comment, CommentThread, CommentThreads,
   SelectedComment, CommentManager, Repository, ModifiedFileState,
   ModifiedFileManager, ChangesetStatus, Configuration, State]

def Model.Basic.inductiveDecls : List InductiveDecl :=
  [FileVersion, ThreadLocation, ModificationType, CommentLocation]

def Model.Basic.funcDecls : List FuncDecl :=
  [CommentThreads.empty, ThreadLocation.isTopLevel, Comment.isPersistedToServer]

end
