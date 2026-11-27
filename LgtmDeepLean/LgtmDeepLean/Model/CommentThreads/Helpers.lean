module

public import LgtmDeepLean.Model.Basic
meta import LgtmDeepLean.Lang.Syntax

/-! Run-time checks over the inputs of `Model.CommentThreads.Operations`. -/

@[expose] public section

/-- Whether `comments` is a batch `assembleCommentTrees` may be called on: `CommentBatch.WellFormed`
less `hasType`, which the parameter's type pays for (`CommentBatch.wellFormed_of_isWellFormed`).

Each clause is a search for a comment that violates it. -/
@[lgtm] def CommentBatch.isWellFormed (comments : list (struct Comment)) : bool :=
  let backendIds := match List.findIndex(comments, fun (c : struct Comment) =>
      match c.backendId with
        | none => true
        | some(_sid) => false) with
    | none => true
    | some(_i) => false;
  let parentsInBatch := match List.findIndex(comments, fun (c : struct Comment) =>
      match c.parent with
        | none => false
        | some(pid) =>
          match List.findIndex(comments, fun (c2 : struct Comment) => c2.backendId == some(pid)) with
            | none => true
            | some(_j) => false) with
    | none => true
    | some(_i) => false;
  -- Exactly one comment carries each comment's ref: `refsDistinguish` and `nodup` together.
  let refsUnique := match List.findIndex(comments, fun (c : struct Comment) =>
      not (List.length(List.filter(comments, fun (c2 : struct Comment) => c2.ref == c.ref)) == 1)) with
    | none => true
    | some(_i) => false;
  let parentsCreatedBefore := match List.findIndex(comments, fun (c : struct Comment) =>
      match c.parent with
        | none => false
        | some(pid) =>
          match List.findIndex(comments, fun (c2 : struct Comment) =>
              c2.backendId == some(pid) && not (c2.createdTimestamp < c.createdTimestamp)) with
            | none => false
            | some(_j) => true) with
    | none => true
    | some(_i) => false;
  backendIds && parentsInBatch && refsUnique && parentsCreatedBefore

def Model.CommentThreads.Helpers.funcDecls : List FuncDecl :=
  [CommentBatch.isWellFormed]

end
