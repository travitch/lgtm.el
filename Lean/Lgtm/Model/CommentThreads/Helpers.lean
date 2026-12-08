module

public import LgtmDeepLean.Model.Basic
meta import LgtmDeepLean.Lang.Syntax

/-! Run-time checks over the inputs of `Model.CommentThreads.Operations`. -/

@[expose] public section

/-- What `CommentBatch.isWellFormed` has learned from the comments scanned so far. -/
@[lgtm] structure BatchScan where
  seenRefs : hashmap (struct CommentRef) bool
  -- Newest createdTimestamp among the comments carrying each server id.
  latestCreated : hashmap (struct ServerId) int
  -- Oldest createdTimestamp among the replies naming each server id as parent.
  earliestReply : hashmap (struct ServerId) int

/-- Whether `comments` is a batch `assembleCommentTrees` may be called on: `CommentBatch.WellFormed`
less `hasType`, which the parameter's type pays for (`CommentBatch.wellFormed_of_isWellFormed`).

One fold over the batch; `none` is a violation found.  Each comment is checked against the
summary of those before it, first as a parent and then as a reply, so a comment naming itself as
parent fails `ts < ts`.  The parents never carried are found from the summary at the end. -/
@[lgtm] def CommentBatch.isWellFormed (comments : list (struct Comment)) : bool :=
  let init := new BatchScan { seenRefs = hashmap(struct CommentRef, bool)
                            , latestCreated = hashmap(struct ServerId, int)
                            , earliestReply = hashmap(struct ServerId, int) };
  let scanned := List.foldl(comments, some(init),
    fun (acc : option (struct BatchScan)) (c : struct Comment) =>
      match acc with
        | none => none : struct BatchScan
        | some(s) =>
          match c.backendId with
            | none => none : struct BatchScan
            | some(sid) =>
              match s.seenRefs[c.ref] with
                | none => (
                  -- As a parent: every reply to it seen so far is newer.
                  let asParentOk := match s.earliestReply[sid] with
                    | none => true
                    | some(t) => c.createdTimestamp < t;
                  let s1 := { s with
                      seenRefs := Map.insert(s.seenRefs, c.ref, true)
                    , latestCreated := Map.insert(s.latestCreated, sid,
                        match s.latestCreated[sid] with
                          | none => c.createdTimestamp
                          | some(t) => Comparable.max(t, c.createdTimestamp)) };
                  -- As a reply: every comment carrying its parent seen so far is older.
                  match c.parent with
                    | none => if asParentOk then (some(s1)) else (none : struct BatchScan)
                    | some(pid) =>
                      let asReplyOk := match s1.latestCreated[pid] with
                        | none => true
                        | some(t) => t < c.createdTimestamp;
                      if asParentOk && asReplyOk then (some({ s1 with
                          earliestReply := Map.insert(s1.earliestReply, pid,
                            match s1.earliestReply[pid] with
                              | none => c.createdTimestamp
                              | some(t) => Comparable.min(t, c.createdTimestamp)) }))
                      else (none : struct BatchScan))
                -- The ref is already taken.
                | some(_b) => none : struct BatchScan);
  match scanned with
    | none => false
    | some(s) =>
      -- Every parent a reply named is carried by some comment.
      match List.findIndex(Map.toList(s.earliestReply), fun (p : tuple(struct ServerId, int)) =>
          match s.latestCreated[p.0] with
            | none => true
            | some(_t) => false) with
        | none => true
        | some(_i) => false

def Model.CommentThreads.Helpers.structDecls : List StructDecl :=
  [BatchScan]

def Model.CommentThreads.Helpers.funcDecls : List FuncDecl :=
  [CommentBatch.isWellFormed]

end
