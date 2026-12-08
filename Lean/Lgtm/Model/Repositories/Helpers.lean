module

public import LgtmDeepLean.Model.Basic
meta import LgtmDeepLean.Lang.Syntax

/-! Internal helpers of `Model.Repositories.Operations`; not to be called directly. -/

@[expose] public section

/-- One repository's history, with the indices of the changeset's commits found in it. -/
@[lgtm] structure PerRepositoryInfo where
  referencedCommits : list int
  repoCommits : array (tuple(string, string))

@[lgtm] def addCommitRef (idx : int) (info : struct PerRepositoryInfo) : struct PerRepositoryInfo :=
  { info with referencedCommits := idx :: info.referencedCommits }

/-- Record a reference to `commit` in the first repository of `perRepositoryInfo` whose history
contains it, returning that repository's path along with its updated info. -/
@[lgtm] def assignCommitsToRepositoryHistories.findCommitRepoIndex (commit : string) (perRepositoryInfo : hashmap string (struct PerRepositoryInfo)) : option (tuple(string, struct PerRepositoryInfo)) :=
  List.foldl(Map.toList(perRepositoryInfo), (none : tuple(string, struct PerRepositoryInfo)),
    fun (found : option (tuple(string, struct PerRepositoryInfo))) (entry : tuple(string, struct PerRepositoryInfo)) =>
      match found with
        | none =>
          let info := entry.1;
          let hashes := Array.toList(info.repoCommits);
          (match List.findIndex(hashes, fun (c : tuple(string, string)) => c.0 == commit) with
            | none => (none : tuple(string, struct PerRepositoryInfo))
            | some(idx) => some(tuple(entry.0, addCommitRef(idx, info))))
        | some(_f) => found)

@[lgtm, forward] def assignCommitsToRepositoryHistories.lastIndex (idx : int) (rest : list int) : int

/-- The last of `idx :: rest`. -/
@[lgtm] def assignCommitsToRepositoryHistories.lastIndex (idx : int) (rest : list int) : int :=
  match rest with
    | [] => idx
    | next :: rest1 => assignCommitsToRepositoryHistories.lastIndex(next, rest1)

def Model.Repositories.Helpers.structDecls : List StructDecl := [PerRepositoryInfo]

def Model.Repositories.Helpers.funcDecls : List FuncDecl :=
  [addCommitRef, assignCommitsToRepositoryHistories.findCommitRepoIndex,
   assignCommitsToRepositoryHistories.lastIndex]

end
