module

public import Lgtm.Model.Basic
public import Lgtm.Model.Repositories.Helpers
meta import Lgtm.Lang.Syntax

@[expose] public section

@[lgtm] structure RepositoryErrors where
  commitsWithoutRepository : list string
  repositoriesWithoutCommits : list string

/-- Assign a list of COMMITS-IN-CHANGE to a list of REPOSITORY-PATHS.

The result is a hash table mapping each repository to commit
metadata.  The metadata includes the list of commits from COMMITS
in order and, separately, the base commit that the sequence of commits
is applied against in the repository history.

This returns a list of `lgtm-repository' objects.

This function is a wrapper around the real worker
function (`lgtm--assign-commits-to-repository-histories') that handles
interacting with git repositories.
-/
@[lgtm, private_api] def assignCommitsToRepositoryHistories (historyIndex : list (tuple(string, array(tuple(string, string))))) (commitsInChange : list string) : except (struct RepositoryErrors) (list (struct Repository)) :=
  let perRepositoryInfo0 :=
    List.foldl(historyIndex, hashmap(string, struct PerRepositoryInfo),
      fun (acc : hashmap string (struct PerRepositoryInfo)) (entry : tuple(string, array(tuple(string, string)))) =>
        Map.insert(acc, entry.0, new PerRepositoryInfo { referencedCommits = [],repoCommits = entry.1 }));

  let assigned :=
    List.foldl(commitsInChange, tuple(perRepositoryInfo0, []),
      fun (s : tuple(hashmap string (struct PerRepositoryInfo), list string)) (commit : string) =>
        match assignCommitsToRepositoryHistories.findCommitRepoIndex(commit, s.0) with
          | none => tuple(s.0, commit :: s.1)
          | some(found) => tuple(Map.insert(s.0, found.0, found.1), s.1));
  let commitsWithoutRepository := assigned.1;

  let perRepositoryInfo1 :=
    Map.map(assigned.0, fun (_repoPath : string) (info : struct PerRepositoryInfo) =>
      { info with referencedCommits := List.sortOn(info.referencedCommits, fun (i : int) => i) });

  let built :=
    List.foldl(Map.toList(perRepositoryInfo1), tuple([], []),
      fun (s : tuple(list (struct Repository), list string)) (entry : tuple(string, struct PerRepositoryInfo)) =>
        let repoPath := entry.0;
        let info := entry.1;
        match info.referencedCommits with
          | [] => tuple(s.0, repoPath :: s.1)
          | rc :: rcs =>
            let lastIdx := assignCommitsToRepositoryHistories.lastIndex(rc, rcs);
            match info.repoCommits[lastIdx + 1] with
              | none => unreachable "every referenced commit has a base revision"
              | some(baseRevision) =>
                let repoName := (match FilePath.fileName(repoPath) with | none => repoPath | some(n) => n);
                -- Only the changeset's commits, in history order (newest first).
                let commits := List.map(info.referencedCommits,
                  fun (i : int) =>
                    match info.repoCommits[i] with
                      | none => unreachable "every referenced commit is in the history"
                      | some(c) => tuple(new GitRevision { hash = c.0 }, c.1));
                let r := new Repository { name = repoName,
                                          path = repoPath,
                                          baseRevision = new GitRevision { hash = baseRevision.0 },
                                          commits = commits };
                tuple(r :: s.0, s.1));
  let repositories := built.0;
  let repositoriesWithoutCommits := built.1;

  if commitsWithoutRepository == [] && repositoriesWithoutCommits == [] then
    (ok(List.sortOn(repositories, fun (r : struct Repository) => r.name)))
  else
    (error(new RepositoryErrors { commitsWithoutRepository = commitsWithoutRepository,
                                  repositoriesWithoutCommits = repositoriesWithoutCommits }))

/-- Whether every commit of `commitsInChange` that a history of `historyIndex` holds has an older
commit after it there: `assignCommitsToRepositoryHistories.BaseRevisionExists`, checked at run time. -/
@[lgtm] def assignCommitsToRepositoryHistories.baseRevisionExists (historyIndex : list (tuple(string, array(tuple(string, string))))) (commitsInChange : list string) : bool :=
  List.foldl(historyIndex, true,
    fun (good : bool) (entry : tuple(string, array(tuple(string, string)))) =>
      List.foldl(commitsInChange, good,
        fun (good1 : bool) (commit : string) =>
          good1 &&
            (match List.findIndex(Array.toList(entry.1), fun (c : tuple(string, string)) => c.0 == commit) with
              | none => true
              | some(idx) => (match entry.1[idx + 1] with | none => false | some(_base) => true))))

/-- Return true if REPOSITORY-REF refers to REPOSITORY. -/
@[lgtm, private_api] def repositoryRefMatches (repository : struct Repository) (repositoryRef : struct RepositoryRef) : bool :=
  repository.name == repositoryRef.name &&
    repository.path == repositoryRef.path &&
    repository.baseRevision == repositoryRef.baseRevision

def Model.Repositories.structDecls : List StructDecl := [RepositoryErrors]

def Model.Repositories.funcDecls : List FuncDecl :=
  [assignCommitsToRepositoryHistories, assignCommitsToRepositoryHistories.baseRevisionExists, repositoryRefMatches]

end
