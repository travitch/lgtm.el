module

public import LgtmDeepLean.Lang.Progress
public import LgtmDeepLean.Model.Program
public import LgtmDeepLean.Model.Repositories.Lemmas
meta import LgtmDeepLean.Lang.Guarantee

/-! # Progress and typing for `assignCommitsToRepositoryHistories`

The body's `unreachable` is the read of a repository's base revision, one past the oldest
commit of the changeset found in its history.  `BaseRevisionExists` is what rules it out — the
counterpart of the shallow model's precondition of the same name: every commit of the changeset a
history contains is followed by an older one.  The rest of the hypotheses are the types of the
arguments and the tables the body is run against. -/

@[expose] public section

/-- Whatever `assignCommitsToRepositoryHistories` returns is a list of repositories or the
errors that kept it from producing one. -/
theorem assignCommitsToRepositoryHistories.apply_hasType {td : TypeDecls} {gs : Globals}
    {args : List Value} {v : Value} (hDeclares : Model.Declares td gs)
    (hWellTyped : Globals.WellTyped td gs)
    (h : assignCommitsToRepositoryHistories.Apply td gs args v) :
    v.HasType td (.except (.struct "RepositoryErrors") (.list (.struct "Repository"))) :=
  h.hasType hWellTyped (hWellTyped _ _ hDeclares.assignCommitsToRepositoryHistories)

/-- `assignCommitsToRepositoryHistories` never goes wrong and always answers, with a value of its
declared type.

`hDeclares` resolves the helpers the body calls and the structs it builds; `hHistory` and
`hCommits` are the arguments' types.  `hBase` is the one invariant spent, on the body's
`unreachable`: a referenced commit's base revision is the history entry after the oldest of them,
and it exists because every commit of the changeset a history holds has an older one after it. -/
@[lgtm_progress, lgtm_result]
theorem assignCommitsToRepositoryHistories.progress {td : TypeDecls} {gs : Globals}
    {historyIndex commitsInChange : Value}
    (hDeclares : Model.Declares td gs)
    (hWellTyped : Globals.WellTyped td gs)
    (hHistory : historyIndex.HasType td
      (.list (.tuple [.string, .array (.tuple [.string, .string])])))
    (hCommits : commitsInChange.HasType td (.list .string))
    (hBase : BaseRevisionExists historyIndex commitsInChange) :
    ¬Stuck td (assignCommitsToRepositoryHistories.callEnv gs [historyIndex, commitsInChange])
        assignCommitsToRepositoryHistories.body ∧
      ∃ v, assignCommitsToRepositoryHistories.Apply td gs [historyIndex, commitsInChange] v ∧
        v.HasType td (.except (.struct "RepositoryErrors") (.list (.struct "Repository"))) := by
  obtain ⟨v, happly⟩ := assignCommitsToRepositoryHistories.apply_exists hDeclares hHistory hCommits hBase
  refine ⟨?_, v, happly, apply_hasType hDeclares hWellTyped happly⟩
  cases happly with
  | EApply _ _ hbody => exact Eval.not_stuck hbody

/-- On success, every commit of the changeset appears in the history of some returned repository. -/
theorem assignCommitsToRepositoryHistories.allCommitsInResult {td : TypeDecls} {gs : Globals}
    {historyIndex : Value} {commits : List String} {rs : List Value}
    (hDeclares : Model.Declares td gs)
    (hHistory : historyIndex.HasType td
      (.list (.tuple [.string, .array (.tuple [.string, .string])])))
    (hBase : BaseRevisionExists historyIndex (.list (commits.map .string)))
    (h : assignCommitsToRepositoryHistories.Apply td gs
      [historyIndex, .list (commits.map .string)] (.except (.ok (.list rs)))) :
    ∀ hash ∈ commits, ∃ r ∈ rs, ∃ cs, r.field? "commits" = some (.list cs) ∧
      ∃ msg, Value.tuple [.struct "GitRevision" [("hash", .string hash)], msg] ∈ cs := by
  -- The call that covers every commit is the only one there is.
  obtain ⟨v, happly, hcov⟩ := apply_exists_covers hDeclares hHistory hBase
  cases h with
  | EApply _ _ hbody =>
  cases happly with
  | EApply _ _ hbody' => exact hcov rs (Eval.unique hbody' hbody)

end
