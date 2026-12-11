module

public import Lgtm.Lang.Progress
public import Lgtm.Model.Program
public import Lgtm.Model.Repositories.Lemmas
meta import Lgtm.Lang.Guarantee

/-! # Progress and typing for `assignCommitsToRepositoryHistories`

The body's `unreachable`s are the read of a repository's base revision, one past the oldest
commit of the changeset found in its history, and the reads of its referenced commits, which are
before it.  `BaseRevisionExists` is what rules them out — the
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
`unreachable`s: a referenced commit is in its history, and a referenced commit's base revision is the history entry after the oldest of them,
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
  | EApply _ _ hbody' => exact (hcov rs (Eval.unique hbody' hbody)).1

/-- On success, every commit a returned repository lists is a commit of the changeset. -/
theorem assignCommitsToRepositoryHistories.resultCommitsInChange {td : TypeDecls} {gs : Globals}
    {historyIndex : Value} {commits : List String} {rs : List Value}
    (hDeclares : Model.Declares td gs)
    (hHistory : historyIndex.HasType td
      (.list (.tuple [.string, .array (.tuple [.string, .string])])))
    (hBase : BaseRevisionExists historyIndex (.list (commits.map .string)))
    (h : assignCommitsToRepositoryHistories.Apply td gs
      [historyIndex, .list (commits.map .string)] (.except (.ok (.list rs)))) :
    ∀ r ∈ rs, ∃ cs, r.field? "commits" = some (.list cs) ∧ ∀ x ∈ cs, ∃ hash ∈ commits,
      ∃ msg : String, x = .tuple [.struct "GitRevision" [("hash", .string hash)], .string msg] := by
  obtain ⟨v, happly, hcov⟩ := apply_exists_covers hDeclares hHistory hBase
  cases h with
  | EApply _ _ hbody =>
  cases happly with
  | EApply _ _ hbody' => exact (hcov rs (Eval.unique hbody' hbody)).2

/-- `baseRevisionExists` answering `true` establishes `BaseRevisionExists`. -/
theorem assignCommitsToRepositoryHistories.baseRevisionExists_sound {td : TypeDecls}
    {gs : Globals} {historyIndex commitsInChange : Value}
    (h : assignCommitsToRepositoryHistories.baseRevisionExists.Apply td gs
      [historyIndex, commitsInChange] (.bool true)) :
    BaseRevisionExists historyIndex commitsInChange := by
  intro entries commits hh hc path arr hmem
  subst hh hc
  cases h with
  | EApply _ _ hbody =>
  obtain ⟨vs, a, accs, cb, cg, ps, body, he, hi, hf, hlen, hev, hlast⟩ := Eval.listFoldl_inv hbody
  have he := Eval.varRef_inv he
  simp [lgtm_env, assignCommitsToRepositoryHistories.baseRevisionExists] at he
  subst he
  cases hi
  cases Eval.lam_inv hf
  -- The outer fold over the histories: each step stays `true` only if it started so.
  refine (List.foldSteps_back (P := (· = Value.bool true))
    (G := fun u => ∀ path arr, u = .tuple [path, .array arr] → Repositories.BaseFor commits arr)
    hlen ?_ hlast.symm).2 _ hmem path arr rfl
  rintro ⟨⟨acc, u⟩, acc'⟩ hp (rfl : acc' = _)
  obtain ⟨vs2, a2, accs2, cb2, cg2, ps2, body2, he2, hi2, hf2, hlen2, hev2, hlast2⟩ :=
    Eval.listFoldl_inv (hev _ hp)
  have he2 := Eval.varRef_inv he2
  simp [lgtm_env, assignCommitsToRepositoryHistories.baseRevisionExists] at he2
  subst he2
  have hi2 := Eval.varRef_inv hi2
  simp [lgtm_env] at hi2
  subst hi2
  cases Eval.lam_inv hf2
  -- The inner fold over the commits, started from the outer accumulator.
  have hinner := List.foldSteps_back (P := (· = Value.bool true))
    (G := fun cv => ∀ s, cv = Value.string s → ∀ path arr, u = .tuple [path, .array arr] →
      ∀ n, arr.toList.findIdx? (Repositories.hashIs s) = some n → n + 1 < arr.size)
    hlen2 ?_ hlast2.symm
  · exact ⟨hinner.1, fun path arr hu c hc n hn =>
      hinner.2 _ (List.mem_map_of_mem hc) c rfl path arr hu n hn⟩
  rintro ⟨⟨g, cv⟩, g'⟩ hq (rfl : g' = _)
  cases hev2 _ hq with
  | EBoolAndTrue _ _ hl hr =>
  refine ⟨by simpa [lgtm_env] using Eval.varRef_inv hl, ?_⟩
  rintro s rfl path arr rfl n hn
  -- The history the search and the index both read.
  have hentry : ∀ {env : Env} {a : Array Value},
      env.lookup "entry" = some (.tuple [path, .array arr]) →
      Eval td env (.tupleGet (.varRef "entry") 1) (.array a) → a = arr := fun hx ha => by
    obtain ⟨tvs, ht, hi⟩ := Eval.tupleGet_inv ha
    rw [Eval.varRef_inv ht] at hx
    cases hx
    simpa using hi.symm
  cases hr with
  | EOptionMatchNone _ _ _ _ hs _ =>
    obtain ⟨vs, cb, cg, ps, body, hl, hfn, ⟨_, _, _, _, _, _, hv⟩ | ⟨hall, -⟩⟩ :=
      Eval.listFindIndex_inv hs
    · cases hv
    obtain ⟨arr', ha, hvs⟩ := Eval.arrayToList_inv hl
    cases hvs
    obtain rfl := hentry (by simp [lgtm_env]) ha
    cases Eval.lam_inv hfn
    have hnone : arr'.toList.findIdx? (Repositories.hashIs s) = none :=
      List.findIdx?_eq_none_iff.mpr fun u hu =>
        Repositories.hashIs_of_eval (by simp [lgtm_env]) (by simp [lgtm_env]) (hall u hu)
    simp [hnone] at hn
  | EOptionMatchSome _ _ _ _ hs h =>
    obtain ⟨vs, cb, cg, ps, body, hl, hfn, ⟨pre, w, post, hsplit, hpre, hw, hv⟩ | ⟨-, hv⟩⟩ :=
      Eval.listFindIndex_inv hs
    rotate_left
    · cases hv
    obtain ⟨arr', ha, hvs⟩ := Eval.arrayToList_inv hl
    cases hvs
    obtain rfl := hentry (by simp [lgtm_env]) ha
    cases Eval.lam_inv hfn
    have hidx := Repositories.findIdx?_of_first (p := Repositories.hashIs s) hsplit
      (fun u hu => Repositories.hashIs_of_eval (by simp [lgtm_env]) (by simp [lgtm_env]) (hpre u hu))
      (Repositories.hashIs_of_eval (by simp [lgtm_env]) (by simp [lgtm_env]) hw)
    rw [hidx] at hn
    cases hn
    cases hv
    -- The index one past the match is in range.
    cases h with
    | EOptionMatchNone _ _ _ _ _ hf => cases hf
    | EOptionMatchSome _ _ _ _ hs2 _ =>
      obtain ⟨arr2, m, ha2, hm, hv2⟩ := Eval.arrayIndex_inv hs2
      obtain rfl := hentry (by simp [lgtm_env]) ha2
      obtain ⟨n1, n2, h1, h2, hm⟩ := Eval.plus_inv hm
      have h1 := Eval.varRef_inv h1
      simp [lgtm_env] at h1
      cases Eval.intLit_inv h2
      cases h1
      cases hm
      simp only [Value.arrayIndex?] at hv2
      split at hv2
      · cases hv2
      · have hsome := (Value.option.inj hv2).symm
        rw [show ((pre.length : Int) + 1).toNat = pre.length + 1 by omega] at hsome
        exact (Array.getElem?_eq_some_iff.mp hsome).1

end
