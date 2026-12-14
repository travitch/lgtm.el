module

public import Lgtm.Lang.Eval
public import Lgtm.Lang.Eval.Yields
public import Lgtm.Lang.Value
public import Lgtm.Model.Basic.WellFormed
public import Lgtm.Model.Files.Operations

/-! # Support lemmas for the file operations -/

@[expose] public section

/-- A `FileVersion` is one of its two constructors, both carrying nothing. -/
theorem FileVersion.eq_of_hasType {td : TypeDecls} {v : Value}
    (hd : td.is.lookup "FileVersion" = some FileVersion)
    (hv : v.HasType td (.ind "FileVersion")) :
    v = .ind "FileVersion" "Base" [] ∨ v = .ind "FileVersion" "Current" [] := by
  cases hv with
  | @ind _ d c ts vs hd' hc hlen _ =>
    obtain rfl : d = FileVersion := Option.some.inj (hd'.symm.trans hd)
    by_cases h1 : c = "Base"
    · subst h1
      obtain rfl : ts = [] := by simpa [FileVersion, List.lookup_cons] using hc.symm
      exact .inl (by simp [List.eq_nil_of_length_eq_zero hlen])
    · by_cases h2 : c = "Current"
      · subst h2
        obtain rfl : ts = [] := by simpa [FileVersion, List.lookup_cons] using hc.symm
        exact .inr (by simp [List.eq_nil_of_length_eq_zero hlen])
      · have e1 : (c == "Base") = false := by simpa using h1
        have e2 : (c == "Current") = false := by simpa using h2
        simp [FileVersion, List.lookup, e1, e2] at hc

/-- `ModifiedFileRef` values are comparable, as file manager map keys must be. -/
theorem Model.DeclaresTypes.comparableModifiedFileRef {td : TypeDecls}
    (hd : Model.DeclaresTypes td) : Value.Comparable td (.struct "ModifiedFileRef") := by
  have hgit : Value.Comparable td (.struct "GitRevision") :=
    Value.comparable_struct hd.gitRevision (by decide)
      (by simp [GitRevision, Value.comparable_string])
  have hgitOpt : Value.Comparable td (.option (.struct "GitRevision")) := by
    intro a b ha hb
    cases ha with
    | optionNone => cases hb <;> exact ⟨_, rfl⟩
    | optionSome ha' =>
      cases hb with
      | optionNone => exact ⟨_, rfl⟩
      | optionSome hb' => simpa [Value.beq?] using hgit _ _ ha' hb'
  have hrepo : Value.Comparable td (.struct "RepositoryRef") :=
    Value.comparable_struct hd.repositoryRef (by decide)
      (by simp [RepositoryRef, Value.comparable_string, hgit])
  have hmod : Value.Comparable td (.ind "ModificationType") :=
    Value.comparable_ind_nullary hd.modificationType fun c ts h => by
      simp only [ModificationType, List.lookup] at h
      repeat' split at h
      all_goals first | exact (Option.some.inj h).symm | simp at h
  exact Value.comparable_struct hd.modifiedFileRef (by decide)
    (by simp [ModifiedFileRef, Value.comparable_string, hgitOpt, hrepo, hmod])

/-- `threadsFor` answers with the thread pool of the version it is asked for. -/
theorem ModifiedFileState.threadsFor.apply_eval {td : TypeDecls} {gs : Globals} {fs v : Value}
    (hd : Model.DeclaresTypes td) (hfs : fs.HasType td (.struct "ModifiedFileState"))
    (hv : v.HasType td (.ind "FileVersion")) :
    ∃ t, ModifiedFileState.threadsFor.Apply td gs [fs, v] t ∧
      ((v = .ind "FileVersion" "Base" [] ∧ fs.field? "baseThreads" = some t) ∨
        (v = .ind "FileVersion" "Current" [] ∧ fs.field? "currentThreads" = some t)) := by
  have hargs : ArgsHaveType td ModifiedFileState.threadsFor.parameters [fs, v] :=
    .cons "modifiedFileState" hfs (.cons "v" hv .nil)
  rcases FileVersion.eq_of_hasType hd.fileVersion hv with rfl | rfl
  · obtain ⟨t, ht, -⟩ := Value.hasType_field hfs hd.modifiedFileState
      (f := "baseThreads") (t := .struct "CommentThreads") rfl
    exact ⟨t, .EApply _ hargs (Eval.Yields.indMatch (.varRef (by yields_lookup)) rfl
      (.structGet (.varRef (by yields_lookup)) ht)), .inl ⟨rfl, ht⟩⟩
  · obtain ⟨t, ht, -⟩ := Value.hasType_field hfs hd.modifiedFileState
      (f := "currentThreads") (t := .struct "CommentThreads") rfl
    exact ⟨t, .EApply _ hargs (Eval.Yields.indMatch (.varRef (by yields_lookup)) rfl
      (.structGet (.varRef (by yields_lookup)) ht)), .inr ⟨rfl, ht⟩⟩

/-- `commentCount` answers with an `int` on any `CommentThreads` value. -/
theorem CommentThreads.commentCount.apply_exists {td : TypeDecls} {gs : Globals} {threads : Value}
    (hd : Model.DeclaresTypes td) (ht : threads.HasType td (.struct "CommentThreads")) :
    ∃ n, CommentThreads.commentCount.Apply td gs [threads] (.int n) := by
  obtain ⟨w, hw, hwt⟩ := Value.hasType_field ht hd.commentThreads (f := "commentTreeNodes")
    (t := .hashmap (.struct "CommentRef") (.struct "CommentThread")) rfl
  obtain ⟨kvs, rfl⟩ := Value.eq_hashmap_of_hasType hwt
  exact ⟨_, .EApply _ (.cons "threads" ht .nil)
    (Eval.Yields.listLength (.hashmapToList (.structGet (.varRef (by yields_lookup)) hw)))⟩
