module

public import LgtmDeepLean.Lang.Eval
public import LgtmDeepLean.Lang.Eval.Yields
public import LgtmDeepLean.Lang.Progress
public import LgtmDeepLean.Lang.TypeCheck
public import LgtmDeepLean.Lang.Value
public import LgtmDeepLean.Model.CommentThreads.Properties
public import LgtmDeepLean.Model.Interface.Operations
public import LgtmDeepLean.Model.Program
public import LgtmDeepLean.Model.WellTyped

/-! # Progress and typing for `cancelCommentCreation`

The body is a struct update of its argument followed by an `ok`: nothing it evaluates can fail on a
`State`, so progress needs only that the argument is one. -/

@[expose] public section

/-- A call to `cancelCommentCreation` on a struct value answers `ok` of that struct with
`commentBeingEdited` cleared. -/
theorem cancelCommentCreation.apply_eval {td : TypeDecls} {gs : Globals} {state : Value}
    (hstate : state.HasType td (.struct "State")) :
    ∃ fvs, state = .struct "State" fvs ∧
      cancelCommentCreation.Apply td gs [state]
        (.except (.ok (.struct "State"
          (FieldValues.update fvs [("commentBeingEdited", .option none)])))) := by
  obtain ⟨fvs, rfl⟩ := Value.eq_struct_of_hasType hstate
  refine ⟨fvs, rfl, .EApply _ (.cons "state0" hstate .nil) ?_⟩
  exact .ELet _ _ _
    (.EStructUpdate (name := "State") (fvs := fvs) (us := [("commentBeingEdited", .option none)])
      _ _ (.EVarRef _ (by simp [lgtm_env, cancelCommentCreation])) rfl
      (by simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton]
          rintro _ rfl; exact .ENone _))
    (.EOk _ _ (.EVarRef _ (by simp [lgtm_env])))

/-- `cancelCommentCreation` never goes wrong and always answers, given a `State`. -/
theorem cancelCommentCreation.progress {td : TypeDecls} {gs : Globals} {state : Value}
    (hstate : state.HasType td (.struct "State")) :
    ¬Stuck td (cancelCommentCreation.callEnv gs [state]) cancelCommentCreation.body ∧
      ∃ v, cancelCommentCreation.Apply td gs [state] v := by
  obtain ⟨_, -, happly⟩ := cancelCommentCreation.apply_eval (gs := gs) hstate
  refine ⟨?_, _, happly⟩
  cases happly with
  | EApply _ _ hbody => exact Eval.not_stuck hbody

/-- `cancelCommentCreation` checks against any table declaring `State` as the model does. -/
theorem cancelCommentCreation.wellTyped {td : TypeDecls} {gs : Globals}
    (hState : td.ss.lookup "State" = some State) : cancelCommentCreation.WellTyped td gs := by
  rw [FuncDecl.wellTyped_iff_infer_eq_some]
  simp [cancelCommentCreation, Expression.infer, Expression.inferE, Except.ofOption, hState,
    Expression.inferFieldsE, State, List.lookup]

/-- Whatever `cancelCommentCreation` returns is an `except string (struct State)`. -/
theorem cancelCommentCreation.apply_hasType {td : TypeDecls} {gs : Globals} {args : List Value}
    {v : Value} (hWellTyped : Globals.WellTyped td gs)
    (hState : td.ss.lookup "State" = some State)
    (h : cancelCommentCreation.Apply td gs args v) :
    v.HasType td (.except .string (.struct "State")) :=
  h.hasType hWellTyped (cancelCommentCreation.wellTyped hState)

/-- Every call to `cancelCommentCreation` is the one `apply_eval` builds: its argument is a `State`
struct, and the answer is `ok` of that struct with `commentBeingEdited` cleared. -/
theorem cancelCommentCreation.apply_inv {td : TypeDecls} {gs : Globals} {state v : Value}
    (h : cancelCommentCreation.Apply td gs [state] v) :
    state.HasType td (.struct "State") ∧ ∃ fvs, state = .struct "State" fvs ∧
      v = .except (.ok (.struct "State"
        (FieldValues.update fvs [("commentBeingEdited", .option none)]))) := by
  cases h with
  | EApply _ hargs hbody =>
    cases hargs with
    | cons _ hstate _ =>
      obtain ⟨fvs, rfl, happly⟩ := cancelCommentCreation.apply_eval (gs := gs) hstate
      cases happly with
      | EApply _ _ hbody' => exact ⟨hstate, fvs, rfl, Eval.unique hbody hbody'⟩

/-- cancelCommentCreation always ensures that no comment is being edited in the resulting state. -/
theorem cancelCommentCreation.clears_commentBeingEdited {td : TypeDecls} {gs : Globals}
    {state v : Value} (hState : td.ss.lookup "State" = some State)
    (h : cancelCommentCreation.Apply td gs [state] v) :
    ∃ s, v = .except (.ok s) ∧ s.field? "commentBeingEdited" = some (.option none) := by
  obtain ⟨hstate, fvs, rfl, rfl⟩ := cancelCommentCreation.apply_inv h
  -- `State` declares the field, so the value carries it and the update rebinds it.
  obtain ⟨w, hw, -⟩ := Value.hasType_field hstate hState
    (f := "commentBeingEdited") (t := .option (.struct "Comment")) (by simp [State, List.lookup])
  refine ⟨_, rfl, ?_⟩
  simp only [Value.field?] at hw
  simp [Value.field?, hw]

/-- cancelCommentCreation leaves every field other than `commentBeingEdited` unchanged. -/
theorem cancelCommentCreation.preserves_other_fields {td : TypeDecls} {gs : Globals}
    {state s : Value} (h : cancelCommentCreation.Apply td gs [state] (.except (.ok s)))
    {f : FieldName} (hf : f ≠ "commentBeingEdited") :
    s.field? f = state.field? f := by
  obtain ⟨-, fvs, rfl, hv⟩ := cancelCommentCreation.apply_inv h
  cases hv
  have hne : (f == "commentBeingEdited") = false := by simpa using hf
  cases hl : fvs.lookup f <;> simp [Value.field?, hl, List.lookup, hne]

/-! # Progress and typing for `completeCommentWithContent`

The body calls the server through a closure the configuration carries, so progress is relative to
that closure not going wrong (`Value.CallNotStuck`).  Otherwise it needs the thread pools a comment
can be added to to be well formed: `CommentThreads.addComment` is what reads them. -/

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

/-- `ModifiedFileRef` values always compare, which is what reading and writing the file manager's
map at one needs. -/
theorem Model.DeclaresTypes.comparableModifiedFileRef {td : TypeDecls}
    (hd : Model.DeclaresTypes td) : Value.Comparable td (.struct "ModifiedFileRef") := by
  have hgit : Value.Comparable td (.struct "GitRevision") :=
    Value.comparable_struct hd.gitRevision (by decide)
      (by simp [GitRevision, Value.comparable_string])
  have hrepo : Value.Comparable td (.struct "RepositoryRef") :=
    Value.comparable_struct hd.repositoryRef (by decide)
      (by simp [RepositoryRef, Value.comparable_string, hgit])
  have hmod : Value.Comparable td (.ind "ModificationType") :=
    Value.comparable_ind_nullary hd.modificationType fun c ts h => by
      simp only [ModificationType, List.lookup] at h
      repeat' split at h
      all_goals first | exact (Option.some.inj h).symm | simp at h
  exact Value.comparable_struct hd.modifiedFileRef (by decide)
    (by simp [ModifiedFileRef, Value.comparable_string, hgit, hrepo, hmod])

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

/-- The comment manager of a well-typed `State`, with its `comments` map. -/
theorem State.commentManagerFields {td : TypeDecls} {state : Value}
    (hd : Model.DeclaresTypes td) (hstate : state.HasType td (.struct "State")) :
    ∃ sfvs cfvs kvs, state = .struct "State" sfvs ∧
      state.field? "commentManager" = some (.struct "CommentManager" cfvs) ∧
      (Value.struct "CommentManager" cfvs).HasType td (.struct "CommentManager") ∧
      cfvs.lookup "comments" = some (.hashmap kvs) ∧
      ∀ p ∈ kvs, p.1.HasType td (.struct "CommentRef") := by
  obtain ⟨sfvs, rfl⟩ := Value.eq_struct_of_hasType hstate
  obtain ⟨cm, hcmF, hcmTy⟩ := Value.hasType_field hstate hd.state
    (f := "commentManager") (t := .struct "CommentManager") rfl
  obtain ⟨cfvs, rfl⟩ := Value.eq_struct_of_hasType hcmTy
  obtain ⟨m, hmF, hmTy⟩ := Value.hasType_field hcmTy hd.commentManager
    (f := "comments") (t := .hashmap (.struct "CommentRef") (.struct "Comment")) rfl
  obtain ⟨kvs, rfl⟩ := Value.eq_hashmap_of_hasType hmTy
  cases hmTy with
  | hashmap hkeys _ => exact ⟨sfvs, cfvs, kvs, rfl, hcmF, hcmTy, hmF, hkeys⟩

/-- `finalizeTopLevel` never goes wrong, given a `State` whose top-level threads are well formed and
a comment with a server id. -/
theorem completeCommentWithContent.finalizeTopLevel.not_stuck {td : TypeDecls} {gs : Globals}
    {state comment sid : Value}
    (hDeclares : Model.Declares td gs)
    (hstate : state.HasType td (.struct "State"))
    (hThreadsWF : ∀ cm t, state.field? "commentManager" = some cm →
      cm.field? "topLevelThreads" = some t → CommentThreads.WellFormed td t)
    (hComment : comment.HasType td (.struct "Comment"))
    (hBackendId : comment.field? "backendId" = some (.option (some sid))) :
    ¬Stuck td (completeCommentWithContent.finalizeTopLevel.callEnv gs [state, comment])
      completeCommentWithContent.finalizeTopLevel.body := by
  have hd := hDeclares.toDeclaresTypes
  obtain ⟨sfvs, cfvs, kvs, rfl, hcmF, hcmTy, hcF, hkeys⟩ := State.commentManagerFields hd hstate
  obtain ⟨tl, htlF, -⟩ := Value.hasType_field hcmTy hd.commentManager
    (f := "topLevelThreads") (t := .struct "CommentThreads") rfl
  have htlWF := hThreadsWF _ tl hcmF htlF
  obtain ⟨ref, hrefF, hrefTy⟩ := Comment.hasType_ref hd hComment
  obtain ⟨kvs', herase, -⟩ := KeyValues.erase?_of_keyTy hd.keyTyCommentRef hkeys hrefTy
  show ¬Stuck td _ (.let_ _ _ _)
  refine Stuck.not_let_of_yields
    (.hashmapPut (.structGet (.structGet (.varRef (by yields_lookup)) hcmF) (by exact hcF))
      (.structGet (.varRef (by yields_lookup)) hrefF) (.varRef (by yields_lookup)) herase) ?_
  refine Stuck.not_let (Stuck.not_app_global (by yields_lookup using hDeclares.addComment)
    (by yields_lookup) ?_ ?_ ?_) fun v _ => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl | rfl)
    · exact Eval.not_stuck (Eval.Yields.structGet
        (.structGet (.varRef (by yields_lookup)) hcmF) htlF)
    · exact Stuck.not_varRef (by yields_lookup)
  · intro vs hlen hvs
    obtain rfl := Eval.Yields.eq_of_args hvs hlen
      (.cons (.structGet (.structGet (.varRef (by yields_lookup)) hcmF) htlF)
        (.cons (.varRef (by yields_lookup)) .nil))
    exact .cons "commentThreads" htlWF.hasType (.cons "comment" hComment .nil)
  · intro vs hlen hvs
    obtain rfl := Eval.Yields.eq_of_args hvs hlen
      (.cons (.structGet (.structGet (.varRef (by yields_lookup)) hcmF) htlF)
        (.cons (.varRef (by yields_lookup)) .nil))
    exact CommentThreads.addComment.not_stuck hDeclares htlWF hComment hBackendId
  · exact Eval.not_stuck (Eval.Yields.let_
      (.structUpdate (.structGet (.varRef (by yields_lookup)) hcmF)
        (.cons "comments" (.varRef (by yields_lookup))
          (.cons "topLevelThreads" (.varRef (by yields_lookup))
            (.cons "selectedComment" (Eval.ENone _) .nil))))
      (.structUpdate (.varRef (by yields_lookup))
        (.cons "commentBeingEdited" (Eval.ENone _)
          (.cons "commentManager" (.varRef (by yields_lookup)) .nil))))

/-- The file manager of a well-typed `State`, with its map from files to their state. -/
theorem State.fileManagerFields {td : TypeDecls} {state : Value}
    (hd : Model.DeclaresTypes td) (hstate : state.HasType td (.struct "State")) :
    ∃ ffvs kvs, state.field? "fileManager" = some (.struct "ModifiedFileManager" ffvs) ∧
      ffvs.lookup "state" = some (.hashmap kvs) ∧
      (∀ p ∈ kvs, p.1.HasType td (.struct "ModifiedFileRef")) ∧
      (∀ p ∈ kvs, p.2.HasType td (.struct "ModifiedFileState")) := by
  obtain ⟨fm, hfmF, hfmTy⟩ := Value.hasType_field hstate hd.state
    (f := "fileManager") (t := .struct "ModifiedFileManager") rfl
  obtain ⟨ffvs, rfl⟩ := Value.eq_struct_of_hasType hfmTy
  obtain ⟨m, hmF, hmTy⟩ := Value.hasType_field hfmTy hd.modifiedFileManager
    (f := "state") (t := .hashmap (.struct "ModifiedFileRef") (.struct "ModifiedFileState")) rfl
  obtain ⟨kvs, rfl⟩ := Value.eq_hashmap_of_hasType hmTy
  cases hmTy with
  | hashmap hkeys hvals => exact ⟨ffvs, kvs, hfmF, hmF, hkeys, hvals⟩

/-- `finalizeFileScoped` never goes wrong, given a `State`, a comment with a server id, and a file
state whose two thread pools are well formed. -/
theorem completeCommentWithContent.finalizeFileScoped.not_stuck {td : TypeDecls} {gs : Globals}
    {state comment sid loc fileRef fs : Value}
    (hDeclares : Model.Declares td gs)
    (hstate : state.HasType td (.struct "State"))
    (hComment : comment.HasType td (.struct "Comment"))
    (hBackendId : comment.field? "backendId" = some (.option (some sid)))
    (hloc : loc.HasType td (.struct "CommentFileLocation"))
    (hfileRef : fileRef.HasType td (.struct "ModifiedFileRef"))
    (hfs : fs.HasType td (.struct "ModifiedFileState"))
    (hfsWF : ∀ t, fs.field? "baseThreads" = some t ∨ fs.field? "currentThreads" = some t →
      CommentThreads.WellFormed td t) :
    ¬Stuck td (completeCommentWithContent.finalizeFileScoped.callEnv gs
        [state, comment, loc, fileRef, fs])
      completeCommentWithContent.finalizeFileScoped.body := by
  have hd := hDeclares.toDeclaresTypes
  obtain ⟨sfvs, cfvs, kvs, rfl, hcmF, -, hcF, hkeys⟩ := State.commentManagerFields hd hstate
  obtain ⟨ffvs, fkvs, hfmF, hfsF, hfkeys, -⟩ := State.fileManagerFields hd hstate
  obtain ⟨ref, hrefF, hrefTy⟩ := Comment.hasType_ref hd hComment
  obtain ⟨kvs', herase, -⟩ := KeyValues.erase?_of_keyTy hd.keyTyCommentRef hkeys hrefTy
  obtain ⟨fkvs', hferase⟩ :=
    KeyValues.erase?_of_comparable hd.comparableModifiedFileRef hfkeys hfileRef
  obtain ⟨ver, hverF, hverTy⟩ := Value.hasType_field hloc hd.commentFileLocation
    (f := "version") (t := .ind "FileVersion") rfl
  obtain ⟨t0, happly, ht0⟩ :=
    ModifiedFileState.threadsFor.apply_eval (gs := gs) hd hfs hverTy
  have ht0WF := hfsWF t0 (ht0.imp (·.2) (·.2))
  obtain ⟨mfvs, rfl⟩ := Value.eq_struct_of_hasType hfs
  show ¬Stuck td _ (.let_ _ _ _)
  refine Stuck.not_let_of_yields
    (.hashmapPut (.structGet (.structGet (.varRef (by yields_lookup)) hcmF) (by exact hcF))
      (.structGet (.varRef (by yields_lookup)) hrefF) (.varRef (by yields_lookup)) herase) ?_
  refine Stuck.not_let_of_yields
    (.app_global (by yields_lookup using hDeclares.threadsFor) (by yields_lookup)
      (.cons (.varRef (by yields_lookup)) (.cons (.structGet (.varRef (by yields_lookup)) hverF) .nil))
      (by exact happly)) ?_
  refine Stuck.not_let (Stuck.not_app_global (by yields_lookup using hDeclares.addComment)
    (by yields_lookup) ?_ ?_ ?_) fun v _ => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a (rfl | rfl) <;> exact Stuck.not_varRef (by yields_lookup)
  · intro vs hlen hvs
    obtain rfl := Eval.Yields.eq_of_args hvs hlen
      (.cons (.varRef (by yields_lookup)) (.cons (.varRef (by yields_lookup)) .nil))
    exact .cons "commentThreads" ht0WF.hasType (.cons "comment" hComment .nil)
  · intro vs hlen hvs
    obtain rfl := Eval.Yields.eq_of_args hvs hlen
      (.cons (.varRef (by yields_lookup)) (.cons (.varRef (by yields_lookup)) .nil))
    exact CommentThreads.addComment.not_stuck hDeclares ht0WF hComment hBackendId
  · rcases FileVersion.eq_of_hasType hd.fileVersion hverTy with rfl | rfl
    all_goals exact Eval.not_stuck (Eval.Yields.let_
      (.structUpdate (.structGet (.varRef (by yields_lookup)) hcmF)
        (.cons "comments" (.varRef (by yields_lookup)) .nil))
      (.indMatch (.structGet (.varRef (by yields_lookup)) hverF) rfl
        (.let_ (.structUpdate (.varRef (by yields_lookup))
            (.cons _ (.varRef (by yields_lookup)) .nil))
          (.let_ (.hashmapPut (.structGet (.structGet (.varRef (by yields_lookup)) hfmF)
              (by exact hfsF)) (.varRef (by yields_lookup)) (.varRef (by yields_lookup)) hferase)
            (.let_ (.structUpdate (.structGet (.varRef (by yields_lookup)) hfmF)
                (.cons "state" (.varRef (by yields_lookup)) .nil))
              (.structUpdate (.varRef (by yields_lookup))
                (.cons "commentBeingEdited" (Eval.ENone _)
                  (.cons "commentManager" (.varRef (by yields_lookup))
                    (.cons "fileManager" (.varRef (by yields_lookup)) .nil)))))))))

/-- The configuration's `createComment` never goes wrong on a `Comment`. -/
def State.CreateCommentNotStuck (td : TypeDecls) (state : Value) : Prop :=
  ∀ cfg f, state.field? "configuration" = some cfg → cfg.field? "createComment" = some f →
    ∀ c, c.HasType td (.struct "Comment") → Value.CallNotStuck td f [c]

/-- `completeCommentWithContent` never goes wrong on a `State` and a `string`, given that its thread
pools are well formed and the server call does not go wrong.  It may still have no value, since
`createComment` may diverge; `apply_exists` is where it is assumed not to. -/
theorem completeCommentWithContent.not_stuck {td : TypeDecls} {gs : Globals}
    {state content : Value}
    (hDeclares : Model.Declares td gs)
    (hWF : State.WellFormed td state)
    (hcontent : content.HasType td .string)
    (hCreate : State.CreateCommentNotStuck td state) :
    ¬Stuck td (completeCommentWithContent.callEnv gs [state, content])
      completeCommentWithContent.body := by
  have hd := hDeclares.toDeclaresTypes
  have hstate := hWF.hasType
  obtain ⟨s, rfl⟩ := Value.hasType_string_iff.mp hcontent
  obtain ⟨cbe, hcbeF, hcbeTy⟩ := Value.hasType_field hstate hd.state
    (f := "commentBeingEdited") (t := .option (.struct "Comment")) rfl
  show ¬Stuck td _ (.optionMatch _ _ _ _)
  cases hcbeTy with
  | optionNone =>
    exact Eval.not_stuck (Eval.Yields.optionMatch_none (.structGet (.varRef (by yields_lookup)) hcbeF)
      (.exceptError .stringLit))
  | @optionSome c0 _ hc0 =>
  refine Stuck.not_optionMatch_of_yields_some (.structGet (.varRef (by yields_lookup)) hcbeF) ?_
  have hlenY := Eval.Yields.equals (td := td)
    (env := ⟨("comment0", c0) :: (completeCommentWithContent.callEnv gs [state, .string s]).bindings,
      (completeCommentWithContent.callEnv gs [state, .string s]).globals⟩)
    (.stringLength (.varRef (x := "newContent") (v := .string s) (by yields_lookup))) (.intLit (i := 0)) rfl
  cases hb : ((s.length : Int) == 0) with
  | true =>
    rw [hb] at hlenY
    exact Eval.not_stuck (Eval.EIteTrue _ _ _ hlenY (Eval.Yields.exceptError .stringLit))
  | false =>
  rw [hb] at hlenY
  refine Stuck.not_ite_false hlenY ?_
  obtain ⟨cfvs0, rfl⟩ := Value.eq_struct_of_hasType hc0
  have hc1 : (Value.struct "Comment" (FieldValues.update cfvs0 [("content", .string s)])).HasType
      td (.struct "Comment") :=
    Value.hasType_struct_update hd.comment hc0 fun f t w hft hw => by
      by_cases hf : f = "content"
      · subst hf
        obtain rfl : t = .string := by simpa [Comment, List.lookup] using hft.symm
        obtain rfl : w = .string s := by simpa [List.lookup] using hw.symm
        exact .string s
      · have hf' : (f == "content") = false := by simpa using hf
        simp [List.lookup, hf'] at hw
  refine Stuck.not_let_of_yields
    (.structUpdate (.varRef (by yields_lookup)) (.cons "content" (.varRef (by yields_lookup)) .nil)) ?_
  obtain ⟨cfg, hcfgF, hcfgTy⟩ := Value.hasType_field hstate hd.state
    (f := "configuration") (t := .struct "Configuration") rfl
  obtain ⟨fv, hfF, hfTy⟩ := Value.hasType_field hcfgTy hd.configuration
    (f := "createComment") (t := .fn [.struct "Comment"] (.option (.struct "ServerId"))) rfl
  obtain ⟨cb, cg, ps, fbody, rfl⟩ : fv.IsClosure := by
    cases fv with
    | closure => exact ⟨_, _, _, _, rfl⟩
    | _ => cases hfTy
  obtain ⟨cctx, r, henv, hinfer, hty⟩ := Value.hasType_closure_iff.mp hfTy
  obtain ⟨hps, rfl⟩ := Ty.fn.inj hty
  obtain ⟨⟨x, tx⟩, rfl⟩ := List.length_eq_one_iff.mp (by simpa using congrArg List.length hps.symm)
  obtain rfl : tx = .struct "Comment" := by simpa using hps.symm
  -- the server call answers with an optional `ServerId`, whenever it answers
  have hres : ∀ env v, Eval td env (Expression.varRef "comment1")
        (.struct "Comment" (FieldValues.update cfvs0 [("content", .string s)])) →
      Eval td env ((((Expression.varRef "state0").structGet "configuration").structGet
        "createComment").app [Expression.varRef "comment1"]) v →
      Eval td env (((Expression.varRef "state0").structGet "configuration").structGet
        "createComment") (.closure cb cg [(x, .struct "Comment")] fbody) →
      v.HasType td (.option (.struct "ServerId")) := by
    intro env v hc1E hv hfE
    cases hv with
    | EApp _ _ hf' hlen hargs hat hbody =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := Value.closure.inj (Eval.unique hf' hfE)
      exact Eval.hasType hbody (Env.hasType_extend hat henv) (by simpa using hinfer)
  refine Stuck.not_optionMatch
    (Stuck.not_app_of_eval (Eval.Yields.structGet (.structGet (.varRef (by yields_lookup)) hcfgF) hfF)
      ?_ ?_ ?_)
    (fun v hv => Value.isOption_of_hasType (hres _ v (Eval.Yields.varRef (by yields_lookup)) hv
      (Eval.Yields.structGet (.structGet (.varRef (by yields_lookup)) hcfgF) hfF)))
    (fun _ => Eval.not_stuck (Eval.Yields.exceptError .stringLit)) fun w hw => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro a rfl
    exact Stuck.not_varRef (by yields_lookup)
  · intro vs hlen hvs
    obtain rfl := Eval.Yields.eq_of_args hvs hlen (.cons (.varRef (by yields_lookup)) .nil)
    exact .cons x hc1 .nil
  · intro vs hlen hvs
    obtain rfl := Eval.Yields.eq_of_args hvs hlen (.cons (.varRef (by yields_lookup)) .nil)
    exact hCreate _ _ hcfgF hfF _ hc1 _ _ _ _ rfl
  have hwTy : w.HasType td (.struct "ServerId") := by
    have := hres _ _ (Eval.Yields.varRef (by yields_lookup)) hw
      (Eval.Yields.structGet (.structGet (.varRef (by yields_lookup)) hcfgF) hfF)
    cases this with
    | optionSome h => exact h
  have hc2 : (Value.struct "Comment" (FieldValues.update
      (FieldValues.update cfvs0 [("content", .string s)])
      [("backendId", .option (some w))])).HasType td (.struct "Comment") :=
    Value.hasType_struct_update hd.comment hc1 fun f t v hft hv => by
      by_cases hf : f = "backendId"
      · subst hf
        obtain rfl : t = .option (.struct "ServerId") := by
          simpa [Comment, List.lookup] using hft.symm
        obtain rfl : v = .option (some w) := by simpa [List.lookup] using hv.symm
        exact .optionSome hwTy
      · have hf' : (f == "backendId") = false := by simpa using hf
        simp [List.lookup, hf'] at hv
  have hb2 : (Value.struct "Comment" (FieldValues.update
      (FieldValues.update cfvs0 [("content", .string s)])
      [("backendId", .option (some w))])).field? "backendId" = some (.option (some w)) := by
    obtain ⟨b0, hb0, -⟩ := Value.hasType_field hc0 hd.comment
      (f := "backendId") (t := .option (.struct "ServerId")) rfl
    simp only [Value.field?] at hb0
    simp [Value.field?, hb0, List.lookup]
  refine Stuck.not_let_of_yields
    (.structUpdate (.varRef (by yields_lookup))
      (.cons "backendId" (Eval.ESome _ (Eval.Yields.varRef (by yields_lookup))) .nil)) ?_
  obtain ⟨locv, hlocF, hlocTy⟩ := Comment.hasType_location hd hc2
  rcases CommentLocation.eq_of_hasType hd.commentLocation hlocTy with rfl | ⟨l, rfl, hl⟩
  · refine Stuck.not_indMatch_of_eval (Eval.Yields.structGet (.varRef (by yields_lookup)) hlocF)
      rfl ?_
    refine Stuck.not_let
      (Stuck.not_app_global (by yields_lookup using hDeclares.finalizeTopLevel) (by yields_lookup)
        ?_ ?_ ?_) fun v _ => ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro a (rfl | rfl) <;> exact Stuck.not_varRef (by yields_lookup)
    · intro vs hlen hvs
      obtain rfl := Eval.Yields.eq_of_args hvs hlen
        (.cons (.varRef (by yields_lookup)) (.cons (.varRef (by yields_lookup)) .nil))
      exact .cons "state0" hstate (.cons "comment0" hc2 .nil)
    · intro vs hlen hvs
      obtain rfl := Eval.Yields.eq_of_args hvs hlen
        (.cons (.varRef (by yields_lookup)) (.cons (.varRef (by yields_lookup)) .nil))
      exact completeCommentWithContent.finalizeTopLevel.not_stuck hDeclares hstate
        hWF.topLevel hc2 hb2
    · refine Eval.not_stuck (Eval.Yields.exceptOk (Eval.ETupleNew (vs := [v, .struct "Comment"
        (FieldValues.update (FieldValues.update cfvs0 [("content", .string s)])
          [("backendId", .option (some w))])]) _ rfl ?_))
      simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil,
        or_false]
      rintro p (rfl | rfl) <;> exact Eval.EVarRef _ (by yields_lookup)
  · refine Stuck.not_indMatch_of_eval (Eval.Yields.structGet (.varRef (by yields_lookup)) hlocF)
      rfl ?_
    obtain ⟨fr, hfrF, hfrTy⟩ := Value.hasType_field hl hd.commentFileLocation
      (f := "fileRef") (t := .struct "ModifiedFileRef") rfl
    refine Stuck.not_let_of_yields (.structGet (.varRef (by yields_lookup)) hfrF) ?_
    obtain ⟨ffvs, fkvs, hfmF, hfsF, hfkeys, hfvals⟩ := State.fileManagerFields hd hstate
    obtain ⟨o, ho⟩ :=
      KeyValues.lookup?_of_comparable hd.comparableModifiedFileRef hfkeys hfrTy
    cases o with
    | none =>
      exact Eval.not_stuck (Eval.Yields.optionMatch_none
        (.hashmapGet (.structGet (.structGet (.varRef (by yields_lookup)) hfmF) (by exact hfsF))
          (.varRef (by yields_lookup)) ho) (.exceptError .stringLit))
    | some fs =>
    obtain ⟨k', hmem⟩ := KeyValues.mem_of_lookup? ho
    have hfsTy := hfvals _ hmem
    refine Stuck.not_optionMatch_of_yields_some
      (.hashmapGet (.structGet (.structGet (.varRef (by yields_lookup)) hfmF) (by exact hfsF))
        (.varRef (by yields_lookup)) ho) ?_
    refine Stuck.not_let
      (Stuck.not_app_global (by yields_lookup using hDeclares.finalizeFileScoped)
        (by yields_lookup) ?_ ?_ ?_) fun v _ => ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro a (rfl | rfl | rfl | rfl | rfl) <;> exact Stuck.not_varRef (by yields_lookup)
    · intro vs hlen hvs
      obtain rfl := Eval.Yields.eq_of_args hvs hlen
        (.cons (.varRef (by yields_lookup)) (.cons (.varRef (by yields_lookup))
          (.cons (.varRef (by yields_lookup)) (.cons (.varRef (by yields_lookup))
            (.cons (.varRef (by yields_lookup)) .nil)))))
      exact .cons "state0" hstate (.cons "comment0" hc2 (.cons "loc" hl
        (.cons "fileRef" hfrTy (.cons "modifiedFileState" hfsTy .nil))))
    · intro vs hlen hvs
      obtain rfl := Eval.Yields.eq_of_args hvs hlen
        (.cons (.varRef (by yields_lookup)) (.cons (.varRef (by yields_lookup))
          (.cons (.varRef (by yields_lookup)) (.cons (.varRef (by yields_lookup))
            (.cons (.varRef (by yields_lookup)) .nil)))))
      exact completeCommentWithContent.finalizeFileScoped.not_stuck hDeclares hstate hc2 hb2 hl
        hfrTy hfsTy (hWF.files _ _ hfmF hfsF _ hmem)
    · refine Eval.not_stuck (Eval.Yields.exceptOk (Eval.ETupleNew (vs := [v, .struct "Comment"
        (FieldValues.update (FieldValues.update cfvs0 [("content", .string s)])
          [("backendId", .option (some w))])]) _ rfl ?_))
      simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil,
        or_false]
      rintro p (rfl | rfl) <;> exact Eval.EVarRef _ (by yields_lookup)

/-- `finalizeTopLevel` answers, under `not_stuck`'s hypotheses and a reply's parent being registered
in the top-level pool. -/
theorem completeCommentWithContent.finalizeTopLevel.apply_exists {td : TypeDecls} {gs : Globals}
    {state comment sid : Value}
    (hDeclares : Model.Declares td gs)
    (hstate : state.HasType td (.struct "State"))
    (hThreadsWF : ∀ cm t, state.field? "commentManager" = some cm →
      cm.field? "topLevelThreads" = some t → CommentThreads.WellFormed td t)
    (hComment : comment.HasType td (.struct "Comment"))
    (hBackendId : comment.field? "backendId" = some (.option (some sid)))
    (hParent : ∀ cm t pid, state.field? "commentManager" = some cm →
      cm.field? "topLevelThreads" = some t → comment.field? "parent" = some (.option (some pid)) →
      ∃ ref, CommentThreads.serverRef? t pid = some ref) :
    ∃ v, completeCommentWithContent.finalizeTopLevel.Apply td gs [state, comment] v := by
  have hd := hDeclares.toDeclaresTypes
  obtain ⟨sfvs, cfvs, kvs, rfl, hcmF, hcmTy, hcF, hkeys⟩ := State.commentManagerFields hd hstate
  obtain ⟨tl, htlF, -⟩ := Value.hasType_field hcmTy hd.commentManager
    (f := "topLevelThreads") (t := .struct "CommentThreads") rfl
  have htlWF := hThreadsWF _ tl hcmF htlF
  obtain ⟨ref, hrefF, hrefTy⟩ := Comment.hasType_ref hd hComment
  obtain ⟨kvs', herase, -⟩ := KeyValues.erase?_of_keyTy hd.keyTyCommentRef hkeys hrefTy
  obtain ⟨tl1, happ⟩ := CommentThreads.addComment.apply_exists (gs := gs) hDeclares htlWF hComment
    hBackendId fun pid hp => hParent _ _ pid hcmF htlF hp
  exact ⟨_, .EApply _ (.cons "state0" hstate (.cons "comment0" hComment .nil))
    (Eval.Yields.let_
      (.hashmapPut (.structGet (.structGet (.varRef (by yields_lookup)) hcmF) (by exact hcF))
        (.structGet (.varRef (by yields_lookup)) hrefF) (.varRef (by yields_lookup)) herase)
      (.let_ (.app_global (by yields_lookup using hDeclares.addComment) (by yields_lookup)
          (.cons (.structGet (.structGet (.varRef (by yields_lookup)) hcmF) htlF)
            (.cons (.varRef (by yields_lookup)) .nil)) (by exact happ))
        (.let_
          (.structUpdate (.structGet (.varRef (by yields_lookup)) hcmF)
            (.cons "comments" (.varRef (by yields_lookup))
              (.cons "topLevelThreads" (.varRef (by yields_lookup))
                (.cons "selectedComment" (Eval.ENone _) .nil))))
          (.structUpdate (.varRef (by yields_lookup))
            (.cons "commentBeingEdited" (Eval.ENone _)
              (.cons "commentManager" (.varRef (by yields_lookup)) .nil))))))⟩

/-- `finalizeFileScoped` answers, under `not_stuck`'s hypotheses and a reply's parent being
registered in the pool for the location's version. -/
theorem completeCommentWithContent.finalizeFileScoped.apply_exists {td : TypeDecls} {gs : Globals}
    {state comment sid loc fileRef fs : Value}
    (hDeclares : Model.Declares td gs)
    (hstate : state.HasType td (.struct "State"))
    (hComment : comment.HasType td (.struct "Comment"))
    (hBackendId : comment.field? "backendId" = some (.option (some sid)))
    (hloc : loc.HasType td (.struct "CommentFileLocation"))
    (hfileRef : fileRef.HasType td (.struct "ModifiedFileRef"))
    (hfs : fs.HasType td (.struct "ModifiedFileState"))
    (hfsWF : ∀ t, fs.field? "baseThreads" = some t ∨ fs.field? "currentThreads" = some t →
      CommentThreads.WellFormed td t)
    (hParent : ∀ ver t pid, loc.field? "version" = some ver →
      ((ver = .ind "FileVersion" "Base" [] ∧ fs.field? "baseThreads" = some t) ∨
        (ver = .ind "FileVersion" "Current" [] ∧ fs.field? "currentThreads" = some t)) →
      comment.field? "parent" = some (.option (some pid)) →
      ∃ ref, CommentThreads.serverRef? t pid = some ref) :
    ∃ v, completeCommentWithContent.finalizeFileScoped.Apply td gs
      [state, comment, loc, fileRef, fs] v := by
  have hd := hDeclares.toDeclaresTypes
  have hargs : ArgsHaveType td completeCommentWithContent.finalizeFileScoped.parameters
      [state, comment, loc, fileRef, fs] :=
    .cons "state0" hstate (.cons "comment0" hComment (.cons "loc" hloc
      (.cons "fileRef" hfileRef (.cons "modifiedFileState" hfs .nil))))
  obtain ⟨sfvs, cfvs, kvs, rfl, hcmF, -, hcF, hkeys⟩ := State.commentManagerFields hd hstate
  obtain ⟨ffvs, fkvs, hfmF, hfsF, hfkeys, -⟩ := State.fileManagerFields hd hstate
  obtain ⟨ref, hrefF, hrefTy⟩ := Comment.hasType_ref hd hComment
  obtain ⟨kvs', herase, -⟩ := KeyValues.erase?_of_keyTy hd.keyTyCommentRef hkeys hrefTy
  obtain ⟨fkvs', hferase⟩ :=
    KeyValues.erase?_of_comparable hd.comparableModifiedFileRef hfkeys hfileRef
  obtain ⟨ver, hverF, hverTy⟩ := Value.hasType_field hloc hd.commentFileLocation
    (f := "version") (t := .ind "FileVersion") rfl
  obtain ⟨t0, happly, ht0⟩ :=
    ModifiedFileState.threadsFor.apply_eval (gs := gs) hd hfs hverTy
  have ht0WF := hfsWF t0 (ht0.imp (·.2) (·.2))
  obtain ⟨t1, happ⟩ := CommentThreads.addComment.apply_exists (gs := gs) hDeclares ht0WF hComment
    hBackendId fun pid hp => hParent ver t0 pid hverF ht0 hp
  obtain ⟨mfvs, rfl⟩ := Value.eq_struct_of_hasType hfs
  rcases FileVersion.eq_of_hasType hd.fileVersion hverTy with rfl | rfl
  all_goals exact ⟨_, .EApply _ hargs
    (Eval.Yields.let_
      (.hashmapPut (.structGet (.structGet (.varRef (by yields_lookup)) hcmF) (by exact hcF))
        (.structGet (.varRef (by yields_lookup)) hrefF) (.varRef (by yields_lookup)) herase)
      (.let_ (.app_global (by yields_lookup using hDeclares.threadsFor) (by yields_lookup)
          (.cons (.varRef (by yields_lookup))
            (.cons (.structGet (.varRef (by yields_lookup)) hverF) .nil)) (by exact happly))
        (.let_ (.app_global (by yields_lookup using hDeclares.addComment) (by yields_lookup)
            (.cons (.varRef (by yields_lookup)) (.cons (.varRef (by yields_lookup)) .nil))
            (by exact happ))
          (.let_ (.structUpdate (.structGet (.varRef (by yields_lookup)) hcmF)
              (.cons "comments" (.varRef (by yields_lookup)) .nil))
            (.indMatch (.structGet (.varRef (by yields_lookup)) hverF) rfl
              (.let_ (.structUpdate (.varRef (by yields_lookup))
                  (.cons _ (.varRef (by yields_lookup)) .nil))
                (.let_ (.hashmapPut (.structGet (.structGet (.varRef (by yields_lookup)) hfmF)
                    (by exact hfsF)) (.varRef (by yields_lookup)) (.varRef (by yields_lookup))
                    hferase)
                  (.let_ (.structUpdate (.structGet (.varRef (by yields_lookup)) hfmF)
                      (.cons "state" (.varRef (by yields_lookup)) .nil))
                    (.structUpdate (.varRef (by yields_lookup))
                      (.cons "commentBeingEdited" (Eval.ENone _)
                        (.cons "commentManager" (.varRef (by yields_lookup))
                          (.cons "fileManager" (.varRef (by yields_lookup)) .nil))))))))))))⟩

/-- The configuration's `createComment` always answers on a `Comment`. -/
def State.CreateCommentReturns (td : TypeDecls) (state : Value) : Prop :=
  ∀ cfg f, state.field? "configuration" = some cfg → cfg.field? "createComment" = some f →
    ∀ c, c.HasType td (.struct "Comment") → Value.CallYields td f [c]

/-- `completeCommentWithContent` always answers on a `State` and a `string`, given well-formed thread
pools (including the parent of the comment being edited being registered where it is added) and a
`createComment` that always answers. -/
theorem completeCommentWithContent.apply_exists {td : TypeDecls} {gs : Globals}
    {state content : Value}
    (hDeclares : Model.Declares td gs)
    (hWF : State.WellFormed td state)
    (hcontent : content.HasType td .string)
    (hReturns : State.CreateCommentReturns td state) :
    ∃ v, completeCommentWithContent.Apply td gs [state, content] v := by
  have hd := hDeclares.toDeclaresTypes
  have hstate := hWF.hasType
  have hargs : ArgsHaveType td completeCommentWithContent.parameters [state, content] :=
    .cons "state0" hstate (.cons "newContent" hcontent .nil)
  suffices h : ∃ v, Eval.Yields td (completeCommentWithContent.callEnv gs [state, content])
      completeCommentWithContent.body v by
    obtain ⟨v, hv⟩ := h
    exact ⟨v, .EApply _ hargs hv⟩
  obtain ⟨s, rfl⟩ := Value.hasType_string_iff.mp hcontent
  obtain ⟨cbe, hcbeF, hcbeTy⟩ := Value.hasType_field hstate hd.state
    (f := "commentBeingEdited") (t := .option (.struct "Comment")) rfl
  show ∃ v, Eval.Yields td _ (.optionMatch _ _ _ _) v
  cases hcbeTy with
  | optionNone =>
    exact ⟨_, Eval.Yields.optionMatch_none (.structGet (.varRef (by yields_lookup)) hcbeF)
      (.exceptError .stringLit)⟩
  | @optionSome c0 _ hc0 =>
  refine Eval.Yields.exists_optionMatch_some (.structGet (.varRef (by yields_lookup)) hcbeF) ?_
  have hlenY := Eval.Yields.equals (td := td)
    (env := ⟨("comment0", c0) :: (completeCommentWithContent.callEnv gs [state, .string s]).bindings,
      (completeCommentWithContent.callEnv gs [state, .string s]).globals⟩)
    (.stringLength (.varRef (x := "newContent") (v := .string s) (by yields_lookup)))
    (.intLit (i := 0)) rfl
  cases hb : ((s.length : Int) == 0) with
  | true =>
    rw [hb] at hlenY
    exact ⟨_, Eval.EIteTrue _ _ _ hlenY (Eval.Yields.exceptError .stringLit)⟩
  | false =>
  rw [hb] at hlenY
  refine Eval.Yields.exists_ite_false hlenY ?_
  obtain ⟨cfvs0, rfl⟩ := Value.eq_struct_of_hasType hc0
  have hc1 : (Value.struct "Comment" (FieldValues.update cfvs0 [("content", .string s)])).HasType
      td (.struct "Comment") :=
    Value.hasType_struct_update hd.comment hc0 fun f t w hft hw => by
      by_cases hf : f = "content"
      · subst hf
        obtain rfl : t = .string := by simpa [Comment, List.lookup] using hft.symm
        obtain rfl : w = .string s := by simpa [List.lookup] using hw.symm
        exact .string s
      · have hf' : (f == "content") = false := by simpa using hf
        simp [List.lookup, hf'] at hw
  refine Eval.Yields.exists_let_
    (.structUpdate (.varRef (by yields_lookup)) (.cons "content" (.varRef (by yields_lookup)) .nil)) ?_
  obtain ⟨cfg, hcfgF, hcfgTy⟩ := Value.hasType_field hstate hd.state
    (f := "configuration") (t := .struct "Configuration") rfl
  obtain ⟨fv, hfF, hfTy⟩ := Value.hasType_field hcfgTy hd.configuration
    (f := "createComment") (t := .fn [.struct "Comment"] (.option (.struct "ServerId"))) rfl
  obtain ⟨cb, cg, ps, fbody, rfl⟩ : fv.IsClosure := by
    cases fv with
    | closure => exact ⟨_, _, _, _, rfl⟩
    | _ => cases hfTy
  obtain ⟨cctx, r, henv, hinfer, hty⟩ := Value.hasType_closure_iff.mp hfTy
  obtain ⟨hps, rfl⟩ := Ty.fn.inj hty
  obtain ⟨⟨x, tx⟩, rfl⟩ := List.length_eq_one_iff.mp (by simpa using congrArg List.length hps.symm)
  obtain rfl : tx = .struct "Comment" := by simpa using hps.symm
  obtain ⟨o, hcall⟩ := hReturns _ _ hcfgF hfF _ hc1 _ _ _ _ rfl
  have hoTy : o.HasType td (.option (.struct "ServerId")) :=
    Eval.hasType hcall (Env.hasType_extend (.cons x hc1 .nil) henv) (by simpa using hinfer)
  cases hoTy with
  | optionNone =>
    exact ⟨_, Eval.Yields.optionMatch_none
      (.app (.structGet (.structGet (.varRef (by yields_lookup)) hcfgF) hfF)
        (.cons (.varRef (by yields_lookup)) .nil) (.cons x hc1 .nil) hcall)
      (.exceptError .stringLit)⟩
  | @optionSome w _ hwTy =>
  refine Eval.Yields.exists_optionMatch_some
    (.app (.structGet (.structGet (.varRef (by yields_lookup)) hcfgF) hfF)
      (.cons (.varRef (by yields_lookup)) .nil) (.cons x hc1 .nil) hcall) ?_
  have hc2 : (Value.struct "Comment" (FieldValues.update
      (FieldValues.update cfvs0 [("content", .string s)])
      [("backendId", .option (some w))])).HasType td (.struct "Comment") :=
    Value.hasType_struct_update hd.comment hc1 fun f t v hft hv => by
      by_cases hf : f = "backendId"
      · subst hf
        obtain rfl : t = .option (.struct "ServerId") := by
          simpa [Comment, List.lookup] using hft.symm
        obtain rfl : v = .option (some w) := by simpa [List.lookup] using hv.symm
        exact .optionSome hwTy
      · have hf' : (f == "backendId") = false := by simpa using hf
        simp [List.lookup, hf'] at hv
  have hb2 : (Value.struct "Comment" (FieldValues.update
      (FieldValues.update cfvs0 [("content", .string s)])
      [("backendId", .option (some w))])).field? "backendId" = some (.option (some w)) := by
    obtain ⟨b0, hb0, -⟩ := Value.hasType_field hc0 hd.comment
      (f := "backendId") (t := .option (.struct "ServerId")) rfl
    simp only [Value.field?] at hb0
    simp [Value.field?, hb0, List.lookup]
  -- the updates leave the parent and the location as the edited comment had them
  have hparent : ∀ p, (Value.struct "Comment" (FieldValues.update
      (FieldValues.update cfvs0 [("content", .string s)])
      [("backendId", .option (some w))])).field? "parent" = some p →
      (Value.struct "Comment" cfvs0).field? "parent" = some p := by
    intro p hp
    simpa [Value.field?, List.lookup] using hp
  obtain ⟨locv, hloc0F, hlocTy⟩ := Comment.hasType_location hd hc0
  have hlocF : (Value.struct "Comment" (FieldValues.update
      (FieldValues.update cfvs0 [("content", .string s)])
      [("backendId", .option (some w))])).field? "location" = some locv := by
    simp only [Value.field?] at hloc0F
    simp [Value.field?, List.lookup, hloc0F]
  refine Eval.Yields.exists_let_
    (.structUpdate (.varRef (by yields_lookup))
      (.cons "backendId" (Eval.ESome _ (Eval.Yields.varRef (by yields_lookup))) .nil)) ?_
  rcases CommentLocation.eq_of_hasType hd.commentLocation hlocTy with rfl | ⟨l, rfl, hl⟩
  · refine Eval.Yields.exists_indMatch (.structGet (.varRef (by yields_lookup)) hlocF) rfl ?_
    obtain ⟨st, happ⟩ := completeCommentWithContent.finalizeTopLevel.apply_exists (gs := gs)
      hDeclares hstate hWF.topLevel hc2 hb2 fun cm t pid hcm ht hp =>
        hWF.parentRegistered _ t pid hcbeF
          (by simp [State.threadsFor?, hloc0F, hcm, ht]) (hparent _ hp)
    exact ⟨_, .let_ (.app_global (by yields_lookup using hDeclares.finalizeTopLevel)
        (by yields_lookup) (.cons (.varRef (by yields_lookup)) (.cons (.varRef (by yields_lookup))
          .nil)) (by exact happ))
      (.exceptOk (.tupleNew (.cons (.varRef (by yields_lookup))
        (.cons (.varRef (by yields_lookup)) .nil))))⟩
  · refine Eval.Yields.exists_indMatch (.structGet (.varRef (by yields_lookup)) hlocF) rfl ?_
    obtain ⟨fr, hfrF, hfrTy⟩ := Value.hasType_field hl hd.commentFileLocation
      (f := "fileRef") (t := .struct "ModifiedFileRef") rfl
    refine Eval.Yields.exists_let_ (.structGet (.varRef (by yields_lookup)) hfrF) ?_
    obtain ⟨ffvs, fkvs, hfmF, hfsF, hfkeys, hfvals⟩ := State.fileManagerFields hd hstate
    have hfsF' : (Value.struct "ModifiedFileManager" ffvs).field? "state" =
        some (.hashmap fkvs) := hfsF
    obtain ⟨o, ho⟩ :=
      KeyValues.lookup?_of_comparable hd.comparableModifiedFileRef hfkeys hfrTy
    cases o with
    | none =>
      exact ⟨_, Eval.Yields.optionMatch_none
        (.hashmapGet (.structGet (.structGet (.varRef (by yields_lookup)) hfmF) (by exact hfsF))
          (.varRef (by yields_lookup)) ho) (.exceptError .stringLit)⟩
    | some fs =>
    obtain ⟨k', hmem⟩ := KeyValues.mem_of_lookup? ho
    have hfsTy := hfvals _ hmem
    refine Eval.Yields.exists_optionMatch_some
      (.hashmapGet (.structGet (.structGet (.varRef (by yields_lookup)) hfmF) (by exact hfsF))
        (.varRef (by yields_lookup)) ho) ?_
    obtain ⟨st, happ⟩ := completeCommentWithContent.finalizeFileScoped.apply_exists (gs := gs)
      hDeclares hstate hc2 hb2 hl hfrTy hfsTy (hWF.files _ _ hfmF hfsF _ hmem)
      fun ver t pid hver ht hp => by
        refine hWF.parentRegistered _ t pid hcbeF ?_ (hparent _ hp)
        rcases ht with ⟨rfl, ht⟩ | ⟨rfl, ht⟩ <;>
          simp [State.threadsFor?, hloc0F, hfmF, hfrF, hfsF', ho, hver, ht]
    exact ⟨_, .let_ (.app_global (by yields_lookup using hDeclares.finalizeFileScoped)
        (by yields_lookup)
        (.cons (.varRef (by yields_lookup)) (.cons (.varRef (by yields_lookup))
          (.cons (.varRef (by yields_lookup)) (.cons (.varRef (by yields_lookup))
            (.cons (.varRef (by yields_lookup)) .nil))))) (by exact happ))
      (.exceptOk (.tupleNew (.cons (.varRef (by yields_lookup))
        (.cons (.varRef (by yields_lookup)) .nil))))⟩

/-- `finalizeTopLevel` checks against the model's tables. -/
theorem completeCommentWithContent.finalizeTopLevel.wellTyped :
    completeCommentWithContent.finalizeTopLevel.WellTyped modelProgram.typeDecls
      modelProgram.globals :=
  modelProgram.wellTyped "completeCommentWithContent.finalizeTopLevel" _ rfl

/-- `finalizeFileScoped` checks against the model's tables. -/
theorem completeCommentWithContent.finalizeFileScoped.wellTyped :
    completeCommentWithContent.finalizeFileScoped.WellTyped modelProgram.typeDecls
      modelProgram.globals :=
  modelProgram.wellTyped "completeCommentWithContent.finalizeFileScoped" _ rfl

/-- `completeCommentWithContent` checks against the model's tables. -/
theorem completeCommentWithContent.wellTyped :
    completeCommentWithContent.WellTyped modelProgram.typeDecls modelProgram.globals :=
  modelProgram.wellTyped "completeCommentWithContent" _ rfl

/-- Whatever `completeCommentWithContent` returns under the model's tables is an
`except string tuple(State, Comment)`. -/
theorem completeCommentWithContent.apply_hasType_modelProgram {args : List Value} {v : Value}
    (h : completeCommentWithContent.Apply modelProgram.typeDecls modelProgram.globals args v) :
    v.HasType modelProgram.typeDecls
      (.except .string (.tuple [.struct "State", .struct "Comment"])) :=
  h.hasType modelProgram.wellTyped completeCommentWithContent.wellTyped

/-- `completeCommentWithContent` never goes wrong and always answers, given a well-formed state and
a `createComment` that always answers. -/
theorem completeCommentWithContent.progress {td : TypeDecls} {gs : Globals} {state content : Value}
    (hDeclares : Model.Declares td gs)
    (hWF : State.WellFormed td state)
    (hcontent : content.HasType td .string)
    (hReturns : State.CreateCommentReturns td state) :
    ¬Stuck td (completeCommentWithContent.callEnv gs [state, content])
        completeCommentWithContent.body ∧
      ∃ v, completeCommentWithContent.Apply td gs [state, content] v :=
  ⟨completeCommentWithContent.not_stuck hDeclares hWF hcontent
      fun cfg f hcfg hf c hc => (hReturns cfg f hcfg hf c hc).callNotStuck,
    completeCommentWithContent.apply_exists hDeclares hWF hcontent hReturns⟩

/-! # What a successful `completeCommentWithContent` did -/

/-- Binding a comment under its own ref keeps a manager well formed. -/
theorem CommentManager.WellFormed.put {td : TypeDecls} {cmfvs rest : FieldValues}
    {kvs kvs' : KeyValues} {ref c : Value} (hd : Model.DeclaresTypes td)
    (hWF : CommentManager.WellFormed td (.struct "CommentManager" cmfvs))
    (hcF : cmfvs.lookup "comments" = some (.hashmap kvs))
    (hrefTy : ref.HasType td (.struct "CommentRef")) (hcref : c.field? "ref" = some ref)
    (herase : KeyValues.erase? kvs ref = some kvs')
    (hTy : (Value.struct "CommentManager" (FieldValues.update cmfvs
      (("comments", .hashmap ((ref, c) :: kvs')) :: rest))).HasType td (.struct "CommentManager")) :
    CommentManager.WellFormed td (.struct "CommentManager" (FieldValues.update cmfvs
      (("comments", .hashmap ((ref, c) :: kvs')) :: rest))) := by
  refine ⟨hTy, fun r c' h => ?_⟩
  have hget : (KeyValues.lookup? ((ref, c) :: kvs') r).join = some c' := by
    simpa [CommentManager.get?, Value.lookupField?, Value.field?, hcF, List.lookup] using h
  obtain ⟨m, hmF, hmTy⟩ := Value.hasType_field hWF.hasType hd.commentManager
    (f := "comments") (t := .hashmap (.struct "CommentRef") (.struct "Comment")) rfl
  obtain rfl : m = .hashmap kvs := Option.some.inj (hmF.symm.trans hcF)
  have hkeys : ∀ p ∈ kvs, p.1.HasType td (.struct "CommentRef") := by
    cases hmTy with
    | hashmap hkeys _ => exact hkeys
  obtain ⟨kvs'', herase', hmem, hlk, hother⟩ :=
    KeyValues.erase?_of_keyTy hd.keyTyCommentRef hkeys hrefTy
  obtain rfl : kvs' = kvs'' := Option.some.inj (herase.symm.trans herase')
  unfold KeyValues.lookup? at hget
  split at hget
  · rename_i hb
    obtain rfl : c = c' := by simpa using hget
    rw [← CommentRef.eq_of_beq? hd ref r hrefTy hb]
    exact hcref
  · have hl : KeyValues.lookup? kvs' r = some (some c') := by
      simpa [Option.join_eq_some_iff] using hget
    have hrTy := KeyValues.keyHasType_of_lookup? (CommentRef.eq_of_beq? hd)
      (fun p hp => hkeys p (hmem p hp)) hl
    have hne : ¬r = ref := by
      rintro rfl
      rw [hlk] at hl
      cases hl
    rw [hother r hrTy hne] at hl
    exact hWF.refMatchesKey r c' (by simp [CommentManager.get?, Value.lookupField?, hmF, hl])
  · simp at hget

/-- `finalizeTopLevel` records the comment in the manager, adds it to the top-level pool, and clears
the comment being edited. -/
theorem completeCommentWithContent.finalizeTopLevel.apply_inv {td : TypeDecls} {gs : Globals}
    {state comment s : Value}
    (hDeclares : Model.Declares td gs)
    (h : completeCommentWithContent.finalizeTopLevel.Apply td gs [state, comment] s) :
    state.HasType td (.struct "State") ∧ comment.HasType td (.struct "Comment") ∧
    ∃ sfvs cmfvs kvs ref kvs' tl tl', state = .struct "State" sfvs ∧
      state.field? "commentManager" = some (.struct "CommentManager" cmfvs) ∧
      cmfvs.lookup "comments" = some (.hashmap kvs) ∧ cmfvs.lookup "topLevelThreads" = some tl ∧
      comment.field? "ref" = some ref ∧ ref.HasType td (.struct "CommentRef") ∧
      KeyValues.erase? kvs ref = some kvs' ∧
      CommentThreads.addComment.Apply td gs [tl, comment] tl' ∧
      s = .struct "State" (FieldValues.update sfvs
        [("commentBeingEdited", .option none),
          ("commentManager", .struct "CommentManager" (FieldValues.update cmfvs
            [("comments", .hashmap ((ref, comment) :: kvs')), ("topLevelThreads", tl'),
              ("selectedComment", .option none)]))]) := by
  have hd := hDeclares.toDeclaresTypes
  cases h with | EApply _ hargs hb =>
  cases hargs with | cons _ hstate hargs =>
  cases hargs with | cons _ hComment _ =>
  obtain ⟨sfvs, cfvs, kvs, rfl, hcmF, hcmTy, hcF, hkeys⟩ := State.commentManagerFields hd hstate
  obtain ⟨tl, htlF, -⟩ := Value.hasType_field hcmTy hd.commentManager
    (f := "topLevelThreads") (t := .struct "CommentThreads") rfl
  obtain ⟨ref, hrefF, hrefTy⟩ := Comment.hasType_ref hd hComment
  obtain ⟨kvs', herase, -⟩ := KeyValues.erase?_of_keyTy hd.keyTyCommentRef hkeys hrefTy
  rw [show completeCommentWithContent.finalizeTopLevel.callEnv gs [.struct "State" sfvs, comment] =
    ⟨[("state0", .struct "State" sfvs), ("comment0", comment)], gs⟩ from rfl] at hb
  obtain ⟨w1, h1, hb⟩ := Eval.let_inv hb
  obtain rfl := (Eval.Yields.hashmapPut
    (.structGet (.structGet (.varRef (by yields_lookup)) hcmF) (by exact hcF))
    (.structGet (.varRef (by yields_lookup)) hrefF) (.varRef (by yields_lookup)) herase).unique h1
  obtain ⟨tl', h2, hb⟩ := Eval.let_inv hb
  obtain ⟨vs, hlen, hvs, happ⟩ := FuncDecl.apply_of_eval_app
    (by yields_lookup using hDeclares.addComment) (by yields_lookup) h2
  obtain rfl := Eval.Yields.eq_of_args hvs hlen
    (.cons (.structGet (.structGet (.varRef (by yields_lookup)) hcmF) htlF)
      (.cons (.varRef (by yields_lookup)) .nil))
  obtain ⟨w3, h3, hb⟩ := Eval.let_inv hb
  obtain rfl := (Eval.Yields.structUpdate (.structGet (.varRef (by yields_lookup)) hcmF)
    (.cons "comments" (.varRef (by yields_lookup))
      (.cons "topLevelThreads" (.varRef (by yields_lookup))
        (.cons "selectedComment" (Eval.ENone _) .nil)))).unique h3
  have := (Eval.Yields.structUpdate (.varRef (by yields_lookup))
    (.cons "commentBeingEdited" (Eval.ENone _)
      (.cons "commentManager" (.varRef (by yields_lookup)) .nil))).unique hb
  exact ⟨hstate, hComment, sfvs, cfvs, kvs, ref, kvs', tl, tl', rfl, hcmF, hcF, htlF, hrefF,
    hrefTy, herase, happ, this⟩

/-- `finalizeFileScoped` records the comment in the manager, adds it to the pool for its version in
the state of its file, and clears the comment being edited. -/
theorem completeCommentWithContent.finalizeFileScoped.apply_inv {td : TypeDecls} {gs : Globals}
    {state comment loc fileRef fs s : Value}
    (hDeclares : Model.Declares td gs)
    (h : completeCommentWithContent.finalizeFileScoped.Apply td gs
      [state, comment, loc, fileRef, fs] s) :
    state.HasType td (.struct "State") ∧ comment.HasType td (.struct "Comment") ∧
    fs.HasType td (.struct "ModifiedFileState") ∧
    ∃ sfvs cmfvs kvs ref kvs' ffvs fkvs fkvs' mfvs pool t0 t1, state = .struct "State" sfvs ∧
      state.field? "commentManager" = some (.struct "CommentManager" cmfvs) ∧
      cmfvs.lookup "comments" = some (.hashmap kvs) ∧
      comment.field? "ref" = some ref ∧ ref.HasType td (.struct "CommentRef") ∧
      KeyValues.erase? kvs ref = some kvs' ∧
      state.field? "fileManager" = some (.struct "ModifiedFileManager" ffvs) ∧
      ffvs.lookup "state" = some (.hashmap fkvs) ∧ KeyValues.erase? fkvs fileRef = some fkvs' ∧
      fs = .struct "ModifiedFileState" mfvs ∧
      ((loc.field? "version" = some (.ind "FileVersion" "Base" []) ∧ pool = "baseThreads") ∨
        (loc.field? "version" = some (.ind "FileVersion" "Current" []) ∧
          pool = "currentThreads")) ∧
      mfvs.lookup pool = some t0 ∧ CommentThreads.addComment.Apply td gs [t0, comment] t1 ∧
      s = .struct "State" (FieldValues.update sfvs
        [("commentBeingEdited", .option none),
          ("commentManager", .struct "CommentManager" (FieldValues.update cmfvs
            [("comments", .hashmap ((ref, comment) :: kvs'))])),
          ("fileManager", .struct "ModifiedFileManager" (FieldValues.update ffvs
            [("state", .hashmap ((fileRef, .struct "ModifiedFileState"
              (FieldValues.update mfvs [(pool, t1)])) :: fkvs'))]))]) := by
  have hd := hDeclares.toDeclaresTypes
  cases h with | EApply _ hargs hb =>
  cases hargs with | cons _ hstate hargs =>
  cases hargs with | cons _ hComment hargs =>
  cases hargs with | cons _ hloc hargs =>
  cases hargs with | cons _ hfileRef hargs =>
  cases hargs with | cons _ hfs _ =>
  obtain ⟨sfvs, cfvs, kvs, rfl, hcmF, -, hcF, hkeys⟩ := State.commentManagerFields hd hstate
  obtain ⟨ffvs, fkvs, hfmF, hfsF, hfkeys, -⟩ := State.fileManagerFields hd hstate
  obtain ⟨ref, hrefF, hrefTy⟩ := Comment.hasType_ref hd hComment
  obtain ⟨kvs', herase, -⟩ := KeyValues.erase?_of_keyTy hd.keyTyCommentRef hkeys hrefTy
  obtain ⟨fkvs', hferase⟩ :=
    KeyValues.erase?_of_comparable hd.comparableModifiedFileRef hfkeys hfileRef
  obtain ⟨ver, hverF, hverTy⟩ := Value.hasType_field hloc hd.commentFileLocation
    (f := "version") (t := .ind "FileVersion") rfl
  obtain ⟨t0, happly, ht0⟩ :=
    ModifiedFileState.threadsFor.apply_eval (gs := gs) hd hfs hverTy
  obtain ⟨mfvs, rfl⟩ := Value.eq_struct_of_hasType hfs
  rw [show completeCommentWithContent.finalizeFileScoped.callEnv gs
      [.struct "State" sfvs, comment, loc, fileRef, .struct "ModifiedFileState" mfvs] =
    ⟨[("state0", .struct "State" sfvs), ("comment0", comment), ("loc", loc), ("fileRef", fileRef),
      ("modifiedFileState", .struct "ModifiedFileState" mfvs)], gs⟩ from rfl] at hb
  obtain ⟨w1, h1, hb⟩ := Eval.let_inv hb
  obtain rfl := (Eval.Yields.hashmapPut
    (.structGet (.structGet (.varRef (by yields_lookup)) hcmF) (by exact hcF))
    (.structGet (.varRef (by yields_lookup)) hrefF) (.varRef (by yields_lookup)) herase).unique h1
  obtain ⟨w2, h2, hb⟩ := Eval.let_inv hb
  obtain rfl : t0 = w2 := ((Eval.Yields.app_global (by yields_lookup using hDeclares.threadsFor)
    (by yields_lookup) (.cons (.varRef (by yields_lookup))
      (.cons (.structGet (.varRef (by yields_lookup)) hverF) .nil)) happly).unique h2).symm
  obtain ⟨t1, h3, hb⟩ := Eval.let_inv hb
  obtain ⟨vs, hlen, hvs, happ⟩ := FuncDecl.apply_of_eval_app
    (by yields_lookup using hDeclares.addComment) (by yields_lookup) h3
  obtain rfl := Eval.Yields.eq_of_args hvs hlen
    (.cons (.varRef (by yields_lookup)) (.cons (.varRef (by yields_lookup)) .nil))
  obtain ⟨w4, h4, hb⟩ := Eval.let_inv hb
  obtain rfl := (Eval.Yields.structUpdate (.structGet (.varRef (by yields_lookup)) hcmF)
    (.cons "comments" (.varRef (by yields_lookup)) .nil)).unique h4
  refine ⟨hstate, hComment, hfs, sfvs, cfvs, kvs, ref, kvs', ffvs, fkvs, fkvs', mfvs, ?_⟩
  rcases ht0 with ⟨rfl, ht0⟩ | ⟨rfl, ht0⟩
  · refine ⟨"baseThreads", t0, t1, rfl, hcmF, hcF, hrefF, hrefTy, herase, hfmF, hfsF, hferase, rfl,
      .inl ⟨hverF, rfl⟩, ht0, happ, ?_⟩
    exact (Eval.Yields.indMatch (.structGet (.varRef (by yields_lookup)) hverF) rfl
      (.let_ (.structUpdate (.varRef (by yields_lookup))
          (.cons _ (.varRef (by yields_lookup)) .nil))
        (.let_ (.hashmapPut (.structGet (.structGet (.varRef (by yields_lookup)) hfmF)
            (by exact hfsF)) (.varRef (by yields_lookup)) (.varRef (by yields_lookup)) hferase)
          (.let_ (.structUpdate (.structGet (.varRef (by yields_lookup)) hfmF)
              (.cons "state" (.varRef (by yields_lookup)) .nil))
            (.structUpdate (.varRef (by yields_lookup))
              (.cons "commentBeingEdited" (Eval.ENone _)
                (.cons "commentManager" (.varRef (by yields_lookup))
                  (.cons "fileManager" (.varRef (by yields_lookup)) .nil)))))))).unique hb
  · refine ⟨"currentThreads", t0, t1, rfl, hcmF, hcF, hrefF, hrefTy, herase, hfmF, hfsF, hferase,
      rfl, .inr ⟨hverF, rfl⟩, ht0, happ, ?_⟩
    exact (Eval.Yields.indMatch (.structGet (.varRef (by yields_lookup)) hverF) rfl
      (.let_ (.structUpdate (.varRef (by yields_lookup))
          (.cons _ (.varRef (by yields_lookup)) .nil))
        (.let_ (.hashmapPut (.structGet (.structGet (.varRef (by yields_lookup)) hfmF)
            (by exact hfsF)) (.varRef (by yields_lookup)) (.varRef (by yields_lookup)) hferase)
          (.let_ (.structUpdate (.structGet (.varRef (by yields_lookup)) hfmF)
              (.cons "state" (.varRef (by yields_lookup)) .nil))
            (.structUpdate (.varRef (by yields_lookup))
              (.cons "commentBeingEdited" (Eval.ENone _)
                (.cons "commentManager" (.varRef (by yields_lookup))
                  (.cons "fileManager" (.varRef (by yields_lookup)) .nil)))))))).unique hb

/-- A successful call edited the comment being edited into one carrying the new, non-empty content
and a server id, and handed it to the finalize helper for its location. -/
theorem completeCommentWithContent.apply_ok_inv {td : TypeDecls} {gs : Globals}
    {state content r : Value}
    (hDeclares : Model.Declares td gs)
    (h : completeCommentWithContent.Apply td gs [state, content] (.except (.ok r))) :
    ∃ str c0 c2, content = .string str ∧ str ≠ "" ∧
      state.field? "commentBeingEdited" = some (.option (some c0)) ∧
      c2.field? "content" = some (.string str) ∧
      (∀ f, f ≠ "content" → f ≠ "backendId" → c2.field? f = c0.field? f) ∧
      (∃ sid, c2.field? "backendId" = some (.option (some sid))) ∧
      ((c2.field? "location" = some (.ind "CommentLocation" "TopLevel" []) ∧
          ∃ s, completeCommentWithContent.finalizeTopLevel.Apply td gs [state, c2] s ∧
            r = .tuple [s, c2]) ∨
        ∃ loc fileRef fm kvs fs,
          c2.field? "location" = some (.ind "CommentLocation" "FileLocation" [loc]) ∧
          loc.field? "fileRef" = some fileRef ∧ state.field? "fileManager" = some fm ∧
          fm.field? "state" = some (.hashmap kvs) ∧ KeyValues.lookup? kvs fileRef = some (some fs) ∧
          ∃ s, completeCommentWithContent.finalizeFileScoped.Apply td gs
              [state, c2, loc, fileRef, fs] s ∧ r = .tuple [s, c2]) := by
  have hd := hDeclares.toDeclaresTypes
  cases h with | EApply _ hargs hb =>
  cases hargs with | cons _ hstate hargs =>
  cases hargs with | cons _ hcontent _ =>
  obtain ⟨str, rfl⟩ := Value.hasType_string_iff.mp hcontent
  obtain ⟨cbe, hcbeF, hcbeTy⟩ := Value.hasType_field hstate hd.state
    (f := "commentBeingEdited") (t := .option (.struct "Comment")) rfl
  rw [show completeCommentWithContent.callEnv gs [state, .string str] =
    ⟨[("state0", state), ("newContent", .string str)], gs⟩ from rfl] at hb
  cases hb with
  | EOptionMatchNone _ _ _ _ _ hn => cases hn
  | EOptionMatchSome _ _ _ _ hs hb =>
  rename_i c0
  obtain rfl := (Eval.Yields.structGet (.varRef (by yields_lookup)) hcbeF).unique hs
  cases hcbeTy with | optionSome hc0 =>
  cases hb with
  | EIteTrue _ _ _ _ hn => cases hn
  | EIteFalse _ _ _ hc hb =>
  have hlen := (Eval.Yields.equals (.stringLength (.varRef (x := "newContent") (v := .string str)
    (by yields_lookup))) (.intLit (i := 0)) rfl).unique hc
  have hne : str ≠ "" := by
    rintro rfl
    simp at hlen
  obtain ⟨cfvs0, rfl⟩ := Value.eq_struct_of_hasType hc0
  obtain ⟨c1, hc1, hb⟩ := Eval.let_inv hb
  obtain rfl := (Eval.Yields.structUpdate (.varRef (by yields_lookup))
    (.cons "content" (.varRef (by yields_lookup)) .nil)).unique hc1
  cases hb with
  | EOptionMatchNone _ _ _ _ _ hn => cases hn
  | EOptionMatchSome _ _ _ _ hcr hb =>
  rename_i sid
  obtain ⟨c2, hc2, hb⟩ := Eval.let_inv hb
  obtain rfl := (Eval.Yields.structUpdate (.varRef (by yields_lookup))
    (.cons "backendId" (Eval.ESome _ (Eval.Yields.varRef (by yields_lookup))) .nil)).unique hc2
  obtain ⟨locv, hloc0F, hlocTy⟩ := Comment.hasType_location hd hc0
  have hlocF : (Value.struct "Comment" (FieldValues.update
      (FieldValues.update cfvs0 [("content", .string str)])
      [("backendId", .option (some sid))])).field? "location" = some locv := by
    simp only [Value.field?] at hloc0F
    simp [Value.field?, List.lookup, hloc0F]
  obtain ⟨cv, hcv, -⟩ := Value.hasType_field hc0 hd.comment (f := "content") (t := .string) rfl
  obtain ⟨bv, hbv, -⟩ := Value.hasType_field hc0 hd.comment
    (f := "backendId") (t := .option (.struct "ServerId")) rfl
  simp only [Value.field?] at hcv hbv
  refine ⟨str, _, .struct "Comment" (FieldValues.update
      (FieldValues.update cfvs0 [("content", .string str)]) [("backendId", .option (some sid))]),
    rfl, hne, hcbeF, by simp [Value.field?, List.lookup, hcv], ?_,
    ⟨sid, by simp [Value.field?, hbv]⟩, ?_⟩
  · intro f h1 h2
    have h1' : (f == "content") = false := by simpa using h1
    have h2' : (f == "backendId") = false := by simpa using h2
    simp [Value.field?, List.lookup, h1', h2']
  cases hb with | EIndMatch _ _ hscrut halt hb =>
  obtain hl := (Eval.Yields.structGet (.varRef (by yields_lookup)) hlocF).unique hscrut
  rcases CommentLocation.eq_of_hasType hd.commentLocation hlocTy with rfl | ⟨l, rfl, hl'⟩
  · obtain ⟨rfl, rfl, rfl⟩ := Value.ind.inj hl
    simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at halt
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj halt
    refine .inl ⟨hlocF, ?_⟩
    obtain ⟨s, hs, hb⟩ := Eval.let_inv hb
    obtain ⟨vs, hlen, hvs, happ⟩ := FuncDecl.apply_of_eval_app
      (by yields_lookup using hDeclares.finalizeTopLevel) (by yields_lookup) hs
    obtain rfl := Eval.Yields.eq_of_args hvs hlen
      (.cons (.varRef (by yields_lookup)) (.cons (.varRef (by yields_lookup)) .nil))
    have := (Eval.Yields.exceptOk (ty := .string) (.tupleNew (.cons (.varRef (by yields_lookup))
      (.cons (.varRef (by yields_lookup)) .nil)))).unique hb
    exact ⟨s, happ, by simpa using this⟩
  · obtain ⟨rfl, rfl, rfl⟩ := Value.ind.inj hl
    simp only [List.lookup] at halt
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (by simpa using halt)
    obtain ⟨fr, hfrF, -⟩ := Value.hasType_field hl' hd.commentFileLocation
      (f := "fileRef") (t := .struct "ModifiedFileRef") rfl
    obtain ⟨w, hw, hb⟩ := Eval.let_inv hb
    obtain rfl := (Eval.Yields.structGet (.varRef (by yields_lookup)) hfrF).unique hw
    obtain ⟨ffvs, fkvs, hfmF, hfsF, -, -⟩ := State.fileManagerFields hd hstate
    cases hb with
    | EOptionMatchNone _ _ _ _ _ hn => cases hn
    | EOptionMatchSome _ _ _ _ hget hb =>
    rename_i fs
    obtain ⟨kvs, vk, hm, hk, hlk⟩ := Eval.hashmapGet_inv hget
    obtain rfl : kvs = fkvs := Value.hashmap.inj
      ((Eval.Yields.structGet (.structGet (.varRef (by yields_lookup)) hfmF) (by exact hfsF)).unique hm)
    obtain rfl := (Eval.Yields.varRef (by yields_lookup)).unique hk
    refine .inr ⟨l, _, _, _, fs, hlocF, hfrF, hfmF, hfsF, hlk, ?_⟩
    obtain ⟨s, hs, hb⟩ := Eval.let_inv hb
    obtain ⟨vs, hlen, hvs, happ⟩ := FuncDecl.apply_of_eval_app
      (by yields_lookup using hDeclares.finalizeFileScoped) (by yields_lookup) hs
    obtain rfl := Eval.Yields.eq_of_args hvs hlen
      (.cons (.varRef (by yields_lookup)) (.cons (.varRef (by yields_lookup))
        (.cons (.varRef (by yields_lookup)) (.cons (.varRef (by yields_lookup))
          (.cons (.varRef (by yields_lookup)) .nil)))))
    have := (Eval.Yields.exceptOk (ty := .string) (.tupleNew (.cons (.varRef (by yields_lookup))
      (.cons (.varRef (by yields_lookup)) .nil)))).unique hb
    exact ⟨s, happ, by simpa using this⟩

/-- If completeCommentWithContent returns `ok` (is successful), there is no comment being edited in
the new state. -/
theorem completeCommentWithContent.clears_commentBeingEdited {td : TypeDecls} {gs : Globals}
    {state content s c : Value}
    (hDeclares : Model.Declares td gs)
    (h : completeCommentWithContent.Apply td gs [state, content] (.except (.ok (.tuple [s, c])))) :
    s.field? "commentBeingEdited" = some (.option none) := by
  have hd := hDeclares.toDeclaresTypes
  have hcbe : ∀ sfvs, (Value.struct "State" sfvs).HasType td (.struct "State") → ∀ us,
      us.lookup "commentBeingEdited" = some (.option none) →
      (Value.struct "State" (FieldValues.update sfvs us)).field? "commentBeingEdited" =
        some (.option none) := by
    intro sfvs hstate us hus
    obtain ⟨cbe, hcbeF, _⟩ := Value.hasType_field hstate hd.state
      (f := "commentBeingEdited") (t := .option (.struct "Comment")) rfl
    simp only [Value.field?] at hcbeF ⊢
    simp [hcbeF, hus]
  obtain ⟨_, _, c2, _, _, _, _, _, _, hfin⟩ := completeCommentWithContent.apply_ok_inv hDeclares h
  rcases hfin with ⟨_, s', happ, hr⟩ | ⟨_, _, _, _, _, _, _, _, _, _, s', happ, hr⟩
  · obtain ⟨rfl, _⟩ : s = s' ∧ c = c2 := by simpa using hr
    obtain ⟨hstate, _, _, _, _, _, _, _, _, rfl, _, _, _, _, _, _, _, rfl⟩ :=
      completeCommentWithContent.finalizeTopLevel.apply_inv hDeclares happ
    exact hcbe _ hstate _ (by simp [List.lookup])
  · obtain ⟨rfl, _⟩ : s = s' ∧ c = c2 := by simpa using hr
    obtain ⟨hstate, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, _, _, _, _, _, _, _, _, _, _, _,
      -, rfl⟩ := completeCommentWithContent.finalizeFileScoped.apply_inv hDeclares happ
    exact hcbe _ hstate _ (by simp [List.lookup])

/-- completeCommentWithContent never creates a new comment with empty content. -/
theorem completeCommentWithContent.content_nonempty {td : TypeDecls} {gs : Globals}
    {state content s c : Value}
    (hDeclares : Model.Declares td gs)
    (h : completeCommentWithContent.Apply td gs [state, content] (.except (.ok (.tuple [s, c])))) :
    ∃ str, c.field? "content" = some (.string str) ∧ str ≠ "" := by
  obtain ⟨str, _, c2, _, hne, _, hcontent, _, _, hfin⟩ :=
    completeCommentWithContent.apply_ok_inv hDeclares h
  obtain rfl : c = c2 := by
    rcases hfin with ⟨_, s', _, hr⟩ | ⟨_, _, _, _, _, _, _, _, _, _, s', _, hr⟩ <;>
      exact (by simpa using hr : s = s' ∧ c = c2).2
  exact ⟨str, hcontent, hne⟩

/-- If completeCommentWithContent is given a well-formed state and it succeeds, it produces a
well-formed state. -/
theorem completeCommentWithContent.preserves_wellFormed {td : TypeDecls} {gs : Globals}
    {state content s c : Value}
    (hDeclares : Model.Declares td gs)
    (hWellTyped : Globals.WellTyped td gs)
    (hWF : State.WellFormed td state)
    (h : completeCommentWithContent.Apply td gs [state, content] (.except (.ok (.tuple [s, c])))) :
    State.WellFormed td s := by
  have hd := hDeclares.toDeclaresTypes
  obtain ⟨str, c0, c2, rfl, -, hcbeF, -, hsame, ⟨sid, hb2⟩, hfin⟩ :=
    completeCommentWithContent.apply_ok_inv hDeclares h
  -- the comment added has the ref, parent and location of the comment being edited
  have hrefSame := hsame "ref" (by decide) (by decide)
  have hparentSame := hsame "parent" (by decide) (by decide)
  have hlocSame := hsame "location" (by decide) (by decide)
  have hFreshFor : ∀ t, State.threadsFor? state c0 = some t → CommentThreads.Fresh t c2 :=
    fun t ht ref hr => hWF.editedFresh c0 t ref hcbeF ht (hrefSame.symm.trans hr)
  have hParentFor : ∀ t, State.threadsFor? state c0 = some t → ∀ pid,
      c2.field? "parent" = some (.option (some pid)) →
      ∃ ref, CommentThreads.serverRef? t pid = some ref :=
    fun t ht pid hp => hWF.parentRegistered c0 t pid hcbeF ht (hparentSame.symm.trans hp)
  -- with nothing being edited, the last two clauses hold of any state
  have hOf : ∀ s', s'.HasType td (.struct "State") →
      s'.field? "commentBeingEdited" = some (.option none) →
      (∀ cm, s'.field? "commentManager" = some cm → CommentManager.WellFormed td cm) →
      (∀ cm t, s'.field? "commentManager" = some cm →
        cm.field? "topLevelThreads" = some t → CommentThreads.WellFormed td t) →
      (∀ fm kvs, s'.field? "fileManager" = some fm → fm.field? "state" = some (.hashmap kvs) →
        ∀ p ∈ kvs, ∀ t, p.2.field? "baseThreads" = some t ∨ p.2.field? "currentThreads" = some t →
          CommentThreads.WellFormed td t) →
      State.WellFormed td s' := by
    intro s' hTy hcbe hcm htl hfiles
    refine ⟨hTy, hcm, htl, hfiles, fun c t pid hc => ?_, fun c t ref hc => ?_⟩ <;>
      (rw [hcbe] at hc; cases hc)
  rcases hfin with ⟨hlocF, s', happ, hr⟩ |
    ⟨loc, fileRef, fm, kvs, fs, hlocF, hfrF, hfmF, hfsF, hlk, s', happ, hr⟩
  · obtain ⟨rfl, rfl⟩ : s = s' ∧ c = c2 := by simpa using hr
    have hsTy : s.HasType td (.struct "State") :=
      Globals.apply_hasType hWellTyped hDeclares.finalizeTopLevel happ
    obtain ⟨hstate, hc2Ty, sfvs, cmfvs, kvsC, ref, kvs', tl, tl', rfl, hcmF, hcF, htlF, hrefF, hrefTy,
      herase, hadd, rfl⟩ := completeCommentWithContent.finalizeTopLevel.apply_inv hDeclares happ
    have hloc0F := hlocSame.symm.trans hlocF
    have hthr : State.threadsFor? (.struct "State" sfvs) c0 = some tl := by
      have htlF' : (Value.struct "CommentManager" cmfvs).field? "topLevelThreads" = some tl := htlF
      simp [State.threadsFor?, hloc0F, hcmF, htlF']
    have htl'WF := CommentThreads.addComment.wellFormed hDeclares (hWF.topLevel _ tl hcmF htlF)
      hc2Ty hb2 (hParentFor tl hthr) (hFreshFor tl hthr) hadd
    have hcmL : sfvs.lookup "commentManager" = some (.struct "CommentManager" cmfvs) := hcmF
    obtain ⟨w, hwF, hwTy⟩ := Value.hasType_field hsTy hd.state
      (f := "commentManager") (t := .struct "CommentManager") rfl
    simp only [Value.field?, FieldValues.lookup_update, hcmL, List.lookup] at hwF
    obtain rfl := Option.some.inj hwF.symm
    obtain ⟨cbe, hcbeL, -⟩ := Value.hasType_field hstate hd.state
      (f := "commentBeingEdited") (t := .option (.struct "Comment")) rfl
    simp only [Value.field?] at hcbeL
    refine hOf _ hsTy (by simp [Value.field?, hcbeL, List.lookup]) (fun cm hcm => ?_)
      (fun cm t hcm ht => ?_) (fun fm kvs hfm => ?_)
    · simp only [Value.field?, FieldValues.lookup_update, hcmL, List.lookup] at hcm
      obtain rfl := Option.some.inj hcm.symm
      exact CommentManager.WellFormed.put hd (hWF.commentManager _ hcmF) hcF hrefTy hrefF herase hwTy
    · simp only [Value.field?, FieldValues.lookup_update, hcmL, List.lookup] at hcm
      obtain rfl := Option.some.inj hcm.symm
      simp [Value.field?, List.lookup, htlF] at ht
      subst ht
      exact htl'WF
    · exact hWF.files fm kvs (by simpa [Value.field?, List.lookup] using hfm)
  · obtain ⟨rfl, rfl⟩ : s = s' ∧ c = c2 := by simpa using hr
    have hsTy : s.HasType td (.struct "State") :=
      Globals.apply_hasType hWellTyped hDeclares.finalizeFileScoped happ
    obtain ⟨hstate, hc2Ty, hfsTy, sfvs, cmfvs, kvsC, ref, kvs', ffvs, fkvs, fkvs', mfvs, pool, t0, t1,
      rfl, hcmF, hcF, hrefF, hrefTy, herase, hfmF', hfsL, hferase, rfl, hver, hpool, hadd, rfl⟩ :=
      completeCommentWithContent.finalizeFileScoped.apply_inv hDeclares happ
    obtain rfl : fm = .struct "ModifiedFileManager" ffvs := Option.some.inj (hfmF.symm.trans hfmF')
    obtain rfl : fkvs = kvs := Value.hashmap.inj (Option.some.inj
      (hfsL.symm.trans (show ffvs.lookup "state" = some (.hashmap kvs) from hfsF)))
    have hloc0F := hlocSame.symm.trans hlocF
    obtain ⟨k', hmem⟩ := KeyValues.mem_of_lookup? hlk
    have hpoolF : (Value.struct "ModifiedFileState" mfvs).field? "baseThreads" = some t0 ∨
        (Value.struct "ModifiedFileState" mfvs).field? "currentThreads" = some t0 := by
      rcases hver with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact .inl hpool
      · exact .inr hpool
    have hthr : State.threadsFor? (.struct "State" sfvs) c0 = some t0 := by
      rcases hver with ⟨hv, rfl⟩ | ⟨hv, rfl⟩ <;>
      · have hp : (Value.struct "ModifiedFileState" mfvs).field? _ = some t0 := hpool
        simp [State.threadsFor?, hloc0F, hfmF, hfrF, hfsF, hlk, hv, hp]
    have ht0WF := hWF.files _ fkvs hfmF hfsF _ hmem t0 hpoolF
    have ht1WF := CommentThreads.addComment.wellFormed hDeclares ht0WF hc2Ty hb2
      (hParentFor t0 hthr) (hFreshFor t0 hthr) hadd
    have hcmL : sfvs.lookup "commentManager" = some (.struct "CommentManager" cmfvs) := hcmF
    have hfmL : sfvs.lookup "fileManager" = some (.struct "ModifiedFileManager" ffvs) := hfmF
    obtain ⟨w, hwF, hwTy⟩ := Value.hasType_field hsTy hd.state
      (f := "commentManager") (t := .struct "CommentManager") rfl
    simp only [Value.field?, FieldValues.lookup_update, hcmL, List.lookup] at hwF
    obtain rfl := Option.some.inj hwF.symm
    obtain ⟨cbe, hcbeL, -⟩ := Value.hasType_field hstate hd.state
      (f := "commentBeingEdited") (t := .option (.struct "Comment")) rfl
    simp only [Value.field?] at hcbeL
    refine hOf _ hsTy (by simp [Value.field?, hcbeL, List.lookup]) (fun cm hcm => ?_)
      (fun cm t hcm ht => ?_) (fun fm kvs hfm hkvs => ?_)
    · simp only [Value.field?, FieldValues.lookup_update, hcmL, List.lookup] at hcm
      obtain rfl := Option.some.inj hcm.symm
      exact CommentManager.WellFormed.put hd (hWF.commentManager _ hcmF) hcF hrefTy hrefF herase hwTy
    · simp only [Value.field?, FieldValues.lookup_update, hcmL, List.lookup] at hcm
      obtain rfl := Option.some.inj hcm.symm
      exact hWF.topLevel _ t hcmF (by simpa [Value.field?, List.lookup] using ht)
    · simp only [Value.field?, FieldValues.lookup_update, hfmL, List.lookup] at hfm
      obtain rfl := Option.some.inj hfm.symm
      simp [Value.field?, List.lookup, hfsL] at hkvs
      subst hkvs
      intro p hp t ht
      rcases List.mem_cons.mp hp with rfl | hp
      · -- the file's state: one pool is the new one, the other is as it was
        have hfield : ∀ f, (Value.struct "ModifiedFileState"
            (FieldValues.update mfvs [(pool, t1)])).field? f = some t →
            (f = pool ∧ t = t1) ∨ (Value.struct "ModifiedFileState" mfvs).field? f = some t := by
          intro f hf
          by_cases hfp : f = pool
          · subst hfp
            simp [Value.field?, hpool] at hf
            exact .inl ⟨rfl, hf.symm⟩
          · have hfp' : (f == pool) = false := by simpa using hfp
            refine .inr ?_
            simpa [Value.field?, List.lookup, hfp'] using hf
        rcases ht with ht | ht <;> rcases hfield _ ht with ⟨-, rfl⟩ | ht'
        · exact ht1WF
        · exact hWF.files _ fkvs hfmF hfsF _ hmem t (.inl ht')
        · exact ht1WF
        · exact hWF.files _ fkvs hfmF hfsF _ hmem t (.inr ht')
      · exact hWF.files _ fkvs hfmF hfsF p (KeyValues.mem_of_erase? hferase hp) t ht

/-- If completeCommentWithContent returns `ok` (is successful), the comment manager in the new state
contains the returned comment, and it carries the content that was given. -/
theorem completeCommentWithContent.records_comment {td : TypeDecls} {gs : Globals}
    {state content s c : Value}
    (hDeclares : Model.Declares td gs)
    (h : completeCommentWithContent.Apply td gs [state, content] (.except (.ok (.tuple [s, c])))) :
    c.field? "content" = some content ∧
      ∃ cm ref, s.field? "commentManager" = some cm ∧ CommentManager.get? cm ref = some c := by
  have hd := hDeclares.toDeclaresTypes
  -- the manager the helper builds binds the comment's ref to the comment
  have hget : ∀ sfvs cmfvs ref kvs' rest us, ref.HasType td (.struct "CommentRef") →
      (Value.struct "State" sfvs).field? "commentManager" =
        some (.struct "CommentManager" cmfvs) →
      us.lookup "commentManager" = some (.struct "CommentManager" (FieldValues.update cmfvs
        (("comments", .hashmap ((ref, c) :: kvs')) :: rest))) →
      cmfvs.lookup "comments" ≠ none →
      ∃ cm ref, (Value.struct "State" (FieldValues.update sfvs us)).field? "commentManager" =
        some cm ∧ CommentManager.get? cm ref = some c := by
    intro sfvs cmfvs ref kvs' rest us hrefTy hcmF hus hcF
    obtain ⟨b, hb, hbiff⟩ := hd.keyTyCommentRef ref ref hrefTy hrefTy
    obtain rfl : b = true := hbiff.mpr rfl
    obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.mp hcF
    simp only [Value.field?] at hcmF
    refine ⟨.struct "CommentManager" (FieldValues.update cmfvs
      (("comments", .hashmap ((ref, c) :: kvs')) :: rest)), ref,
      by simp [Value.field?, hcmF, hus], ?_⟩
    simp [CommentManager.get?, Value.lookupField?, Value.field?, hm, List.lookup,
      KeyValues.lookup?, hb]
  obtain ⟨str, _, c2, rfl, _, _, hcontent, _, _, hfin⟩ :=
    completeCommentWithContent.apply_ok_inv hDeclares h
  rcases hfin with ⟨_, s', happ, hr⟩ | ⟨_, _, _, _, _, _, _, _, _, _, s', happ, hr⟩
  · obtain ⟨rfl, rfl⟩ : s = s' ∧ c = c2 := by simpa using hr
    obtain ⟨_, _, sfvs, cmfvs, kvs, ref, kvs', _, tl', rfl, hcmF, hcF, _, hrefF, hrefTy, _, _, rfl⟩ :=
      completeCommentWithContent.finalizeTopLevel.apply_inv hDeclares happ
    exact ⟨hcontent, hget sfvs cmfvs ref kvs'
      [("topLevelThreads", tl'), ("selectedComment", .option none)] _ hrefTy hcmF
      (by simp [List.lookup])
      (by simp [hcF])⟩
  · obtain ⟨rfl, rfl⟩ : s = s' ∧ c = c2 := by simpa using hr
    obtain ⟨_, _, _, sfvs, cmfvs, kvs, ref, kvs', _, _, _, _, _, _, _, rfl, hcmF, hcF, _,
      hrefTy, _, _, _, _, _, _, _, _, rfl⟩ :=
      completeCommentWithContent.finalizeFileScoped.apply_inv hDeclares happ
    exact ⟨hcontent, hget sfvs cmfvs ref kvs' [] _ hrefTy hcmF (by simp [List.lookup])
      (by simp [hcF])⟩

end
