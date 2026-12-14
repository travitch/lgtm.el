module

public import Lgtm.Lang.Eval
public import Lgtm.Lang.Eval.Yields
public import Lgtm.Lang.Progress
public import Lgtm.Lang.TypeCheck
public import Lgtm.Lang.Value
public import Lgtm.Model.CommentThreads.Properties
public import Lgtm.Model.Files.Lemmas
public import Lgtm.Model.Interface.Operations
public import Lgtm.Model.Program
public import Lgtm.Model.WellTyped

/-! # Support lemmas for the `Interface` properties

Inversion lemmas for calls to the interface operations, and the facts about `State` they need.  The
correctness statements they serve are in `Model.Interface.Properties`. -/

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

/-- Inversion: the argument is a struct and the answer is `ok` of it with `commentBeingEdited`
cleared. -/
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

/-- The modified files of a `State` are `ModifiedFileRef`s. -/
theorem State.modifiedFiles_hasType {td : TypeDecls} {state fm : Value} {refs : List Value}
    (hd : Model.DeclaresTypes td) (hstate : state.HasType td (.struct "State"))
    (h1 : state.field? "fileManager" = some fm) (h2 : fm.field? "modifiedFiles" = some (.list refs)) :
    ∀ r ∈ refs, r.HasType td (.struct "ModifiedFileRef") := by
  obtain ⟨fm', hfmF, hfmTy⟩ := Value.hasType_field hstate hd.state
    (f := "fileManager") (t := .struct "ModifiedFileManager") rfl
  obtain rfl := Option.some.inj (hfmF.symm.trans h1)
  obtain ⟨w, hw, hwTy⟩ := Value.hasType_field hfmTy hd.modifiedFileManager
    (f := "modifiedFiles") (t := .list (.struct "ModifiedFileRef")) rfl
  obtain rfl := Option.some.inj (hw.symm.trans h2)
  intro r hr
  cases hwTy with
  | list h => exact h r hr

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

/-- `finalizeFileScoped` never goes wrong, given a `State`, a comment with a server id, and a file
state whose thread pools are well formed. -/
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
            (.cons _ (.varRef (by yields_lookup)) (.cons "selectedComment" (Eval.ENone _) .nil)))
          (.let_ (.hashmapPut (.structGet (.structGet (.varRef (by yields_lookup)) hfmF)
              (by exact hfsF)) (.varRef (by yields_lookup)) (.varRef (by yields_lookup)) hferase)
            (.let_ (.structUpdate (.structGet (.varRef (by yields_lookup)) hfmF)
                (.cons "state" (.varRef (by yields_lookup)) .nil))
              (.structUpdate (.varRef (by yields_lookup))
                (.cons "commentBeingEdited" (Eval.ENone _)
                  (.cons "commentManager" (.varRef (by yields_lookup))
                    (.cons "fileManager" (.varRef (by yields_lookup)) .nil)))))))))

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
                  (.cons _ (.varRef (by yields_lookup)) (.cons "selectedComment" (Eval.ENone _) .nil)))
                (.let_ (.hashmapPut (.structGet (.structGet (.varRef (by yields_lookup)) hfmF)
                    (by exact hfsF)) (.varRef (by yields_lookup)) (.varRef (by yields_lookup))
                    hferase)
                  (.let_ (.structUpdate (.structGet (.varRef (by yields_lookup)) hfmF)
                      (.cons "state" (.varRef (by yields_lookup)) .nil))
                    (.structUpdate (.varRef (by yields_lookup))
                      (.cons "commentBeingEdited" (Eval.ENone _)
                        (.cons "commentManager" (.varRef (by yields_lookup))
                          (.cons "fileManager" (.varRef (by yields_lookup)) .nil))))))))))))⟩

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
    fs.HasType td (.struct "ModifiedFileState") ∧ fileRef.HasType td (.struct "ModifiedFileRef") ∧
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
              (FieldValues.update mfvs [(pool, t1), ("selectedComment", .option none)])) ::
                fkvs'))]))]) := by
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
  refine ⟨hstate, hComment, hfs, hfileRef, sfvs, cfvs, kvs, ref, kvs', ffvs, fkvs, fkvs', mfvs, ?_⟩
  rcases ht0 with ⟨rfl, ht0⟩ | ⟨rfl, ht0⟩
  · refine ⟨"baseThreads", t0, t1, rfl, hcmF, hcF, hrefF, hrefTy, herase, hfmF, hfsF, hferase, rfl,
      .inl ⟨hverF, rfl⟩, ht0, happ, ?_⟩
    exact (Eval.Yields.indMatch (.structGet (.varRef (by yields_lookup)) hverF) rfl
      (.let_ (.structUpdate (.varRef (by yields_lookup))
          (.cons _ (.varRef (by yields_lookup)) (.cons "selectedComment" (Eval.ENone _) .nil)))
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
          (.cons _ (.varRef (by yields_lookup)) (.cons "selectedComment" (Eval.ENone _) .nil)))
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

/-! # Support lemmas for `addRemoteComments`

File states are keyed by `ModifiedFileRef`, compared by `Value.Equiv` rather than `=`, so finding a
file's state across puts needs `Value.Equiv` symmetric and transitive; those come first.  Then
existence lemmas for the forms and helpers the body uses. -/

theorem FieldValues.extract?_cons_self {f : FieldName} {b : Value} {fvs : FieldValues} :
    FieldValues.extract? f ((f, b) :: fvs) = some (b, fvs) := by
  simp [FieldValues.extract?]

theorem FieldValues.extract?_cons_ne {f g : FieldName} {b : Value} {fvs : FieldValues}
    (h : f ≠ g) :
    FieldValues.extract? f ((g, b) :: fvs) =
      (FieldValues.extract? f fvs).map fun p => (p.1, (g, b) :: p.2) := by
  have : (f == g) = false := by simpa using h
  simp [FieldValues.extract?, this]

/-- Extracting two distinct names commutes. -/
theorem FieldValues.extract?_comm {f g : FieldName} (hfg : f ≠ g) :
    ∀ {fcs rc rc' : FieldValues} {c0 c : Value},
      FieldValues.extract? g fcs = some (c0, rc) → FieldValues.extract? f rc = some (c, rc') →
      ∃ rest, FieldValues.extract? f fcs = some (c, rest) ∧
        FieldValues.extract? g rest = some (c0, rc')
  | [], _, _, _, _, h, _ => by simp [FieldValues.extract?] at h
  | (h, x) :: fcs, rc, rc', c0, c, h1, h2 => by
    by_cases hgh : g = h
    · subst hgh
      rw [FieldValues.extract?_cons_self] at h1
      obtain ⟨rfl, rfl⟩ : x = c0 ∧ fcs = rc := by simpa using h1
      refine ⟨(g, x) :: rc', ?_, FieldValues.extract?_cons_self⟩
      rw [FieldValues.extract?_cons_ne hfg, h2]
      rfl
    · rw [FieldValues.extract?_cons_ne hgh] at h1
      obtain ⟨⟨c0', rc1⟩, he1, hp⟩ := Option.map_eq_some_iff.mp h1
      obtain ⟨rfl, rfl⟩ : c0' = c0 ∧ (h, x) :: rc1 = rc := by simpa using hp
      by_cases hfh : f = h
      · subst hfh
        rw [FieldValues.extract?_cons_self] at h2
        obtain ⟨rfl, rfl⟩ := by simpa using h2
        exact ⟨fcs, FieldValues.extract?_cons_self, he1⟩
      · rw [FieldValues.extract?_cons_ne hfh] at h2
        obtain ⟨⟨c', rc1'⟩, he2, hp2⟩ := Option.map_eq_some_iff.mp h2
        obtain ⟨rfl, rfl⟩ : c' = c ∧ (h, x) :: rc1' = rc' := by simpa using hp2
        obtain ⟨rest, hr1, hr2⟩ := FieldValues.extract?_comm hfg he1 he2
        refine ⟨(h, x) :: rest, ?_, ?_⟩
        · rw [FieldValues.extract?_cons_ne hfh, hr1]
          rfl
        · rw [FieldValues.extract?_cons_ne hgh, hr2]
          rfl

/-- A field extracted from one side of an `EquivFields` has a counterpart on the other. -/
theorem Value.EquivFields.extract? :
    ∀ {fbs fcs : FieldValues} {f : FieldName} {b : Value} {rb : FieldValues},
      Value.EquivFields fbs fcs → FieldValues.extract? f fbs = some (b, rb) →
      ∃ c rc, FieldValues.extract? f fcs = some (c, rc) ∧ Value.Equiv b c ∧
        Value.EquivFields rb rc
  | [], _, _, _, _, _, h => by simp [FieldValues.extract?] at h
  | (g, b0) :: fbs, fcs, f, b, rb, hE, hx => by
    simp only [Value.EquivFields] at hE
    split at hE
    · next c0 rc hgc =>
      obtain ⟨hb0, hrest⟩ := hE
      by_cases hfg : f = g
      · subst hfg
        rw [FieldValues.extract?_cons_self] at hx
        obtain ⟨rfl, rfl⟩ := by simpa using hx
        exact ⟨c0, rc, hgc, hb0, hrest⟩
      · rw [FieldValues.extract?_cons_ne hfg] at hx
        obtain ⟨⟨b', rb'⟩, hx', hp⟩ := Option.map_eq_some_iff.mp hx
        obtain ⟨rfl, rfl⟩ : b' = b ∧ (g, b0) :: rb' = rb := by simpa using hp
        obtain ⟨c, rc', h1, h2, h3⟩ := Value.EquivFields.extract? hrest hx'
        obtain ⟨rest, hr1, hr2⟩ := FieldValues.extract?_comm hfg hgc h1
        refine ⟨c, rest, hr1, h2, ?_⟩
        simp only [Value.EquivFields, hr2]
        exact ⟨hb0, h3⟩
    · exact hE.elim

/-- Putting a field back in front of the other side of an `EquivFields`. -/
theorem Value.EquivFields.cons_of_extract? :
    ∀ {fbs rb fas : FieldValues} {f : FieldName} {a b : Value},
      FieldValues.extract? f fbs = some (b, rb) → Value.Equiv b a → Value.EquivFields rb fas →
      Value.EquivFields fbs ((f, a) :: fas)
  | [], _, _, _, _, _, h, _, _ => by simp [FieldValues.extract?] at h
  | (g, b0) :: fbs, rb, fas, f, a, b, hx, hba, hE => by
    by_cases hfg : f = g
    · subst hfg
      rw [FieldValues.extract?_cons_self] at hx
      obtain ⟨rfl, rfl⟩ := by simpa using hx
      simp only [Value.EquivFields, FieldValues.extract?_cons_self]
      exact ⟨hba, hE⟩
    · rw [FieldValues.extract?_cons_ne hfg] at hx
      obtain ⟨⟨b', rb'⟩, hx', hp⟩ := Option.map_eq_some_iff.mp hx
      obtain ⟨rfl, rfl⟩ : b' = b ∧ (g, b0) :: rb' = rb := by simpa using hp
      simp only [Value.EquivFields] at hE
      split at hE
      · next c0 rfas hgc =>
        obtain ⟨hb0, hrest⟩ := hE
        have ih := Value.EquivFields.cons_of_extract? hx' hba hrest
        simp only [Value.EquivFields, FieldValues.extract?_cons_ne (Ne.symm hfg), hgc,
          Option.map_some]
        exact ⟨hb0, ih⟩
      · exact hE.elim

set_option hygiene false in
/-- One case of `Value.Equiv.symm`: split the other side and close what is left. -/
local macro "equiv_symm_step" : tactic => `(tactic|
  (rcases b with y|y|y|(_|y)|(y|y)|y|⟨y⟩|y|y|y|⟨m, y⟩|⟨m, d, y⟩|y <;>
    simp [Value.Equiv] at h ⊢ <;>
    first
      | exact h.symm
      | (rcases h with ⟨rfl, rfl, rfl, rfl⟩; simp)
      | exact Value.Equiv.symm _ _ h
      | exact Value.EquivList.symm _ _ h
      | exact ⟨h.1.symm, Value.EquivFields.symm _ _ h.2⟩
      | exact ⟨h.1.symm, h.2.1.symm, Value.EquivList.symm _ _ h.2.2⟩))

set_option hygiene false in
/-- One case of `Value.Equiv.trans`: split the other two sides and close what is left. -/
local macro "equiv_trans_step" : tactic => `(tactic|
  (rcases b with y|y|y|(_|y)|(y|y)|y|⟨y⟩|y|y|y|⟨m, y⟩|⟨m, d, y⟩|y <;>
    simp [Value.Equiv] at h1 ⊢ <;>
    rcases c with z|z|z|(_|z)|(z|z)|z|⟨z⟩|z|z|z|⟨k, z⟩|⟨k, e, z⟩|z <;>
    simp [Value.Equiv] at h2 ⊢ <;>
    first
      | exact h1.trans h2
      | (subst_vars; simp)
      | (obtain ⟨rfl, rfl, rfl, rfl⟩ := h1; exact h2)
      | exact Value.Equiv.trans _ _ _ h1 h2
      | exact Value.EquivList.trans _ _ _ h1 h2
      | exact ⟨h1.1.trans h2.1, Value.EquivFields.trans _ _ _ h1.2 h2.2⟩
      | exact ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, Value.EquivList.trans _ _ _ h1.2.2 h2.2.2⟩))

mutual

theorem Value.Equiv.symm : ∀ (a b : Value), Value.Equiv a b → Value.Equiv b a
  | .bool x, b, h => by equiv_symm_step
  | .int x, b, h => by equiv_symm_step
  | .string x, b, h => by equiv_symm_step
  | .option none, b, h => by equiv_symm_step
  | .option (some x), b, h => by equiv_symm_step
  | .except (.ok x), b, h => by equiv_symm_step
  | .except (.error x), b, h => by equiv_symm_step
  | .list x, b, h => by equiv_symm_step
  | .array ⟨x⟩, b, h => by equiv_symm_step
  | .tuple x, b, h => by equiv_symm_step
  | .hashmap x, b, h => by equiv_symm_step
  | .closure x _ _ _, b, h => by equiv_symm_step
  | .struct n x, b, h => by equiv_symm_step
  | .ind n c x, b, h => by equiv_symm_step
  | .opaque x, b, h => by equiv_symm_step
  termination_by a => sizeOf a

theorem Value.EquivList.symm : ∀ (as bs : List Value), Value.EquivList as bs →
    Value.EquivList bs as
  | [], [], _ => trivial
  | a :: as, b :: bs, h => ⟨Value.Equiv.symm a b h.1, Value.EquivList.symm as bs h.2⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  termination_by as => sizeOf as

theorem Value.EquivFields.symm : ∀ (fas fbs : FieldValues),
    Value.EquivFields fas fbs → Value.EquivFields fbs fas
  | [], [], _ => by simp [Value.EquivFields]
  | [], _ :: _, h => by simp [Value.EquivFields] at h
  | (f, a) :: fas, fbs, h => by
    simp only [Value.EquivFields] at h
    split at h
    · next b rb hx =>
      exact Value.EquivFields.cons_of_extract? hx (Value.Equiv.symm a b h.1)
        (Value.EquivFields.symm fas rb h.2)
    · exact h.elim
  termination_by fas => sizeOf fas

end

mutual

theorem Value.Equiv.trans : ∀ (a b c : Value), Value.Equiv a b → Value.Equiv b c →
    Value.Equiv a c
  | .bool x, b, c, h1, h2 => by equiv_trans_step
  | .int x, b, c, h1, h2 => by equiv_trans_step
  | .string x, b, c, h1, h2 => by equiv_trans_step
  | .option none, b, c, h1, h2 => by equiv_trans_step
  | .option (some x), b, c, h1, h2 => by equiv_trans_step
  | .except (.ok x), b, c, h1, h2 => by equiv_trans_step
  | .except (.error x), b, c, h1, h2 => by equiv_trans_step
  | .list x, b, c, h1, h2 => by equiv_trans_step
  | .array ⟨x⟩, b, c, h1, h2 => by equiv_trans_step
  | .tuple x, b, c, h1, h2 => by equiv_trans_step
  | .hashmap x, b, c, h1, h2 => by equiv_trans_step
  | .closure x _ _ _, b, c, h1, h2 => by equiv_trans_step
  | .struct n x, b, c, h1, h2 => by equiv_trans_step
  | .ind n cn x, b, c, h1, h2 => by equiv_trans_step
  | .opaque x, b, c, h1, h2 => by equiv_trans_step
  termination_by a => sizeOf a

theorem Value.EquivList.trans : ∀ (as bs cs : List Value), Value.EquivList as bs →
    Value.EquivList bs cs → Value.EquivList as cs
  | [], [], [], _, _ => trivial
  | a :: as, b :: bs, c :: cs, h1, h2 =>
    ⟨Value.Equiv.trans a b c h1.1 h2.1, Value.EquivList.trans as bs cs h1.2 h2.2⟩
  | [], [], _ :: _, _, h => h.elim
  | [], _ :: _, _, h, _ => h.elim
  | _ :: _, [], _, h, _ => h.elim
  | _ :: _, _ :: _, [], _, h => h.elim
  termination_by as => sizeOf as

theorem Value.EquivFields.trans : ∀ (fas fbs fcs : FieldValues), Value.EquivFields fas fbs →
    Value.EquivFields fbs fcs → Value.EquivFields fas fcs
  | [], fbs, fcs, h1, h2 => by
    cases fbs with
    | nil => exact h2
    | cons _ _ => simp [Value.EquivFields] at h1
  | (f, a) :: fas, fbs, fcs, h1, h2 => by
    simp only [Value.EquivFields] at h1
    split at h1
    · next b rb hx =>
      obtain ⟨c, rc, hc, hbc, hr⟩ := Value.EquivFields.extract? h2 hx
      simp only [Value.EquivFields, hc]
      exact ⟨Value.Equiv.trans a b c h1.1 hbc, Value.EquivFields.trans fas rb rc h1.2 hr⟩
    · exact h1.elim
  termination_by fas => sizeOf fas

end


/-- A put at `k'` keeps a binding the map had for any key `k`. -/
theorem KeyValues.lookup?_put_of_lookup? {td : TypeDecls} {kt : Ty} (hK : Value.Comparable td kt)
    {kvs kvs' : KeyValues} {k k' v w : Value} (hkeys : ∀ p ∈ kvs, p.1.HasType td kt)
    (hk : k.HasType td kt) (hk' : k'.HasType td kt)
    (herase : KeyValues.erase? kvs k' = some kvs') (hl : KeyValues.lookup? kvs k = some (some w)) :
    ∃ w', KeyValues.lookup? ((k', v) :: kvs') k = some (some w') := by
  obtain ⟨x, hx⟩ := hK k' k hk' hk
  cases x with
  | true => exact ⟨v, by simp [KeyValues.lookup?, hx]⟩
  | false =>
  have hne : ¬Value.Equiv k' k := fun h => by
    simpa using (Value.beq?_eq_some_iff k' k false hx).mpr h
  suffices h : ∀ kvs kvs', (∀ p ∈ kvs, p.1.HasType td kt) →
      KeyValues.erase? kvs k' = some kvs' → KeyValues.lookup? kvs k = some (some w) →
      KeyValues.lookup? kvs' k = some (some w) from
    ⟨w, by simp [KeyValues.lookup?, hx, h kvs kvs' hkeys herase hl]⟩
  intro kvs
  induction kvs with
  | nil => intro _ _ _ hl; simp [KeyValues.lookup?] at hl
  | cons q rest ih =>
    obtain ⟨a, u⟩ := q
    intro kvs' hkeys herase hl
    have ha := hkeys (a, u) List.mem_cons_self
    obtain ⟨y, hy⟩ := hK a k ha hk
    obtain ⟨z, hz⟩ := hK a k' ha hk'
    obtain ⟨r, hr⟩ := KeyValues.erase?_of_comparable hK
      (fun p hp => hkeys p (List.mem_cons_of_mem _ hp)) hk'
    have hkeys' := fun p hp => hkeys p (List.mem_cons_of_mem _ hp)
    cases y with
    | true =>
      cases z with
      | true =>
        exact absurd (Value.Equiv.trans _ _ _ (Value.Equiv.symm _ _ (Value.equiv_of_beq? hz))
          (Value.equiv_of_beq? hy)) hne
      | false =>
        obtain rfl : kvs' = (a, u) :: r := by simpa [KeyValues.erase?, hz, hr] using herase.symm
        simpa [KeyValues.lookup?, hy] using hl
    | false =>
      have hl' : KeyValues.lookup? rest k = some (some w) := by
        simpa [KeyValues.lookup?, hy] using hl
      have := ih r hkeys' hr hl'
      cases z with
      | true =>
        obtain rfl : kvs' = r := by simpa [KeyValues.erase?, hz, hr] using herase.symm
        exact this
      | false =>
        obtain rfl : kvs' = (a, u) :: r := by simpa [KeyValues.erase?, hz, hr] using herase.symm
        simpa [KeyValues.lookup?, hy] using this

/-- Two maps over the same keys bind the same keys. -/
theorem KeyValues.lookup?_some_of_keys : ∀ {kvs kvs' : KeyValues} {k w : Value},
    kvs.map Prod.fst = kvs'.map Prod.fst → KeyValues.lookup? kvs k = some (some w) →
    ∃ w', KeyValues.lookup? kvs' k = some (some w')
  | [], _, _, _, _, h => by simp [KeyValues.lookup?] at h
  | _ :: _, [], _, _, h, _ => by simp at h
  | (a, u) :: kvs, (a', u') :: kvs', k, w, hk, hl => by
    simp only [List.map_cons, List.cons.injEq] at hk
    obtain ⟨rfl, hk⟩ := hk
    simp only [KeyValues.lookup?] at hl ⊢
    split at hl
    · next h => exact ⟨u', by simp⟩
    · next h =>
      obtain ⟨w', hw'⟩ := KeyValues.lookup?_some_of_keys hk hl
      exact ⟨w', by simp [hw']⟩
    · simp at hl

namespace Eval.Yields

theorem boolLit {td : TypeDecls} {env : Env} {b : Bool} :
    Yields td env (.boolLit b) (.bool b) := Eval.EBoolLit _

theorem optionNone {td : TypeDecls} {env : Env} {t : Ty} :
    Yields td env (.optionNone t) (.option none) := Eval.ENone _

theorem optionSome {td : TypeDecls} {env : Env} {e : Expression} {v : Value}
    (h : Yields td env e v) : Yields td env (.optionSome e) (.option (some v)) := Eval.ESome _ h

theorem exists_lt_int {td : TypeDecls} {env : Env} {l r : Expression} {a b : Int}
    (hl : Yields td env l (.int a)) (hr : Yields td env r (.int b)) :
    ∃ x, Yields td env (.lt l r) (.bool x) :=
  ⟨_, Eval.ELt _ _ hl hr rfl⟩

/-- A fold has a value when every step from an accumulator satisfying `P` does, keeping `P`. -/
theorem exists_listFoldl {td : TypeDecls} {env : Env} {e i f : Expression} {vs : List Value}
    {a : Value} {cb : Bindings} {cg : Globals} {ps : Context} {body : Expression}
    {P : List Value → Value → Prop}
    (he : Yields td env e (.list vs)) (hi : Yields td env i a)
    (hf : Yields td env f (.closure cb cg ps body)) (h0 : P [] a)
    (hstep : ∀ d acc x, x ∈ vs → P d acc → ArgsHaveType td ps [acc, x] ∧
      ∃ acc', Yields td (Env.extend ⟨cb, cg⟩ ps [acc, x]) body acc' ∧ P (d ++ [x]) acc') :
    ∃ v, Yields td env (.prim (.builtin .listFoldl) [] [e, i, f]) v ∧ P vs v := by
  have aux : ∀ (rest : List Value) d a, (∀ x ∈ rest, x ∈ vs) → P d a →
      ∃ accs, rest.length = accs.length ∧
        (∀ p ∈ List.foldSteps a rest accs, ArgsHaveType td ps [p.1.1, p.1.2] ∧
          Eval td (Env.extend ⟨cb, cg⟩ ps [p.1.1, p.1.2]) body p.2) ∧
        P (d ++ rest) (accs.getLastD a) := by
    intro rest
    induction rest with
    | nil => intro d a _ ha; exact ⟨[], rfl, by simp, by simpa using ha⟩
    | cons x rest ih =>
      intro d a hsub ha
      obtain ⟨hat, acc', hacc', hP⟩ := hstep d a x (hsub x List.mem_cons_self) ha
      obtain ⟨accs, hlen, hall, hP'⟩ :=
        ih (d ++ [x]) acc' (fun y hy => hsub y (List.mem_cons_of_mem _ hy)) hP
      refine ⟨acc' :: accs, by simp [hlen], ?_, by rw [List.getLastD_cons]; simpa using hP'⟩
      intro p hp
      rw [List.foldSteps_cons_cons] at hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨hat, hacc'⟩
      · exact hall p hp
  obtain ⟨accs, hlen, hall, hP⟩ := aux vs [] a (fun _ h => h) h0
  exact ⟨_, Eval.listFoldl_intro he hi hf hlen (fun p hp => (hall p hp).1)
    (fun p hp => (hall p hp).2) rfl, by simpa using hP⟩

/-- A search has a value when the predicate answers a `bool` at every element. -/
theorem exists_listFindIndex {td : TypeDecls} {env : Env} {e f : Expression} {vs : List Value}
    {cb : Bindings} {cg : Globals} {ps : Context} {body : Expression}
    (he : Yields td env e (.list vs)) (hf : Yields td env f (.closure cb cg ps body))
    (hall : ∀ u ∈ vs, ArgsHaveType td ps [u] ∧
      ∃ b, Yields td (Env.extend ⟨cb, cg⟩ ps [u]) body (.bool b)) :
    ∃ o, Yields td env (.prim (.builtin .listFindIndex) [] [e, f]) (.option o) := by
  have split : ∀ ws : List Value, (∀ u ∈ ws, u ∈ vs) →
      (∀ u ∈ ws, Yields td (Env.extend ⟨cb, cg⟩ ps [u]) body (.bool false)) ∨
      ∃ pre w post, ws = pre ++ w :: post ∧
        (∀ u ∈ pre, Yields td (Env.extend ⟨cb, cg⟩ ps [u]) body (.bool false)) ∧
        Yields td (Env.extend ⟨cb, cg⟩ ps [w]) body (.bool true) := by
    intro ws
    induction ws with
    | nil => intro _; exact .inl (by simp)
    | cons x ws ih =>
      intro hsub
      obtain ⟨b, hb⟩ := (hall x (hsub x List.mem_cons_self)).2
      cases b with
      | true => exact .inr ⟨[], x, ws, rfl, by simp, hb⟩
      | false =>
        rcases ih (fun u hu => hsub u (List.mem_cons_of_mem _ hu)) with h | ⟨pre, w, post, rfl, hpre, hw⟩
        · exact .inl fun u hu => by
            rcases List.mem_cons.mp hu with rfl | hu
            · exact hb
            · exact h u hu
        · refine .inr ⟨x :: pre, w, post, rfl, fun u hu => ?_, hw⟩
          rcases List.mem_cons.mp hu with rfl | hu
          · exact hb
          · exact hpre u hu
  rcases split vs (fun _ h => h) with h | ⟨pre, w, post, rfl, hpre, hw⟩
  · exact ⟨none, listFindIndex_notFound he hf fun u hu => ⟨(hall u hu).1, h u hu⟩⟩
  · exact ⟨_, listFindIndex_found he hf (fun u hu => ⟨(hall u (by simp [hu])).1, hpre u hu⟩)
      (hall w (by simp)).1 hw⟩

/-- A mapping over a hashmap has a value when the function answers at every binding. -/
theorem exists_hashmapMap {td : TypeDecls} {env : Env} {m f : Expression} {kvs : KeyValues}
    {cb : Bindings} {cg : Globals} {ps : Context} {body : Expression} {Q : Value → Prop}
    (hm : Yields td env m (.hashmap kvs)) (hf : Yields td env f (.closure cb cg ps body))
    (hall : ∀ p ∈ kvs, ArgsHaveType td ps [p.1, p.2] ∧
      ∃ w, Yields td (Env.extend ⟨cb, cg⟩ ps [p.1, p.2]) body w ∧ Q w) :
    ∃ kvs', Yields td env (.prim (.builtin .hashmapMap) [] [m, f]) (.hashmap kvs') ∧
      kvs.map Prod.fst = kvs'.map Prod.fst ∧ ∀ p ∈ kvs', Q p.2 := by
  have aux : ∀ ws : KeyValues, (∀ p ∈ ws, p ∈ kvs) → ∃ ws', ws.map Prod.fst = ws'.map Prod.fst ∧
      (∀ p ∈ ws.zip ws', ArgsHaveType td ps [p.1.1, p.1.2] ∧
        Eval td (Env.extend ⟨cb, cg⟩ ps [p.1.1, p.1.2]) body p.2.2) ∧ ∀ p ∈ ws', Q p.2 := by
    intro ws
    induction ws with
    | nil => intro _; exact ⟨[], rfl, by simp, by simp⟩
    | cons q ws ih =>
      intro hsub
      obtain ⟨hat, w, hw, hQ⟩ := hall q (hsub q List.mem_cons_self)
      obtain ⟨ws', hk, hz, hq⟩ := ih fun p hp => hsub p (List.mem_cons_of_mem _ hp)
      refine ⟨(q.1, w) :: ws', by simp [hk], fun p hp => ?_, fun p hp => ?_⟩
      · rw [List.zip_cons_cons] at hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨hat, hw⟩
        · exact hz p hp
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact hQ
        · exact hq p hp
  obtain ⟨kvs', hk, hz, hq⟩ := aux kvs (fun _ h => h)
  exact ⟨kvs', Eval.hashmapMap_intro hm hf hk (fun p hp => (hz p hp).1) (fun p hp => (hz p hp).2),
    hk, hq⟩


/-! The branching forms carrying a property of the value out past them. -/

theorem existsQ_let_ {td : TypeDecls} {env : Env} {x : String} {e body : Expression} {w : Value}
    {Q : Value → Prop} (he : Yields td env e w)
    (h : ∃ v, Yields td ⟨(x, w) :: env.bindings, env.globals⟩ body v ∧ Q v) :
    ∃ v, Yields td env (.let_ x e body) v ∧ Q v :=
  let ⟨v, hv, hq⟩ := h; ⟨v, let_ he hv, hq⟩

theorem existsQ_optionMatch_some {td : TypeDecls} {env : Env} {scrut nbody : Expression}
    {x : String} {sbody : Expression} {w : Value} {Q : Value → Prop}
    (hscrut : Yields td env scrut (.option (some w)))
    (h : ∃ v, Yields td ⟨(x, w) :: env.bindings, env.globals⟩ sbody v ∧ Q v) :
    ∃ v, Yields td env (.optionMatch scrut nbody x sbody) v ∧ Q v :=
  let ⟨v, hv, hq⟩ := h; ⟨v, optionMatch_some hscrut hv, hq⟩

theorem existsQ_optionMatch_none {td : TypeDecls} {env : Env} {scrut nbody : Expression}
    {x : String} {sbody : Expression} {Q : Value → Prop}
    (hscrut : Yields td env scrut (.option none)) (h : ∃ v, Yields td env nbody v ∧ Q v) :
    ∃ v, Yields td env (.optionMatch scrut nbody x sbody) v ∧ Q v :=
  let ⟨v, hv, hq⟩ := h; ⟨v, optionMatch_none hscrut hv, hq⟩

theorem existsQ_ite {td : TypeDecls} {env : Env} {c thn els : Expression} {b : Bool}
    {Q : Value → Prop} (hc : Yields td env c (.bool b))
    (ht : b = true → ∃ v, Yields td env thn v ∧ Q v)
    (he : b = false → ∃ v, Yields td env els v ∧ Q v) :
    ∃ v, Yields td env (.ite c thn els) v ∧ Q v := by
  cases b with
  | false => obtain ⟨v, hv, hq⟩ := he rfl; exact ⟨v, Eval.EIteFalse _ _ _ hc hv, hq⟩
  | true => obtain ⟨v, hv, hq⟩ := ht rfl; exact ⟨v, Eval.EIteTrue _ _ _ hc hv, hq⟩

end Eval.Yields


/-- A `BatchScan` value over its maps. -/
def BatchScan.value (R L E : KeyValues) : Value :=
  .struct "BatchScan" [("seenRefs", .hashmap R), ("latestCreated", .hashmap L),
    ("earliestReply", .hashmap E)]

/-- What typing the fold in `CommentBatch.isWellFormed` keeps of its accumulator. -/
def CommentBatch.isWellFormed.ScanTy (td : TypeDecls) (acc : Value) : Prop :=
  acc = .option none ∨ ∃ R L E, acc = .option (some (BatchScan.value R L E)) ∧
    (∀ q ∈ R, q.1.HasType td (.struct "CommentRef") ∧ q.2.HasType td .bool) ∧
    (∀ q ∈ L, q.1.HasType td (.struct "ServerId") ∧ ∃ i : Int, q.2 = .int i) ∧
    (∀ q ∈ E, q.1.HasType td (.struct "ServerId") ∧ ∃ i : Int, q.2 = .int i)

theorem CommentBatch.isWellFormed.ScanTy.hasType {td : TypeDecls} {acc : Value}
    (hBatch : td.ss.lookup "BatchScan" = some BatchScan)
    (h : CommentBatch.isWellFormed.ScanTy td acc) :
    acc.HasType td (.option (.struct "BatchScan")) := by
  rcases h with rfl | ⟨R, L, E, rfl, hR, hL, hE⟩
  · exact .optionNone
  · have hint : ∀ (M : KeyValues), (∀ q ∈ M, q.1.HasType td (.struct "ServerId") ∧
        ∃ i : Int, q.2 = .int i) → (Value.hashmap M).HasType td (.hashmap (.struct "ServerId") .int) :=
      fun M hM => .hashmap (fun q hq => (hM q hq).1) fun q hq => by
        obtain ⟨i, hi⟩ := (hM q hq).2
        rw [hi]; exact .int i
    refine .optionSome (Value.hasType_struct_of_fields hBatch rfl fun p hp => ?_)
    simp only [BatchScan, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
      List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact .hashmap (fun q hq => (hR q hq).1) fun q hq => (hR q hq).2
    · exact hint L hL
    · exact hint E hE

/-- A lookup in a map of `int`s at a comparable key: absent, or an `int`. -/
theorem KeyValues.lookup?_int {td : TypeDecls} {kt : Ty} (hK : Value.Comparable td kt)
    {M : KeyValues} (hM : ∀ q ∈ M, q.1.HasType td kt ∧ ∃ i : Int, q.2 = .int i) {k : Value}
    (hk : k.HasType td kt) :
    KeyValues.lookup? M k = some none ∨ ∃ i : Int, KeyValues.lookup? M k = some (some (.int i)) := by
  obtain ⟨o, ho⟩ := KeyValues.lookup?_of_comparable hK (fun q hq => (hM q hq).1) hk
  cases o with
  | none => exact .inl ho
  | some w =>
    obtain ⟨k', hmem⟩ := KeyValues.mem_of_lookup? ho
    obtain ⟨i, hi⟩ := (hM _ hmem).2
    simp only at hi
    exact .inr ⟨i, by rw [ho, hi]⟩

/-- The keys and values of a put into a typed map are typed. -/
theorem KeyValues.put_typed {M M' : KeyValues} {P : Value × Value → Prop} {k v : Value}
    (hM : ∀ q ∈ M, P q) (herase : KeyValues.erase? M k = some M') (hkv : P (k, v)) :
    ∀ q ∈ (k, v) :: M', P q := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact hkv
  · exact hM q (KeyValues.mem_of_erase? herase hq)

/-- The step of the fold in `CommentBatch.isWellFormed` has a value and preserves `ScanTy`. -/
theorem CommentBatch.isWellFormed.step_exists {td : TypeDecls} {cb : Bindings} {cg : Globals}
    {acc c : Value} (hd : Model.DeclaresTypes td) (hc : c.HasType td (.struct "Comment"))
    (hP : CommentBatch.isWellFormed.ScanTy td acc) :
    ∃ acc', Eval.Yields td (Env.extend ⟨cb, cg⟩
        [("acc", .option (.struct "BatchScan")), ("c", .struct "Comment")] [acc, c])
      CommentBatch.isWellFormed.step acc' ∧ CommentBatch.isWellFormed.ScanTy td acc' := by
  have hRef := hd.rigidCommentRef.1
  have hSid := hd.rigidServerId.1
  obtain ⟨i, hi⟩ := Comment.hasType_createdTimestamp hd hc
  obtain ⟨ref, hrefF, hrefTy⟩ := Comment.hasType_ref hd hc
  unfold CommentBatch.isWellFormed.step
  rcases hP with rfl | ⟨R, L, E, rfl, hR, hL, hE⟩
  · exact ⟨_, Eval.Yields.optionMatch_none (.varRef (by yields_lookup)) .optionNone, .inl rfl⟩
  refine Eval.Yields.existsQ_optionMatch_some (.varRef (by yields_lookup)) ?_
  obtain ⟨bw, hbF, hbTy⟩ := Value.hasType_field hc hd.comment
    (f := "backendId") (t := .option (.struct "ServerId")) rfl
  cases hbTy with
  | optionNone =>
    exact ⟨_, Eval.Yields.optionMatch_none (.structGet (.varRef (by yields_lookup)) hbF)
      .optionNone, .inl rfl⟩
  | @optionSome sid _ hsidTy =>
  refine Eval.Yields.existsQ_optionMatch_some (.structGet (.varRef (by yields_lookup)) hbF) ?_
  obtain ⟨o, ho⟩ := KeyValues.lookup?_of_comparable hRef (fun q hq => (hR q hq).1) hrefTy
  cases o with
  | some _ =>
    exact ⟨_, Eval.Yields.optionMatch_some (.hashmapGet
      (.structGet (.varRef (by yields_lookup)) rfl) (.structGet (.varRef (by yields_lookup)) hrefF)
      ho) .optionNone, .inl rfl⟩
  | none =>
  refine Eval.Yields.existsQ_optionMatch_none (.hashmapGet
    (.structGet (.varRef (by yields_lookup)) rfl) (.structGet (.varRef (by yields_lookup)) hrefF)
    ho) ?_
  -- the small expressions over the maps, at any environment with the names bound
  have hcmp : ∀ (env : Env) (M : KeyValues) (sv x f : String) (k : Value) (lit : Bool),
      (∀ q ∈ M, q.1.HasType td (.struct "ServerId") ∧ ∃ i : Int, q.2 = .int i) →
      k.HasType td (.struct "ServerId") → env.lookup "c" = some c →
      env.lookup x = some k → Eval.Yields td env (.structGet (.varRef sv) f) (.hashmap M) →
      (∃ b, Eval.Yields td env
        (.optionMatch (.prim (.builtin .hashmapGet) []
            [.structGet (.varRef sv) f, .varRef x]) (.boolLit lit) "t"
          (.lt (.structGet (.varRef "c") "createdTimestamp") (.varRef "t"))) (.bool b)) ∧
      (∃ b, Eval.Yields td env
        (.optionMatch (.prim (.builtin .hashmapGet) []
            [.structGet (.varRef sv) f, .varRef x]) (.boolLit lit) "t"
          (.lt (.varRef "t") (.structGet (.varRef "c") "createdTimestamp"))) (.bool b)) ∧
      (∃ m : Int, Eval.Yields td env
        (.optionMatch (.prim (.builtin .hashmapGet) [] [.structGet (.varRef sv) f, .varRef x])
          (.structGet (.varRef "c") "createdTimestamp") "t"
          (.prim (.builtin .intMax) []
              [.varRef "t", .structGet (.varRef "c") "createdTimestamp"])) (.int m)) ∧
      (∃ m : Int, Eval.Yields td env
        (.optionMatch (.prim (.builtin .hashmapGet) [] [.structGet (.varRef sv) f, .varRef x])
          (.structGet (.varRef "c") "createdTimestamp") "t"
          (.prim (.builtin .intMin) []
              [.varRef "t", .structGet (.varRef "c") "createdTimestamp"])) (.int m)) := by
    intro env M sv x f k lit hM hk hcE hxE hsE
    rcases KeyValues.lookup?_int hSid hM hk with hn | ⟨t, ht⟩
    · have hg := Eval.Yields.hashmapGet hsE (.varRef hxE) hn
      exact ⟨⟨_, Eval.Yields.optionMatch_none hg .boolLit⟩, ⟨_, Eval.Yields.optionMatch_none hg .boolLit⟩,
        ⟨_, Eval.Yields.optionMatch_none hg (.structGet (.varRef hcE) hi)⟩,
        ⟨_, Eval.Yields.optionMatch_none hg (.structGet (.varRef hcE) hi)⟩⟩
    · have hg := Eval.Yields.hashmapGet hsE (.varRef hxE) ht
      have hcT : (Env.mk (("t", .int t) :: env.bindings) env.globals).lookup "c" = some c := by
        simpa [lgtm_env] using hcE
      refine ⟨?_, ?_, ⟨_, Eval.Yields.optionMatch_some hg
          (.max (n₁ := t) (.varRef (by simp [lgtm_env])) (.structGet (.varRef hcT) hi))⟩,
        ⟨_, Eval.Yields.optionMatch_some hg
          (.min (n₁ := t) (.varRef (by simp [lgtm_env])) (.structGet (.varRef hcT) hi))⟩⟩
      · obtain ⟨b, hb⟩ := Eval.Yields.exists_lt_int (td := td) (env := ⟨("t", .int t) :: env.bindings, env.globals⟩) (b := t) (r := .varRef "t") (.structGet (.varRef hcT) hi)
          (.varRef (by simp [lgtm_env]))
        exact ⟨b, Eval.Yields.optionMatch_some hg hb⟩
      · obtain ⟨b, hb⟩ := Eval.Yields.exists_lt_int (td := td) (env := ⟨("t", .int t) :: env.bindings, env.globals⟩) (a := t) (l := .varRef "t") (.varRef (by simp [lgtm_env]))
          (.structGet (.varRef hcT) hi)
        exact ⟨b, Eval.Yields.optionMatch_some hg hb⟩
  have hEty := fun q hq => (hE q hq).1
  have hLty := fun q hq => (hL q hq).1
  refine Eval.Yields.existsQ_let_ (w := .bool ?bP) ?hP ?_
  case hP => refine (hcmp _ E "s" "sid" "earliestReply" sid true hE hsidTy
    ?_ ?_ ?_).1.choose_spec <;>
    first | exact Eval.Yields.structGet (Eval.Yields.varRef (by yields_lookup)) (by rfl) | yields_lookup
  obtain ⟨R', hR'⟩ := KeyValues.erase?_of_comparable hRef (fun q hq => (hR q hq).1) hrefTy
  obtain ⟨L', hL'⟩ := KeyValues.erase?_of_comparable hSid hLty hsidTy
  refine Eval.Yields.existsQ_let_ (.structUpdate (.varRef (by yields_lookup))
    (.cons "seenRefs" (.hashmapPut (.structGet (.varRef (by yields_lookup)) rfl)
        (.structGet (.varRef (by yields_lookup)) hrefF) .boolLit hR')
      (.cons "latestCreated" (.hashmapPut (.structGet (.varRef (by yields_lookup)) rfl)
        (.varRef (by yields_lookup)) (vv := .int ?m) ?hm hL') .nil))) ?_
  case hm => refine (hcmp _ L "s" "sid" "latestCreated" sid true hL hsidTy
    ?_ ?_ ?_).2.2.1.choose_spec <;>
    first | exact Eval.Yields.structGet (Eval.Yields.varRef (by yields_lookup)) (by rfl) | yields_lookup
  generalize (Exists.choose _ : Int) = m
  have hR1 : ∀ q ∈ (ref, Value.bool true) :: R',
      q.1.HasType td (.struct "CommentRef") ∧ q.2.HasType td .bool :=
    KeyValues.put_typed hR hR' ⟨hrefTy, .bool true⟩
  have hL1 : ∀ q ∈ (sid, Value.int m) :: L',
      q.1.HasType td (.struct "ServerId") ∧ ∃ i : Int, q.2 = .int i :=
    KeyValues.put_typed hL hL' ⟨hsidTy, m, rfl⟩
  rcases Comment.parent_cases hd hc with hpF | ⟨pid, hpF⟩
  · refine Eval.Yields.existsQ_optionMatch_none (.structGet (.varRef (by yields_lookup)) hpF) ?_
    refine Eval.Yields.existsQ_ite (.varRef (by yields_lookup)) (fun _ => ?_)
      (fun _ => ⟨_, .optionNone, .inl rfl⟩)
    exact ⟨_, .optionSome (.varRef (by yields_lookup)), .inr ⟨_, _, _, rfl, hR1, hL1, hE⟩⟩
  have hpidTy := Comment.hasType_parent hd hc hpF
  refine Eval.Yields.existsQ_optionMatch_some (.structGet (.varRef (by yields_lookup)) hpF) ?_
  refine Eval.Yields.existsQ_let_ (w := .bool ?bR) ?hR ?_
  case hR => refine (hcmp _ ((sid, Value.int m) :: L') "s1" "pid" "latestCreated" pid true
    hL1 hpidTy ?_ ?_ ?_).2.1.choose_spec <;>
    first | exact Eval.Yields.structGet (Eval.Yields.varRef (by yields_lookup)) (by rfl) | yields_lookup
  obtain ⟨E', hE'⟩ := KeyValues.erase?_of_comparable hSid hEty hpidTy
  refine Eval.Yields.existsQ_ite (.boolAnd (.varRef (by yields_lookup))
    (fun _ => .varRef (by yields_lookup))) (fun _ => ?_) (fun _ => ⟨_, .optionNone, .inl rfl⟩)
  refine ⟨_, .optionSome (.structUpdate (.varRef (by yields_lookup))
    (.cons "earliestReply" (.hashmapPut (.structGet (.varRef (by yields_lookup)) rfl)
      (.varRef (by yields_lookup)) (vv := .int ?m') ?hm' hE') .nil)), .inr ⟨_, _, _, rfl, hR1, hL1, ?_⟩⟩
  case hm' => refine (hcmp _ E "s1" "pid" "earliestReply" pid true hE hpidTy
    ?_ ?_ ?_).2.2.2.choose_spec <;>
    first | exact Eval.Yields.structGet (Eval.Yields.varRef (by yields_lookup)) (by rfl) | yields_lookup
  exact KeyValues.put_typed hE hE' ⟨hpidTy, _, rfl⟩


theorem Value.hasType_tuple2 {td : TypeDecls} {a b : Value} {s t : Ty} (ha : a.HasType td s)
    (hb : b.HasType td t) : (Value.tuple [a, b]).HasType td (.tuple [s, t]) :=
  .tuple rfl (by
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl) <;> assumption)

namespace Eval.Yields

theorem existsQ_let_of_exists {td : TypeDecls} {env : Env} {x : String} {e body : Expression}
    {P Q : Value → Prop} (he : ∃ w, Yields td env e w ∧ P w)
    (h : ∀ w, P w → ∃ v, Yields td ⟨(x, w) :: env.bindings, env.globals⟩ body v ∧ Q v) :
    ∃ v, Yields td env (.let_ x e body) v ∧ Q v :=
  let ⟨w, hw, hp⟩ := he; existsQ_let_ hw (h w hp)

theorem existsQ_optionMatch_of_exists {td : TypeDecls} {env : Env} {scrut nbody : Expression}
    {x : String} {sbody : Expression} {Q : Value → Prop}
    (hscrut : ∃ o, Yields td env scrut (.option o))
    (hnone : ∃ v, Yields td env nbody v ∧ Q v)
    (hsome : ∀ w, ∃ v, Yields td ⟨(x, w) :: env.bindings, env.globals⟩ sbody v ∧ Q v) :
    ∃ v, Yields td env (.optionMatch scrut nbody x sbody) v ∧ Q v := by
  obtain ⟨o, ho⟩ := hscrut
  cases o with
  | none => exact existsQ_optionMatch_none ho hnone
  | some w => exact existsQ_optionMatch_some ho (hsome w)

end Eval.Yields

/-- `CommentBatch.isWellFormed` answers a `bool` on any list of comments. -/
theorem CommentBatch.isWellFormed.apply_exists {td : TypeDecls} {gs : Globals}
    (hDeclares : Model.Declares td gs) {comments : List Value}
    (hc : ∀ c ∈ comments, c.HasType td (.struct "Comment")) :
    ∃ b : Bool, CommentBatch.isWellFormed.Apply td gs [.list comments] (.bool b) := by
  have hd := hDeclares.toDeclaresTypes
  suffices h : ∃ v, Eval.Yields td (CommentBatch.isWellFormed.callEnv gs [.list comments])
      CommentBatch.isWellFormed.body v ∧ ∃ b : Bool, v = .bool b by
    obtain ⟨v, hv, b, rfl⟩ := h
    exact ⟨b, .EApply _ (.cons "comments" (.list hc) .nil) hv⟩
  refine Eval.Yields.existsQ_let_ (.structNew (.cons "seenRefs" .hashmapEmpty
    (.cons "latestCreated" .hashmapEmpty (.cons "earliestReply" .hashmapEmpty .nil)))) ?_
  refine Eval.Yields.existsQ_let_of_exists (P := CommentBatch.isWellFormed.ScanTy td)
    (Eval.Yields.exists_listFoldl (P := fun _ acc => CommentBatch.isWellFormed.ScanTy td acc)
      (.varRef (by yields_lookup)) (.optionSome (.varRef (by yields_lookup))) .lam
      (.inr ⟨[], [], [], rfl, by simp, by simp, by simp⟩)
      fun d acc x hx hP => ⟨.cons "acc" (hP.hasType hDeclares.batchScan) (.cons "c" (hc x hx) .nil),
        CommentBatch.isWellFormed.step_exists hd (hc x hx) hP⟩) ?_
  rintro w (rfl | ⟨R, L, E, rfl, hR, hL, hE⟩)
  · exact ⟨_, Eval.Yields.optionMatch_none (.varRef (by yields_lookup)) .boolLit, _, rfl⟩
  refine Eval.Yields.existsQ_optionMatch_some (.varRef (by yields_lookup)) ?_
  refine Eval.Yields.existsQ_optionMatch_of_exists ?_ ⟨_, .boolLit, _, rfl⟩
    fun _ => ⟨_, .boolLit, _, rfl⟩
  refine Eval.Yields.exists_listFindIndex
    (.hashmapToList (.structGet (.varRef (by yields_lookup)) rfl)) .lam ?_
  intro u hu
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hu
  obtain ⟨hk, j, hj⟩ := hE q hq
  refine ⟨.cons "p" (Value.hasType_tuple2 hk (hj ▸ .int j)) .nil, ?_⟩
  obtain ⟨o, ho⟩ := KeyValues.lookup?_of_comparable hd.rigidServerId.1 (fun q hq => (hL q hq).1) hk
  cases o with
  | none => exact ⟨_, .optionMatch_none (.hashmapGet (.structGet (.varRef (by yields_lookup)) rfl)
      (.tupleGet (.varRef (by yields_lookup)) rfl) ho) .boolLit⟩
  | some _ => exact ⟨_, .optionMatch_some (.hashmapGet (.structGet (.varRef (by yields_lookup)) rfl)
      (.tupleGet (.varRef (by yields_lookup)) rfl) ho) .boolLit⟩


/-- The predicate `checkFileCommentBatchesWellFormed` hands `allEntries` is typed as it says. -/
theorem CommentBootstrapState.checkFileCommentBatchesWellFormed.lam_infer {td : TypeDecls}
    {gs : Globals} (hDeclares : Model.Declares td gs) (hWellTyped : Globals.WellTyped td gs) :
    ∃ body, CommentBootstrapState.checkFileCommentBatchesWellFormed.body =
      .app (.varRef "CommentBootstrapState.allEntries") [.varRef "entries",
        .lam [("entry", .tuple [.struct "ModifiedFileRef", .list (.struct "Comment")])] body] ∧
      body.infer td ([("entry", .tuple [.struct "ModifiedFileRef", .list (.struct "Comment")])] ++
        CommentBootstrapState.checkFileCommentBatchesWellFormed.parameters ++ Globals.types gs) =
        some .bool := by
  have h := hWellTyped _ _ hDeclares.checkFileCommentBatchesWellFormed
  rw [FuncDecl.wellTyped_iff_infer_eq_some] at h
  refine ⟨_, rfl, ?_⟩
  simp only [CommentBootstrapState.checkFileCommentBatchesWellFormed, Expression.infer_app_eq_some,
    Expression.inferList_cons_eq_some, Expression.infer_lam_eq_some] at h
  obtain ⟨ps, hf, t1, ts, h1, ⟨t2, ts', ⟨r, hr, rfl⟩, h3, rfl⟩, rfl⟩ := h
  simp [Expression.infer_varRef, List.lookup, hDeclares.allEntries, CommentBootstrapState.allEntries,
    FuncDecl.ty] at hf
  obtain ⟨-, rfl, -⟩ := hf
  simpa [CommentBootstrapState.checkFileCommentBatchesWellFormed, List.append_assoc] using hr


/-- An entry of a map from files to comment lists, as `Map.toList` hands it out. -/
def CommentBootstrapState.EntryTy (td : TypeDecls) (x : Value) : Prop :=
  ∃ fr cs, x = .tuple [fr, .list cs] ∧ fr.HasType td (.struct "ModifiedFileRef") ∧
    ∀ c ∈ cs, c.HasType td (.struct "Comment")

theorem CommentBootstrapState.EntryTy.hasType {td : TypeDecls} {x : Value}
    (h : CommentBootstrapState.EntryTy td x) :
    x.HasType td (.tuple [.struct "ModifiedFileRef", .list (.struct "Comment")]) := by
  obtain ⟨fr, cs, rfl, hfr, hcs⟩ := h
  exact Value.hasType_tuple2 hfr (.list hcs)

/-- An entry the check accepted: its file is tracked and its batch is well formed. -/
def CommentBootstrapState.EntryGood (td : TypeDecls) (gs : Globals) (S : KeyValues) (x : Value) :
    Prop :=
  ∃ fr cs fs, x = .tuple [fr, .list cs] ∧ KeyValues.lookup? S fr = some (some fs) ∧
    CommentBatch.isWellFormed.Apply td gs [.list cs] (.bool true)

theorem CommentBootstrapState.checkFileCommentBatchesWellFormed.apply_exists {td : TypeDecls}
    {gs : Globals} (hDeclares : Model.Declares td gs) (hWellTyped : Globals.WellTyped td gs)
    {S : KeyValues} (hSk : ∀ q ∈ S, q.1.HasType td (.struct "ModifiedFileRef"))
    (hSv : ∀ q ∈ S, q.2.HasType td (.struct "ModifiedFileState")) {entries : List Value}
    (hent : ∀ x ∈ entries, CommentBootstrapState.EntryTy td x) :
    ∃ b : Bool, CommentBootstrapState.checkFileCommentBatchesWellFormed.Apply td gs
        [.hashmap S, .list entries] (.bool b) ∧
      (b = true → ∀ x ∈ entries, CommentBootstrapState.EntryGood td gs S x) := by
  have hd := hDeclares.toDeclaresTypes
  have hMFR := hd.comparableModifiedFileRef
  obtain ⟨lb, hbodyEq, hlb⟩ :=
    CommentBootstrapState.checkFileCommentBatchesWellFormed.lam_infer hDeclares hWellTyped
  simp only [CommentBootstrapState.checkFileCommentBatchesWellFormed, Expression.app.injEq,
    List.cons.injEq, Expression.lam.injEq, true_and, and_true] at hbodyEq
  have hargs : ArgsHaveType td CommentBootstrapState.checkFileCommentBatchesWellFormed.parameters
      [.hashmap S, .list entries] :=
    .cons "fileStates" (.hashmap hSk hSv) (.cons "entries" (.list fun x hx => (hent x hx).hasType) .nil)
  have hclo := Eval.hasType (Eval.ELam (td := td)
      (env := CommentBootstrapState.checkFileCommentBatchesWellFormed.callEnv gs
        [.hashmap S, .list entries])
      [("entry", .tuple [.struct "ModifiedFileRef", .list (.struct "Comment")])] lb)
    (Env.hasType_callEnv hWellTyped hargs)
    (Expression.infer_lam_eq_some.mpr ⟨_, by simpa [List.append_assoc, FuncDecl.callEnv, Globals.env, Env.extend] using hlb, rfl⟩)
  -- the predicate, at one entry
  have hp : ∀ x ∈ entries, ∃ b : Bool, Eval.Yields td (Env.extend
      ⟨(CommentBootstrapState.checkFileCommentBatchesWellFormed.callEnv gs
        [.hashmap S, .list entries]).bindings, gs⟩
      [("entry", .tuple [.struct "ModifiedFileRef", .list (.struct "Comment")])] [x]) lb (.bool b) ∧
      (b = true → CommentBootstrapState.EntryGood td gs S x) := by
    intro x hx
    obtain ⟨fr, cs, rfl, hfr, hcs⟩ := hent x hx
    rw [← hbodyEq]
    obtain ⟨o, ho⟩ := KeyValues.lookup?_of_comparable hMFR hSk hfr
    cases o with
    | none =>
      exact ⟨false, .optionMatch_none (.hashmapGet (.varRef (by yields_lookup))
        (.tupleGet (.varRef (by yields_lookup)) rfl) ho) .boolLit, by simp⟩
    | some fs =>
      obtain ⟨b, hb⟩ := CommentBatch.isWellFormed.apply_exists hDeclares hcs
      exact ⟨b, .optionMatch_some (.hashmapGet (.varRef (by yields_lookup))
          (.tupleGet (.varRef (by yields_lookup)) rfl) ho)
        (.app_global (by yields_lookup using hDeclares.isWellFormed) (by yields_lookup)
          (.cons (.tupleGet (.varRef (by yields_lookup)) rfl) .nil) hb),
        fun h => ⟨fr, cs, fs, rfl, ho, h ▸ hb⟩⟩
  have hAE : ∃ b : Bool, CommentBootstrapState.allEntries.Apply td gs
      [.list entries, (CommentBootstrapState.checkFileCommentBatchesWellFormed.callEnv gs
        [.hashmap S, .list entries]).closure
        [("entry", .tuple [.struct "ModifiedFileRef", .list (.struct "Comment")])] lb] (.bool b) ∧
      (b = true → ∀ x ∈ entries, CommentBootstrapState.EntryGood td gs S x) := by
    obtain ⟨v, hv, b, rfl, hb⟩ := Eval.Yields.exists_listFoldl
      (env := CommentBootstrapState.allEntries.callEnv gs [.list entries,
        (CommentBootstrapState.checkFileCommentBatchesWellFormed.callEnv gs
          [.hashmap S, .list entries]).closure
          [("entry", .tuple [.struct "ModifiedFileRef", .list (.struct "Comment")])] lb])
      (e := .varRef "xs") (i := .boolLit true)
      (f := .lam [("acc", .bool), ("x", .tuple [.struct "ModifiedFileRef", .list (.struct "Comment")])]
        (.boolAnd (.varRef "acc") (.app (.varRef "p") [.varRef "x"])))
      (P := fun d acc => ∃ b : Bool, acc = .bool b ∧
        (b = true → ∀ x ∈ d, CommentBootstrapState.EntryGood td gs S x))
      (.varRef (by yields_lookup)) .boolLit .lam ⟨true, rfl, by simp⟩ (by
        rintro d acc x hx ⟨b, rfl, hb⟩
        refine ⟨.cons "acc" (.bool b) (.cons "x" (hent x hx).hasType .nil), ?_⟩
        obtain ⟨b', hb', hgood⟩ := hp x hx
        cases b with
        | false =>
          exact ⟨_, Eval.EBoolAndFalse _ _ (Eval.Yields.varRef (by yields_lookup)), false, rfl,
            by simp⟩
        | true =>
          refine ⟨_, Eval.EBoolAndTrue _ _ (Eval.Yields.varRef (by yields_lookup))
            (Eval.Yields.app (.varRef (by yields_lookup)) (.cons (.varRef (by yields_lookup)) .nil)
              (.cons "entry" (hent x hx).hasType .nil) hb'), b', rfl, fun h y hy => ?_⟩
          rcases List.mem_append.mp hy with hy | hy
          · exact hb rfl y hy
          · obtain rfl := List.mem_singleton.mp hy
            exact hgood h)
    exact ⟨b, .EApply _ (.cons "xs" (.list fun x hx => (hent x hx).hasType)
      (.cons "p" (by simpa using hclo) .nil)) hv, hb⟩
  obtain ⟨b, hAE, hb⟩ := hAE
  subst hbodyEq
  exact ⟨b, .EApply _ hargs (Eval.Yields.app_global (by yields_lookup using hDeclares.allEntries)
    (by yields_lookup) (.cons (.varRef (by yields_lookup)) (.cons .lam .nil)) hAE), hb⟩


/-- A `CommentBootstrapState` value over its fields. -/
def CommentBootstrapState.value (T : List Value) (B C : KeyValues) : Value :=
  .struct "CommentBootstrapState" [("topLevelComments", .list T), ("baseComments", .hashmap B),
    ("currentComments", .hashmap C)]

/-- A map from files to lists of comments, as typing has it. -/
def CommentBootstrapState.FileMapTy (td : TypeDecls) (B : KeyValues) : Prop :=
  ∀ q ∈ B, q.1.HasType td (.struct "ModifiedFileRef") ∧
    ∃ cs, q.2 = .list cs ∧ ∀ c ∈ cs, c.HasType td (.struct "Comment")

theorem CommentBootstrapState.FileMapTy.hasType {td : TypeDecls} {B : KeyValues}
    (h : CommentBootstrapState.FileMapTy td B) :
    (Value.hashmap B).HasType td (.hashmap (.struct "ModifiedFileRef") (.list (.struct "Comment"))) :=
  .hashmap (fun q hq => (h q hq).1) fun q hq => by
    obtain ⟨cs, hcs, hall⟩ := (h q hq).2
    rw [hcs]; exact .list hall

theorem CommentBootstrapState.FileMapTy.entries {td : TypeDecls} {B : KeyValues}
    (h : CommentBootstrapState.FileMapTy td B) :
    ∀ x ∈ B.map (fun p => Value.tuple [p.1, p.2]), CommentBootstrapState.EntryTy td x := by
  intro x hx
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
  obtain ⟨hk, cs, hcs, hall⟩ := h q hq
  exact ⟨q.1, cs, by rw [← hcs], hk, hall⟩

theorem CommentBootstrapState.value_hasType {td : TypeDecls}
    (hCBS : td.ss.lookup "CommentBootstrapState" = some CommentBootstrapState)
    {T : List Value} {B C : KeyValues} (hT : ∀ c ∈ T, c.HasType td (.struct "Comment"))
    (hB : CommentBootstrapState.FileMapTy td B) (hC : CommentBootstrapState.FileMapTy td C) :
    (CommentBootstrapState.value T B C).HasType td (.struct "CommentBootstrapState") := by
  refine Value.hasType_struct_of_fields hCBS rfl fun p hp => ?_
  simp only [CommentBootstrapState, List.zip_cons_cons,
    List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact .list hT
  · exact hB.hasType
  · exact hC.hasType

/-- Adding a comment to the bucket of a file keeps the map typed. -/
theorem CommentBootstrapState.FileMapTy.put {td : TypeDecls} {B B' : KeyValues} {fr : Value}
    {cs : List Value} (hB : CommentBootstrapState.FileMapTy td B)
    (herase : KeyValues.erase? B fr = some B') (hfr : fr.HasType td (.struct "ModifiedFileRef"))
    (hcs : ∀ c ∈ cs, c.HasType td (.struct "Comment")) :
    CommentBootstrapState.FileMapTy td ((fr, .list cs) :: B') :=
  KeyValues.put_typed hB herase ⟨hfr, cs, rfl, hcs⟩

/-- The bucket a lookup finds in a typed map, with the comment in front: the new bucket. -/
theorem CommentBootstrapState.FileMapTy.bucket {td : TypeDecls} {B : KeyValues} {fr c : Value}
    (hd : Model.DeclaresTypes td) (hB : CommentBootstrapState.FileMapTy td B)
    (hfr : fr.HasType td (.struct "ModifiedFileRef")) (hc : c.HasType td (.struct "Comment")) :
    (KeyValues.lookup? B fr = some none) ∨
      ∃ cs, KeyValues.lookup? B fr = some (some (.list cs)) ∧
        ∀ c' ∈ c :: cs, c'.HasType td (.struct "Comment") := by
  obtain ⟨o, ho⟩ := KeyValues.lookup?_of_comparable hd.comparableModifiedFileRef
    (fun q hq => (hB q hq).1) hfr
  cases o with
  | none => exact .inl ho
  | some w =>
    obtain ⟨k', hmem⟩ := KeyValues.mem_of_lookup? ho
    obtain ⟨cs, hcs, hall⟩ := (hB _ hmem).2
    simp only at hcs
    subst hcs
    refine .inr ⟨cs, ho, fun c' hc' => ?_⟩
    rcases List.mem_cons.mp hc' with rfl | hc'
    · exact hc
    · exact hall c' hc'


/-- `groupComments` answers on typed groups and typed comments, with typed groups. -/
theorem addRemoteComments.groupComments.apply_exists {td : TypeDecls} {gs : Globals}
    (hDeclares : Model.Declares td gs) :
    ∀ (comments T : List Value) (B C : KeyValues), (∀ c ∈ T, c.HasType td (.struct "Comment")) →
      CommentBootstrapState.FileMapTy td B → CommentBootstrapState.FileMapTy td C →
      (∀ c ∈ comments, c.HasType td (.struct "Comment")) →
      ∃ T' B' C', addRemoteComments.groupComments.Apply td gs
          [CommentBootstrapState.value T B C, .list comments] (CommentBootstrapState.value T' B' C') ∧
        (∀ c ∈ T', c.HasType td (.struct "Comment")) ∧ CommentBootstrapState.FileMapTy td B' ∧
        CommentBootstrapState.FileMapTy td C'
  | [], T, B, C, hT, hB, hC, _ =>
    ⟨T, B, C, .EApply _ (.cons "bootstrapState0" (CommentBootstrapState.value_hasType
        hDeclares.commentBootstrapState hT hB hC) (.cons "comments" (.list (fun _ h => by simp at h)) .nil))
      (Eval.Yields.listMatch_nil (.varRef (by yields_lookup)) (.varRef (by yields_lookup))),
      hT, hB, hC⟩
  | c :: rest, T, B, C, hT, hB, hC, hcs => by
    have hd := hDeclares.toDeclaresTypes
    have hc := hcs c List.mem_cons_self
    have hrest := fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc')
    have hargs := ArgsHaveType.cons (td := td) (x := "bootstrapState0")
      (CommentBootstrapState.value_hasType hDeclares.commentBootstrapState hT hB hC)
      (.cons "comments" (.list hcs) .nil)
    obtain ⟨locv, hlocF, hlocTy⟩ := Comment.hasType_location hd hc
    rcases CommentLocation.eq_of_hasType hd.commentLocation hlocTy with rfl | ⟨l, rfl, hl⟩
    · obtain ⟨T', B', C', happ, hT', hB', hC'⟩ :=
        addRemoteComments.groupComments.apply_exists hDeclares rest (c :: T) B C
          (fun c' hc' => by
            rcases List.mem_cons.mp hc' with rfl | hc'
            · exact hc
            · exact hT c' hc') hB hC hrest
      exact ⟨T', B', C', .EApply _ hargs (Eval.Yields.listMatch_cons (.varRef (by yields_lookup))
        (.indMatch (.structGet (.varRef (by yields_lookup)) hlocF) rfl
          (.let_ (.structUpdate (.varRef (by yields_lookup))
              (.cons "topLevelComments" (.listCons (.varRef (by yields_lookup))
                (.structGet (.varRef (by yields_lookup)) rfl)) .nil))
            (.app_global (by yields_lookup using hDeclares.groupComments) (by yields_lookup)
              (.cons (.varRef (by yields_lookup)) (.cons (.varRef (by yields_lookup)) .nil))
              happ)))), hT', hB', hC'⟩
    · obtain ⟨fr, hfrF, hfrTy⟩ := Value.hasType_field hl hd.commentFileLocation
        (f := "fileRef") (t := .struct "ModifiedFileRef") rfl
      obtain ⟨ver, hverF, hverTy⟩ := Value.hasType_field hl hd.commentFileLocation
        (f := "version") (t := .ind "FileVersion") rfl
      rcases FileVersion.eq_of_hasType hd.fileVersion hverTy with rfl | rfl
      · obtain ⟨B1, hB1⟩ := KeyValues.erase?_of_comparable hd.comparableModifiedFileRef
          (fun q hq => (hB q hq).1) hfrTy
        rcases hB.bucket hd hfrTy hc with hn | ⟨cs, hs, hcs'⟩
        · obtain ⟨T', B', C', happ, hT', hB', hC'⟩ :=
            addRemoteComments.groupComments.apply_exists hDeclares rest T _ C hT
              (hB.put hB1 hfrTy (cs := [c]) (by simpa using hc)) hC hrest
          exact ⟨T', B', C', .EApply _ hargs (Eval.Yields.listMatch_cons (.varRef (by yields_lookup))
            (.indMatch (.structGet (.varRef (by yields_lookup)) hlocF) rfl
              (.indMatch (.structGet (.varRef (by yields_lookup)) hverF) rfl
                (.let_ (.optionMatch_none (.hashmapGet (.structGet (.varRef (by yields_lookup)) rfl)
                    (.structGet (.varRef (by yields_lookup)) hfrF) hn)
                    (.listCons (.varRef (by yields_lookup)) .listNil))
                  (.let_ (.structUpdate (.varRef (by yields_lookup))
                      (.cons "baseComments" (.hashmapPut (.structGet (.varRef (by yields_lookup)) rfl)
                        (.structGet (.varRef (by yields_lookup)) hfrF) (.varRef (by yields_lookup))
                        hB1) .nil))
                    (.app_global (by yields_lookup using hDeclares.groupComments) (by yields_lookup)
                      (.cons (.varRef (by yields_lookup)) (.cons (.varRef (by yields_lookup)) .nil))
                      happ)))))), hT', hB', hC'⟩
        · obtain ⟨T', B', C', happ, hT', hB', hC'⟩ :=
            addRemoteComments.groupComments.apply_exists hDeclares rest T _ C hT
              (hB.put hB1 hfrTy hcs') hC hrest
          exact ⟨T', B', C', .EApply _ hargs (Eval.Yields.listMatch_cons (.varRef (by yields_lookup))
            (.indMatch (.structGet (.varRef (by yields_lookup)) hlocF) rfl
              (.indMatch (.structGet (.varRef (by yields_lookup)) hverF) rfl
                (.let_ (.optionMatch_some (.hashmapGet (.structGet (.varRef (by yields_lookup)) rfl)
                    (.structGet (.varRef (by yields_lookup)) hfrF) hs)
                    (.listCons (.varRef (by yields_lookup)) (.varRef (by yields_lookup))))
                  (.let_ (.structUpdate (.varRef (by yields_lookup))
                      (.cons "baseComments" (.hashmapPut (.structGet (.varRef (by yields_lookup)) rfl)
                        (.structGet (.varRef (by yields_lookup)) hfrF) (.varRef (by yields_lookup))
                        hB1) .nil))
                    (.app_global (by yields_lookup using hDeclares.groupComments) (by yields_lookup)
                      (.cons (.varRef (by yields_lookup)) (.cons (.varRef (by yields_lookup)) .nil))
                      happ)))))), hT', hB', hC'⟩
      · obtain ⟨C1, hC1⟩ := KeyValues.erase?_of_comparable hd.comparableModifiedFileRef
          (fun q hq => (hC q hq).1) hfrTy
        rcases hC.bucket hd hfrTy hc with hn | ⟨cs, hs, hcs'⟩
        · obtain ⟨T', B', C', happ, hT', hB', hC'⟩ :=
            addRemoteComments.groupComments.apply_exists hDeclares rest T B _ hT hB
              (hC.put hC1 hfrTy (cs := [c]) (by simpa using hc)) hrest
          exact ⟨T', B', C', .EApply _ hargs (Eval.Yields.listMatch_cons (.varRef (by yields_lookup))
            (.indMatch (.structGet (.varRef (by yields_lookup)) hlocF) rfl
              (.indMatch (.structGet (.varRef (by yields_lookup)) hverF) rfl
                (.let_ (.optionMatch_none (.hashmapGet (.structGet (.varRef (by yields_lookup)) rfl)
                    (.structGet (.varRef (by yields_lookup)) hfrF) hn)
                    (.listCons (.varRef (by yields_lookup)) .listNil))
                  (.let_ (.structUpdate (.varRef (by yields_lookup))
                      (.cons "currentComments" (.hashmapPut (.structGet (.varRef (by yields_lookup)) rfl)
                        (.structGet (.varRef (by yields_lookup)) hfrF) (.varRef (by yields_lookup))
                        hC1) .nil))
                    (.app_global (by yields_lookup using hDeclares.groupComments) (by yields_lookup)
                      (.cons (.varRef (by yields_lookup)) (.cons (.varRef (by yields_lookup)) .nil))
                      happ)))))), hT', hB', hC'⟩
        · obtain ⟨T', B', C', happ, hT', hB', hC'⟩ :=
            addRemoteComments.groupComments.apply_exists hDeclares rest T B _ hT hB
              (hC.put hC1 hfrTy hcs') hrest
          exact ⟨T', B', C', .EApply _ hargs (Eval.Yields.listMatch_cons (.varRef (by yields_lookup))
            (.indMatch (.structGet (.varRef (by yields_lookup)) hlocF) rfl
              (.indMatch (.structGet (.varRef (by yields_lookup)) hverF) rfl
                (.let_ (.optionMatch_some (.hashmapGet (.structGet (.varRef (by yields_lookup)) rfl)
                    (.structGet (.varRef (by yields_lookup)) hfrF) hs)
                    (.listCons (.varRef (by yields_lookup)) (.varRef (by yields_lookup))))
                  (.let_ (.structUpdate (.varRef (by yields_lookup))
                      (.cons "currentComments" (.hashmapPut (.structGet (.varRef (by yields_lookup)) rfl)
                        (.structGet (.varRef (by yields_lookup)) hfrF) (.varRef (by yields_lookup))
                        hC1) .nil))
                    (.app_global (by yields_lookup using hDeclares.groupComments) (by yields_lookup)
                      (.cons (.varRef (by yields_lookup)) (.cons (.varRef (by yields_lookup)) .nil))
                      happ)))))), hT', hB', hC'⟩


/-- `CommentThreads.empty` answers with the pool with no nodes, server ids or roots. -/
theorem CommentThreads.empty.apply_eval {td : TypeDecls} {gs : Globals} :
    CommentThreads.empty.Apply td gs [] (threadsValue [] [] []) :=
  .EApply _ .nil (Eval.Yields.structNew (.cons "commentTreeNodes" .hashmapEmpty
    (.cons "serverCommentIds" .hashmapEmpty (.cons "locationRoots" .hashmapEmpty .nil))))

theorem CommentThreads.empty.apply_exists {td : TypeDecls} {gs : Globals} :
    ∃ v, CommentThreads.empty.Apply td gs [] v :=
  ⟨_, CommentThreads.empty.apply_eval⟩

/-- The empty pool has no nodes. -/
theorem CommentThreads.node?_empty {ref : Value} :
    CommentThreads.node? (threadsValue [] [] []) ref = none := by
  simp [CommentThreads.node?, Value.lookupField?, threadsValue, Value.field?, KeyValues.lookup?]

/-- The empty pool is well formed. -/
theorem CommentThreads.wellFormed_empty {td : TypeDecls} (hd : Model.DeclaresTypes td) :
    CommentThreads.WellFormed td (threadsValue [] [] []) := by
  refine ⟨threadsValue_hasType hd (.hashmap (by simp) (by simp)) (.hashmap (by simp) (by simp))
    (.hashmap (by simp) (by simp)), fun _ _ h => ?_, fun _ _ _ _ h _ _ => ?_,
    ⟨fun a => ⟨a, fun b hb => ?_⟩⟩, fun _ _ _ h _ => ?_,
    fun _ _ _ _ _ _ _ h _ _ _ _ _ => ?_, fun kvs h => ?_, fun _ _ h => ?_⟩
  all_goals first
    | (rw [CommentThreads.node?_empty] at h; cases h)
    | skip
  · obtain ⟨_, _, _, h, -⟩ := hb
    rw [CommentThreads.node?_empty] at h
    cases h
  · obtain rfl : kvs = [] := by simpa [threadsValue, Value.field?, List.lookup_cons] using h.symm
    simp [KeyValues.listItems]
  · simp [CommentThreads.serverRef?, Value.lookupField?, threadsValue, Value.field?,
      List.lookup_cons, KeyValues.lookup?] at h

/-- The empty pool records no roots. -/
theorem CommentThreads.rootsRegistered_empty :
    CommentThreads.RootsRegistered (threadsValue [] [] []) := by
  intro kvs h r hr
  obtain rfl : kvs = [] := by simpa [threadsValue, Value.field?, List.lookup_cons] using h.symm
  simp [KeyValues.listItems] at hr

/-- A file state with no selection and empty pools: what `resetFileState` answers with. -/
def ModifiedFileState.Reset (fs : Value) : Prop :=
  fs.field? "selectedComment" = some (.option none) ∧
    fs.field? "baseThreads" = some (threadsValue [] [] []) ∧
    fs.field? "currentThreads" = some (threadsValue [] [] [])

/-- A file state with no selection and well-formed pools covered by `cm`. -/
def ModifiedFileState.Good (td : TypeDecls) (cm fs : Value) : Prop :=
  fs.field? "selectedComment" = some (.option none) ∧
    ∀ t, fs.field? "baseThreads" = some t ∨ fs.field? "currentThreads" = some t →
      CommentThreads.WellFormed td t ∧ CommentThreads.NodesCovered cm t ∧
        CommentThreads.RootsRegistered t

theorem ModifiedFileState.Reset.good {td : TypeDecls} {cm fs : Value} (hd : Model.DeclaresTypes td)
    (h : ModifiedFileState.Reset fs) : ModifiedFileState.Good td cm fs := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun t ht => ?_⟩
  obtain rfl : t = threadsValue [] [] [] := by
    rcases ht with ht | ht
    · exact Option.some.inj (ht.symm.trans h2)
    · exact Option.some.inj (ht.symm.trans h3)
  exact ⟨CommentThreads.wellFormed_empty hd,
    fun _ _ h => (by rw [CommentThreads.node?_empty] at h; cases h),
    CommentThreads.rootsRegistered_empty⟩

theorem ModifiedFileState.resetFileState.apply_exists {td : TypeDecls} {gs : Globals}
    (hDeclares : Model.Declares td gs) {fs : Value}
    (hfs : fs.HasType td (.struct "ModifiedFileState")) :
    ∃ v, ModifiedFileState.resetFileState.Apply td gs [fs] v ∧ ModifiedFileState.Reset v := by
  have hd := hDeclares.toDeclaresTypes
  obtain ⟨r, hrF, -⟩ := Value.hasType_field hfs hd.modifiedFileState
    (f := "ref") (t := .struct "ModifiedFileRef") rfl
  obtain ⟨fr, hfrF, -⟩ := Value.hasType_field hfs hd.modifiedFileState
    (f := "fileRef") (t := .struct "FileRef") rfl
  have he := CommentThreads.empty.apply_eval (td := td) (gs := gs)
  refine ⟨_, .EApply _ (.cons "fileState" hfs .nil) (Eval.Yields.structNew
    (.cons "ref" (.structGet (.varRef (by yields_lookup)) hrF)
      (.cons "fileRef" (.structGet (.varRef (by yields_lookup)) hfrF)
        (.cons "selectedComment" .optionNone
          (.cons "baseThreads" (.app_global (by yields_lookup using hDeclares.empty) (by yields_lookup)
              .nil he)
            (.cons "currentThreads" (.app_global (by yields_lookup using hDeclares.empty)
              (by yields_lookup) .nil he) .nil)))))), ?_⟩
  simp [ModifiedFileState.Reset, Value.field?, List.lookup]

/-- `resetCommentState` answers on a file manager, with a state over the same files. -/
theorem ModifiedFileManager.resetCommentState.apply_exists {td : TypeDecls} {gs : Globals}
    (hDeclares : Model.Declares td gs) {fm : Value}
    (hfm : fm.HasType td (.struct "ModifiedFileManager")) :
    ∃ fm' kvs kvs', ModifiedFileManager.resetCommentState.Apply td gs [fm] fm' ∧
      fm.field? "state" = some (.hashmap kvs) ∧ fm'.field? "state" = some (.hashmap kvs') ∧
      kvs.map Prod.fst = kvs'.map Prod.fst ∧ ∀ q ∈ kvs', ModifiedFileState.Reset q.2 := by
  have hd := hDeclares.toDeclaresTypes
  obtain ⟨m, hmF, hmTy⟩ := Value.hasType_field hfm hd.modifiedFileManager
    (f := "state") (t := .hashmap (.struct "ModifiedFileRef") (.struct "ModifiedFileState")) rfl
  obtain ⟨kvs, rfl⟩ := Value.eq_hashmap_of_hasType hmTy
  obtain ⟨mf, hmfF, -⟩ := Value.hasType_field hfm hd.modifiedFileManager
    (f := "modifiedFiles") (t := .list (.struct "ModifiedFileRef")) rfl
  have hkv : (∀ p ∈ kvs, p.1.HasType td (.struct "ModifiedFileRef")) ∧
      ∀ p ∈ kvs, p.2.HasType td (.struct "ModifiedFileState") := by
    cases hmTy with
    | hashmap hk hv => exact ⟨hk, hv⟩
  obtain ⟨kvs', hmap, hkeys, hreset⟩ := Eval.Yields.exists_hashmapMap
    (Q := ModifiedFileState.Reset)
    (env := ModifiedFileManager.resetCommentState.callEnv gs [fm])
    (m := .structGet (.varRef "fileState") "state")
    (f := .lam [("_r", .struct "ModifiedFileRef"), ("s", .struct "ModifiedFileState")]
      (.app (.varRef "ModifiedFileState.resetFileState") [.varRef "s"]))
    (.structGet (.varRef (by yields_lookup)) hmF) .lam fun p hp => by
      obtain ⟨w, hw, hR⟩ := ModifiedFileState.resetFileState.apply_exists hDeclares (hkv.2 p hp)
      exact ⟨.cons "_r" (hkv.1 p hp) (.cons "s" (hkv.2 p hp) .nil), w,
        .app_global (by yields_lookup using hDeclares.resetFileState) (by yields_lookup)
          (.cons (.varRef (by yields_lookup)) .nil) hw, hR⟩
  exact ⟨_, kvs, kvs', .EApply _ (.cons "fileState" hfm .nil) (Eval.Yields.let_ hmap
    (.structNew (.cons "modifiedFiles" (.structGet (.varRef (by yields_lookup)) hmfF)
      (.cons "state" (.varRef (by yields_lookup)) .nil)))), hmF, rfl, hkeys, hreset⟩


/-- `applyBaseThreads` answers when every entry names a tracked file and carries an accepted batch;
it keeps the tracked files. -/
theorem FileThreadsBootstrapState.applyBaseThreads.apply_exists {td : TypeDecls} {gs : Globals}
    (hDeclares : Model.Declares td gs) (P : Value → Prop) :
    ∀ (entries : List Value) (S : KeyValues),
      (∀ q ∈ S, q.1.HasType td (.struct "ModifiedFileRef")) →
      (∀ q ∈ S, q.2.HasType td (.struct "ModifiedFileState")) →
      (∀ x ∈ entries, ∃ fr cs fs, x = .tuple [fr, .list cs] ∧
        fr.HasType td (.struct "ModifiedFileRef") ∧ KeyValues.lookup? S fr = some (some fs) ∧
        CommentBatch.WellFormed td cs) →
      (∀ q ∈ S, P q.2) →
      (∀ fr cs mfvs threads, Value.tuple [fr, .list cs] ∈ entries →
        P (.struct "ModifiedFileState" mfvs) → CommentThreads.AssembledFrom td cs threads →
        P (.struct "ModifiedFileState" (FieldValues.update mfvs
          [("selectedComment", .option none), ("baseThreads", threads)]))) →
      ∃ S', FileThreadsBootstrapState.applyBaseThreads.Apply td gs
          [.struct "FileThreadsBootstrapState" [("state", .hashmap S)], .list entries]
          (.struct "FileThreadsBootstrapState" [("state", .hashmap S')]) ∧
        (∀ q ∈ S', q.1.HasType td (.struct "ModifiedFileRef")) ∧
        (∀ q ∈ S', q.2.HasType td (.struct "ModifiedFileState")) ∧
        (∀ k fs, k.HasType td (.struct "ModifiedFileRef") →
          KeyValues.lookup? S k = some (some fs) → ∃ fs', KeyValues.lookup? S' k = some (some fs')) ∧
        (∀ q ∈ S', P q.2)
  | entries, S, hSk, hSv, hent, hSP, hstep => by
    have hd := hDeclares.toDeclaresTypes
    have hMFR := hd.comparableModifiedFileRef
    have hbsTy : (Value.struct "FileThreadsBootstrapState" [("state", .hashmap S)]).HasType td
        (.struct "FileThreadsBootstrapState") :=
      Value.hasType_struct_of_fields hDeclares.fileThreadsBootstrapState rfl fun p hp => by
        simp only [FileThreadsBootstrapState, List.zip_cons_cons, List.zip_nil_right,
          List.mem_singleton] at hp
        subst hp
        exact .hashmap hSk hSv
    have hentTy : ∀ x ∈ entries, x.HasType td
        (.tuple [.struct "ModifiedFileRef", .list (.struct "Comment")]) := by
      intro x hx
      obtain ⟨fr, cs, fs, rfl, hfr, -, hcs⟩ := hent x hx
      exact Value.hasType_tuple2 hfr (.list hcs.hasType)
    have hargs := ArgsHaveType.cons (td := td) (x := "bootstrapState0") hbsTy
      (.cons "entries" (.list hentTy) .nil)
    match entries, hent, hargs, hstep with
    | [], _, hargs, _ =>
      exact ⟨S, .EApply _ hargs (Eval.Yields.listMatch_nil (.varRef (by yields_lookup))
        (.varRef (by yields_lookup))), hSk, hSv, fun _ fs _ h => ⟨fs, h⟩, hSP⟩
    | x :: rest, hent, hargs, hstep =>
      obtain ⟨fr, cs, fs, rfl, hfr, hlk, hBatch⟩ := hent _ List.mem_cons_self
      obtain ⟨k', hmem⟩ := KeyValues.mem_of_lookup? hlk
      have hfs := hSv _ hmem
      obtain ⟨mfvs, rfl⟩ := Value.eq_struct_of_hasType hfs
      obtain ⟨threads, hassemble, hassembled⟩ := assembleCommentTrees.apply_exists hDeclares hBatch
      obtain ⟨S1, hS1⟩ := KeyValues.erase?_of_comparable hMFR hSk hfr
      have hfs' : (Value.struct "ModifiedFileState" (FieldValues.update mfvs
          [("selectedComment", .option none), ("baseThreads", threads)])).HasType td
          (.struct "ModifiedFileState") :=
        Value.hasType_struct_update hd.modifiedFileState hfs fun f t w hft hw => by
          by_cases h1 : f = "selectedComment"
          · subst h1
            obtain rfl : t = .option (.struct "SelectedComment") := by
              simpa [ModifiedFileState, List.lookup] using hft.symm
            obtain rfl : w = .option none := by simpa [List.lookup] using hw.symm
            exact .optionNone
          · by_cases h2 : f = "baseThreads"
            · subst h2
              obtain rfl : t = .struct "CommentThreads" := by
                simpa [ModifiedFileState, List.lookup] using hft.symm
              obtain rfl : w = threads := by simpa [List.lookup] using hw.symm
              exact hassembled.wellFormed.hasType
            · have h1' : (f == "selectedComment") = false := by simpa using h1
              have h2' : (f == "baseThreads") = false := by simpa using h2
              simp [List.lookup, h1', h2'] at hw
      have hSk' := KeyValues.put_typed hSk hS1 (P := fun q => q.1.HasType td (.struct "ModifiedFileRef"))
        (v := Value.struct "ModifiedFileState" (FieldValues.update mfvs
          [("selectedComment", .option none), ("baseThreads", threads)])) hfr
      have hSv' := KeyValues.put_typed hSv hS1 (P := fun q => q.2.HasType td (.struct "ModifiedFileState"))
        (k := fr) hfs'
      have hkeep : ∀ k fs, k.HasType td (.struct "ModifiedFileRef") →
          KeyValues.lookup? S k = some (some fs) → ∃ fs', KeyValues.lookup? ((fr,
            Value.struct "ModifiedFileState" (FieldValues.update mfvs
              [("selectedComment", .option none), ("baseThreads", threads)])) :: S1) k = some (some fs') :=
        fun k fs hk hl => KeyValues.lookup?_put_of_lookup? hMFR hSk hk hfr hS1 hl
      have hSP' := KeyValues.put_typed hSP hS1 (P := fun q => P q.2) (k := fr)
        (hstep fr cs mfvs threads List.mem_cons_self (hSP _ hmem) hassembled)
      obtain ⟨S', happ, hSk'', hSv'', hkeep', hSP''⟩ :=
        FileThreadsBootstrapState.applyBaseThreads.apply_exists hDeclares P rest _ hSk' hSv' (by
          intro y hy
          obtain ⟨fr', cs', fs', rfl, hfr', hlk', hB'⟩ := hent y (List.mem_cons_of_mem _ hy)
          obtain ⟨fs'', h⟩ := hkeep fr' fs' hfr' hlk'
          exact ⟨fr', cs', fs'', rfl, hfr', h, hB'⟩) hSP'
          (fun fr' cs' mfvs' th' hm => hstep fr' cs' mfvs' th' (List.mem_cons_of_mem _ hm))
      refine ⟨S', .EApply _ hargs (Eval.Yields.listMatch_cons (.varRef (by yields_lookup))
        (.let_ (.tupleGet (.varRef (by yields_lookup)) rfl)
          (.let_ (.tupleGet (.varRef (by yields_lookup)) rfl)
            (.let_ (.optionMatch_some (.hashmapGet (.structGet (.varRef (by yields_lookup)) rfl)
                (.varRef (by yields_lookup)) hlk) (.varRef (by yields_lookup)))
              (.let_ (.app_global (by yields_lookup using hDeclares.assembleCommentTrees)
                  (by yields_lookup) (.cons (.varRef (by yields_lookup)) .nil) hassemble)
                (.let_ (.structUpdate (.varRef (by yields_lookup))
                    (.cons "selectedComment" .optionNone
                      (.cons "baseThreads" (.varRef (by yields_lookup)) .nil)))
                  (.let_ (.structUpdate (.varRef (by yields_lookup))
                      (.cons "state" (.hashmapPut (.structGet (.varRef (by yields_lookup)) rfl)
                        (.varRef (by yields_lookup)) (.varRef (by yields_lookup)) hS1) .nil))
                    (.app_global (by yields_lookup using hDeclares.applyBaseThreads) (by yields_lookup)
                      (.cons (.varRef (by yields_lookup)) (.cons (.varRef (by yields_lookup)) .nil))
                      happ)))))))), hSk'', hSv'', fun k fs hk hl => ?_, hSP''⟩
      obtain ⟨fs', h⟩ := hkeep k fs hk hl
      exact hkeep' k fs' hk h

/-- `applyCurrentThreads` answers when every entry names a tracked file and carries an accepted batch;
it keeps the tracked files. -/
theorem FileThreadsBootstrapState.applyCurrentThreads.apply_exists {td : TypeDecls} {gs : Globals}
    (hDeclares : Model.Declares td gs) (P : Value → Prop) :
    ∀ (entries : List Value) (S : KeyValues),
      (∀ q ∈ S, q.1.HasType td (.struct "ModifiedFileRef")) →
      (∀ q ∈ S, q.2.HasType td (.struct "ModifiedFileState")) →
      (∀ x ∈ entries, ∃ fr cs fs, x = .tuple [fr, .list cs] ∧
        fr.HasType td (.struct "ModifiedFileRef") ∧ KeyValues.lookup? S fr = some (some fs) ∧
        CommentBatch.WellFormed td cs) →
      (∀ q ∈ S, P q.2) →
      (∀ fr cs mfvs threads, Value.tuple [fr, .list cs] ∈ entries →
        P (.struct "ModifiedFileState" mfvs) → CommentThreads.AssembledFrom td cs threads →
        P (.struct "ModifiedFileState" (FieldValues.update mfvs
          [("selectedComment", .option none), ("currentThreads", threads)]))) →
      ∃ S', FileThreadsBootstrapState.applyCurrentThreads.Apply td gs
          [.struct "FileThreadsBootstrapState" [("state", .hashmap S)], .list entries]
          (.struct "FileThreadsBootstrapState" [("state", .hashmap S')]) ∧
        (∀ q ∈ S', q.1.HasType td (.struct "ModifiedFileRef")) ∧
        (∀ q ∈ S', q.2.HasType td (.struct "ModifiedFileState")) ∧
        (∀ k fs, k.HasType td (.struct "ModifiedFileRef") →
          KeyValues.lookup? S k = some (some fs) → ∃ fs', KeyValues.lookup? S' k = some (some fs')) ∧
        (∀ q ∈ S', P q.2)
  | entries, S, hSk, hSv, hent, hSP, hstep => by
    have hd := hDeclares.toDeclaresTypes
    have hMFR := hd.comparableModifiedFileRef
    have hbsTy : (Value.struct "FileThreadsBootstrapState" [("state", .hashmap S)]).HasType td
        (.struct "FileThreadsBootstrapState") :=
      Value.hasType_struct_of_fields hDeclares.fileThreadsBootstrapState rfl fun p hp => by
        simp only [FileThreadsBootstrapState, List.zip_cons_cons, List.zip_nil_right,
          List.mem_singleton] at hp
        subst hp
        exact .hashmap hSk hSv
    have hentTy : ∀ x ∈ entries, x.HasType td
        (.tuple [.struct "ModifiedFileRef", .list (.struct "Comment")]) := by
      intro x hx
      obtain ⟨fr, cs, fs, rfl, hfr, -, hcs⟩ := hent x hx
      exact Value.hasType_tuple2 hfr (.list hcs.hasType)
    have hargs := ArgsHaveType.cons (td := td) (x := "bootstrapState0") hbsTy
      (.cons "entries" (.list hentTy) .nil)
    match entries, hent, hargs, hstep with
    | [], _, hargs, _ =>
      exact ⟨S, .EApply _ hargs (Eval.Yields.listMatch_nil (.varRef (by yields_lookup))
        (.varRef (by yields_lookup))), hSk, hSv, fun _ fs _ h => ⟨fs, h⟩, hSP⟩
    | x :: rest, hent, hargs, hstep =>
      obtain ⟨fr, cs, fs, rfl, hfr, hlk, hBatch⟩ := hent _ List.mem_cons_self
      obtain ⟨k', hmem⟩ := KeyValues.mem_of_lookup? hlk
      have hfs := hSv _ hmem
      obtain ⟨mfvs, rfl⟩ := Value.eq_struct_of_hasType hfs
      obtain ⟨threads, hassemble, hassembled⟩ := assembleCommentTrees.apply_exists hDeclares hBatch
      obtain ⟨S1, hS1⟩ := KeyValues.erase?_of_comparable hMFR hSk hfr
      have hfs' : (Value.struct "ModifiedFileState" (FieldValues.update mfvs
          [("selectedComment", .option none), ("currentThreads", threads)])).HasType td
          (.struct "ModifiedFileState") :=
        Value.hasType_struct_update hd.modifiedFileState hfs fun f t w hft hw => by
          by_cases h1 : f = "selectedComment"
          · subst h1
            obtain rfl : t = .option (.struct "SelectedComment") := by
              simpa [ModifiedFileState, List.lookup] using hft.symm
            obtain rfl : w = .option none := by simpa [List.lookup] using hw.symm
            exact .optionNone
          · by_cases h2 : f = "currentThreads"
            · subst h2
              obtain rfl : t = .struct "CommentThreads" := by
                simpa [ModifiedFileState, List.lookup] using hft.symm
              obtain rfl : w = threads := by simpa [List.lookup] using hw.symm
              exact hassembled.wellFormed.hasType
            · have h1' : (f == "selectedComment") = false := by simpa using h1
              have h2' : (f == "currentThreads") = false := by simpa using h2
              simp [List.lookup, h1', h2'] at hw
      have hSk' := KeyValues.put_typed hSk hS1 (P := fun q => q.1.HasType td (.struct "ModifiedFileRef"))
        (v := Value.struct "ModifiedFileState" (FieldValues.update mfvs
          [("selectedComment", .option none), ("currentThreads", threads)])) hfr
      have hSv' := KeyValues.put_typed hSv hS1 (P := fun q => q.2.HasType td (.struct "ModifiedFileState"))
        (k := fr) hfs'
      have hkeep : ∀ k fs, k.HasType td (.struct "ModifiedFileRef") →
          KeyValues.lookup? S k = some (some fs) → ∃ fs', KeyValues.lookup? ((fr,
            Value.struct "ModifiedFileState" (FieldValues.update mfvs
              [("selectedComment", .option none), ("currentThreads", threads)])) :: S1) k = some (some fs') :=
        fun k fs hk hl => KeyValues.lookup?_put_of_lookup? hMFR hSk hk hfr hS1 hl
      have hSP' := KeyValues.put_typed hSP hS1 (P := fun q => P q.2) (k := fr)
        (hstep fr cs mfvs threads List.mem_cons_self (hSP _ hmem) hassembled)
      obtain ⟨S', happ, hSk'', hSv'', hkeep', hSP''⟩ :=
        FileThreadsBootstrapState.applyCurrentThreads.apply_exists hDeclares P rest _ hSk' hSv' (by
          intro y hy
          obtain ⟨fr', cs', fs', rfl, hfr', hlk', hB'⟩ := hent y (List.mem_cons_of_mem _ hy)
          obtain ⟨fs'', h⟩ := hkeep fr' fs' hfr' hlk'
          exact ⟨fr', cs', fs'', rfl, hfr', h, hB'⟩) hSP'
          (fun fr' cs' mfvs' th' hm => hstep fr' cs' mfvs' th' (List.mem_cons_of_mem _ hm))
      refine ⟨S', .EApply _ hargs (Eval.Yields.listMatch_cons (.varRef (by yields_lookup))
        (.let_ (.tupleGet (.varRef (by yields_lookup)) rfl)
          (.let_ (.tupleGet (.varRef (by yields_lookup)) rfl)
            (.let_ (.optionMatch_some (.hashmapGet (.structGet (.varRef (by yields_lookup)) rfl)
                (.varRef (by yields_lookup)) hlk) (.varRef (by yields_lookup)))
              (.let_ (.app_global (by yields_lookup using hDeclares.assembleCommentTrees)
                  (by yields_lookup) (.cons (.varRef (by yields_lookup)) .nil) hassemble)
                (.let_ (.structUpdate (.varRef (by yields_lookup))
                    (.cons "selectedComment" .optionNone
                      (.cons "currentThreads" (.varRef (by yields_lookup)) .nil)))
                  (.let_ (.structUpdate (.varRef (by yields_lookup))
                      (.cons "state" (.hashmapPut (.structGet (.varRef (by yields_lookup)) rfl)
                        (.varRef (by yields_lookup)) (.varRef (by yields_lookup)) hS1) .nil))
                    (.app_global (by yields_lookup using hDeclares.applyCurrentThreads) (by yields_lookup)
                      (.cons (.varRef (by yields_lookup)) (.cons (.varRef (by yields_lookup)) .nil))
                      happ)))))))), hSk'', hSv'', fun k fs hk hl => ?_, hSP''⟩
      obtain ⟨fs', h⟩ := hkeep k fs hk hl
      exact hkeep' k fs' hk h


/-- A flat mapping has a value when every call answers a list, each of whose elements satisfies
`Q`. -/
theorem Eval.Yields.exists_listFlatMap {td : TypeDecls} {env : Env} {e f : Expression}
    {vs : List Value} {cb : Bindings} {cg : Globals} {ps : Context} {body : Expression}
    {Q : Value → Prop}
    (he : Yields td env e (.list vs)) (hf : Yields td env f (.closure cb cg ps body))
    (hall : ∀ u ∈ vs, ArgsHaveType td ps [u] ∧
      ∃ ws, Yields td (Env.extend ⟨cb, cg⟩ ps [u]) body (.list ws) ∧ ∀ w ∈ ws, Q w) :
    ∃ ws, Yields td env (.prim (.builtin .listFlatMap) [] [e, f]) (.list ws) ∧ ∀ w ∈ ws, Q w := by
  have aux : ∀ us : List Value, (∀ u ∈ us, u ∈ vs) → ∃ wss : List (List Value),
      us.length = wss.length ∧
      (∀ p ∈ us.zip wss, ArgsHaveType td ps [p.1] ∧
        Yields td (Env.extend ⟨cb, cg⟩ ps [p.1]) body (.list p.2)) ∧ ∀ w ∈ wss.flatten, Q w := by
    intro us
    induction us with
    | nil => intro _; exact ⟨[], rfl, by simp, by simp⟩
    | cons u us ih =>
      intro hsub
      obtain ⟨hat, ws, hws, hq⟩ := hall u (hsub u List.mem_cons_self)
      obtain ⟨wss, hlen, hz, hq'⟩ := ih fun u hu => hsub u (List.mem_cons_of_mem _ hu)
      refine ⟨ws :: wss, by simp [hlen], fun p hp => ?_, fun w hw => ?_⟩
      · rw [List.zip_cons_cons] at hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨hat, hws⟩
        · exact hz p hp
      · rw [List.flatten_cons] at hw
        rcases List.mem_append.mp hw with hw | hw
        · exact hq w hw
        · exact hq' w hw
  obtain ⟨wss, hlen, hz, hq⟩ := aux vs (fun _ h => h)
  exact ⟨_, listFlatMap he hf hlen hz, hq⟩

/-- `exists_listFlatMap`, also saying that the result holds every element of every call's answer. -/
theorem Eval.Yields.exists_listFlatMap_mem {td : TypeDecls} {env : Env} {e f : Expression}
    {vs : List Value} {cb : Bindings} {cg : Globals} {ps : Context} {body : Expression}
    {Q : Value → Prop}
    (he : Yields td env e (.list vs)) (hf : Yields td env f (.closure cb cg ps body))
    (hall : ∀ u ∈ vs, ArgsHaveType td ps [u] ∧
      ∃ ws, Yields td (Env.extend ⟨cb, cg⟩ ps [u]) body (.list ws) ∧ ∀ w ∈ ws, Q w) :
    ∃ ws, Yields td env (.prim (.builtin .listFlatMap) [] [e, f]) (.list ws) ∧ (∀ w ∈ ws, Q w) ∧
      ∀ u ∈ vs, ∀ ws', Yields td (Env.extend ⟨cb, cg⟩ ps [u]) body (.list ws') → ∀ w ∈ ws', w ∈ ws := by
  have aux : ∀ us : List Value, (∀ u ∈ us, u ∈ vs) → ∃ wss : List (List Value),
      us.length = wss.length ∧
      (∀ p ∈ us.zip wss, ArgsHaveType td ps [p.1] ∧
        Yields td (Env.extend ⟨cb, cg⟩ ps [p.1]) body (.list p.2)) ∧ ∀ w ∈ wss.flatten, Q w := by
    intro us
    induction us with
    | nil => intro _; exact ⟨[], rfl, by simp, by simp⟩
    | cons u us ih =>
      intro hsub
      obtain ⟨hat, ws, hws, hq⟩ := hall u (hsub u List.mem_cons_self)
      obtain ⟨wss, hlen, hz, hq'⟩ := ih fun u hu => hsub u (List.mem_cons_of_mem _ hu)
      refine ⟨ws :: wss, by simp [hlen], fun p hp => ?_, fun w hw => ?_⟩
      · rw [List.zip_cons_cons] at hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨hat, hws⟩
        · exact hz p hp
      · rw [List.flatten_cons] at hw
        rcases List.mem_append.mp hw with hw | hw
        · exact hq w hw
        · exact hq' w hw
  obtain ⟨wss, hlen, hz, hq⟩ := aux vs (fun _ h => h)
  refine ⟨_, listFlatMap he hf hlen hz, hq, fun u hu ws' hws' w hw => ?_⟩
  obtain ⟨y, hy⟩ := exists_mem_zip_of_mem_left hlen hu
  obtain rfl : y = ws' := by simpa using Eval.unique (hz _ hy).2 hws'
  exact List.mem_flatten.mpr ⟨y, (List.of_mem_zip hy).2, hw⟩

/-- A binding of the map `commentsByRef` builds: a comment under its own ref. -/
def CommentBootstrapState.RefEntry (td : TypeDecls) (q : Value × Value) : Prop :=
  q.1.HasType td (.struct "CommentRef") ∧ q.2.HasType td (.struct "Comment") ∧
    q.2.field? "ref" = some q.1

/-- `commentsByRef` binds each comment under its own ref, keeping the accumulator's keys. -/
theorem CommentBootstrapState.commentsByRef.apply_exists {td : TypeDecls} {gs : Globals}
    (hDeclares : Model.Declares td gs) :
    ∀ (comments : List Value) (acc : KeyValues),
      (∀ q ∈ acc, CommentBootstrapState.RefEntry td q) →
      (∀ c ∈ comments, c.HasType td (.struct "Comment")) →
      ∃ M, CommentBootstrapState.commentsByRef.Apply td gs [.list comments, .hashmap acc]
          (.hashmap M) ∧ (∀ q ∈ M, CommentBootstrapState.RefEntry td q) ∧
        ∀ k, k.HasType td (.struct "CommentRef") →
          ((∃ c ∈ comments, c.field? "ref" = some k) ∨
            ∃ w, KeyValues.lookup? acc k = some (some w)) →
          ∃ w, KeyValues.lookup? M k = some (some w)
  | comments, acc, hacc, hcs => by
    have hd := hDeclares.toDeclaresTypes
    have hargs := ArgsHaveType.cons (td := td) (x := "comments") (.list hcs)
      (.cons "accum" (.hashmap (fun q hq => (hacc q hq).1) (fun q hq => (hacc q hq).2.1)) .nil)
    match comments, hcs, hargs with
    | [], _, hargs =>
      exact ⟨acc, .EApply _ hargs (Eval.Yields.listMatch_nil (.varRef (by yields_lookup))
        (.varRef (by yields_lookup))), hacc, fun k _ hk => by
          rcases hk with ⟨c, hc, -⟩ | h
          · simp at hc
          · exact h⟩
    | c :: rest, hcs, hargs =>
      have hc := hcs c List.mem_cons_self
      obtain ⟨ref, hrefF, hrefTy⟩ := Comment.hasType_ref hd hc
      obtain ⟨acc', hacc'⟩ := KeyValues.erase?_of_comparable hd.rigidCommentRef.1
        (fun q hq => (hacc q hq).1) hrefTy
      obtain ⟨M, happ, hM, hcov⟩ := CommentBootstrapState.commentsByRef.apply_exists hDeclares rest _
        (KeyValues.put_typed hacc hacc' (P := CommentBootstrapState.RefEntry td)
          ⟨hrefTy, hc, hrefF⟩) fun c' h => hcs c' (List.mem_cons_of_mem _ h)
      refine ⟨M, .EApply _ hargs (Eval.Yields.listMatch_cons (.varRef (by yields_lookup))
        (.app_global (by yields_lookup using hDeclares.commentsByRef) (by yields_lookup)
          (.cons (.varRef (by yields_lookup)) (.cons (.hashmapPut (.varRef (by yields_lookup))
            (.structGet (.varRef (by yields_lookup)) hrefF) (.varRef (by yields_lookup)) hacc') .nil))
          happ)), hM, fun k hk hsrc => ?_⟩
      rcases hsrc with ⟨c', hc', hk'⟩ | ⟨w, hw⟩
      · rcases List.mem_cons.mp hc' with rfl | hc''
        · obtain rfl : ref = k := Option.some.inj (hrefF.symm.trans hk')
          exact hcov ref hrefTy (.inr ⟨c', by
            simp [KeyValues.lookup?, hd.rigidCommentRef.beq?_self hrefTy]⟩)
        · exact hcov k hk (.inl ⟨c', hc'', hk'⟩)
      · obtain ⟨w', hw'⟩ := KeyValues.lookup?_put_of_lookup? (v := c) hd.rigidCommentRef.1
          (fun q hq => (hacc q hq).1) hk hrefTy hacc' hw
        exact hcov k hk (.inr ⟨w', hw'⟩)

/-- A comment of one of the groups of a bootstrap state. -/
def CommentBootstrapState.InBatches (T : List Value) (B C : KeyValues) (c : Value) : Prop :=
  c ∈ T ∨ (∃ q ∈ B, ∃ ds, q.2 = .list ds ∧ c ∈ ds) ∨ (∃ q ∈ C, ∃ ds, q.2 = .list ds ∧ c ∈ ds)

theorem CommentBootstrapState.allComments.apply_exists {td : TypeDecls} {gs : Globals}
    (hDeclares : Model.Declares td gs) {T : List Value} {B C : KeyValues}
    (hT : ∀ c ∈ T, c.HasType td (.struct "Comment")) (hB : CommentBootstrapState.FileMapTy td B)
    (hC : CommentBootstrapState.FileMapTy td C) :
    ∃ cs, CommentBootstrapState.allComments.Apply td gs [CommentBootstrapState.value T B C]
      (.list cs) ∧ (∀ c ∈ cs, c.HasType td (.struct "Comment")) ∧
      ∀ c, CommentBootstrapState.InBatches T B C c → c ∈ cs := by
  have hentry : ∀ (M : KeyValues), CommentBootstrapState.FileMapTy td M →
      ∀ u ∈ M.map (fun p => Value.tuple [p.1, p.2]), ∀ (env : Env), env.lookup "entry" = some u →
      ∃ ws, Eval.Yields td env (.tupleGet (.varRef "entry") 1) (.list ws) ∧
        ∀ w ∈ ws, w.HasType td (.struct "Comment") := by
    intro M hM u hu env hlk
    obtain ⟨fr, cs, rfl, -, hcs⟩ := hM.entries u hu
    exact ⟨cs, .tupleGet (.varRef hlk) rfl, hcs⟩
  have hflat : ∀ (env : Env) (f : String) (M : KeyValues), CommentBootstrapState.FileMapTy td M →
      Eval.Yields td env (.structGet (.varRef "bootstrapState") f) (.hashmap M) →
      ∃ ws, Eval.Yields td env (.prim (.builtin .listFlatMap) []
          [.prim (.builtin .hashmapToList) [] [.structGet (.varRef "bootstrapState") f],
            .lam [("entry", .tuple [.struct "ModifiedFileRef", .list (.struct "Comment")])]
              (.tupleGet (.varRef "entry") 1)]) (.list ws) ∧
        (∀ w ∈ ws, w.HasType td (.struct "Comment")) ∧
        ∀ q ∈ M, ∀ ds, q.2 = .list ds → ∀ c ∈ ds, c ∈ ws := by
    intro env f M hM hm
    obtain ⟨ws, hws, hwsT, hmem⟩ := Eval.Yields.exists_listFlatMap_mem (.hashmapToList hm) .lam
      fun u hu => ⟨.cons "entry" (hM.entries u hu).hasType .nil,
        hentry M hM u hu _ (by simp [lgtm_env])⟩
    refine ⟨ws, hws, hwsT, fun q hq ds hds c hc =>
      hmem _ (List.mem_map.mpr ⟨q, hq, rfl⟩) ds ?_ c hc⟩
    rw [← hds]
    exact Eval.ETupleGet _ 1 (vs := [q.1, q.2]) (Eval.EVarRef _ (by simp [lgtm_env])) rfl
  obtain ⟨bs, hbs, hbsT, hbsM⟩ := hflat (CommentBootstrapState.allComments.callEnv gs
    [CommentBootstrapState.value T B C]) "baseComments" B hB (.structGet (.varRef (by yields_lookup)) rfl)
  obtain ⟨cs, hcs, hcsT, hcsM⟩ := hflat ⟨("baseComments", .list bs) ::
    (CommentBootstrapState.allComments.callEnv gs [CommentBootstrapState.value T B C]).bindings, gs⟩
    "currentComments" C hC (.structGet (.varRef (by yields_lookup)) rfl)
  obtain ⟨ws, hws, hwsT, hwsM⟩ := Eval.Yields.exists_listFlatMap_mem
    (Q := fun c => c.HasType td (.struct "Comment"))
    (env := ⟨("currentComments", .list cs) :: ("baseComments", .list bs) ::
      (CommentBootstrapState.allComments.callEnv gs [CommentBootstrapState.value T B C]).bindings, gs⟩)
    (e := .listCons (.structGet (.varRef "bootstrapState") "topLevelComments")
      (.listCons (.varRef "baseComments") (.listCons (.varRef "currentComments") (.listNil (.list (.struct "Comment"))))))
    (f := .lam [("l", .list (.struct "Comment"))] (.varRef "l"))
    (.listCons (.structGet (.varRef (by yields_lookup)) rfl) (.listCons (.varRef (by yields_lookup))
      (.listCons (.varRef (by yields_lookup)) .listNil))) .lam (by
      intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl
      · exact ⟨.cons "l" (.list hT) .nil, _, .varRef (by yields_lookup), hT⟩
      · exact ⟨.cons "l" (.list hbsT) .nil, _, .varRef (by yields_lookup), hbsT⟩
      · exact ⟨.cons "l" (.list hcsT) .nil, _, .varRef (by yields_lookup), hcsT⟩)
  refine ⟨ws, .EApply _ (.cons "bootstrapState" (CommentBootstrapState.value_hasType
    hDeclares.commentBootstrapState hT hB hC) .nil) (Eval.Yields.let_ hbs (.let_ hcs hws)), hwsT,
    fun c hc => ?_⟩
  rcases hc with hc | ⟨q, hq, ds, hds, hc⟩ | ⟨q, hq, ds, hds, hc⟩
  · exact hwsM (.list T) (by simp) T (.varRef (by yields_lookup)) c hc
  · exact hwsM (.list bs) (by simp) bs (.varRef (by yields_lookup)) c (hbsM q hq ds hds c hc)
  · exact hwsM (.list cs) (by simp) cs (.varRef (by yields_lookup)) c (hcsM q hq ds hds c hc)

/-- `toCommentManager` binds every comment of the groups under its own ref, with top-level threads
assembled from the top-level group. -/
theorem CommentBootstrapState.toCommentManager.apply_exists {td : TypeDecls} {gs : Globals}
    (hDeclares : Model.Declares td gs) {T : List Value} {B C : KeyValues}
    (hT : CommentBatch.WellFormed td T) (hB : CommentBootstrapState.FileMapTy td B)
    (hC : CommentBootstrapState.FileMapTy td C) :
    ∃ M tl, CommentBootstrapState.toCommentManager.Apply td gs [CommentBootstrapState.value T B C]
        (.struct "CommentManager" [("comments", .hashmap M), ("topLevelThreads", tl),
          ("selectedComment", .option none)]) ∧
      (∀ q ∈ M, CommentBootstrapState.RefEntry td q) ∧ CommentThreads.AssembledFrom td T tl ∧
      ∀ c, CommentBootstrapState.InBatches T B C c → ∀ k, c.field? "ref" = some k →
        ∃ w, KeyValues.lookup? M k = some (some w) := by
  have hd := hDeclares.toDeclaresTypes
  obtain ⟨cs, hall, hcs, hin⟩ := CommentBootstrapState.allComments.apply_exists hDeclares hT.hasType hB hC
  obtain ⟨M, hm, hM, hcov⟩ := CommentBootstrapState.commentsByRef.apply_exists hDeclares cs [] (by simp) hcs
  obtain ⟨threads, hthreads, hasm⟩ := assembleCommentTrees.apply_exists hDeclares hT
  refine ⟨M, threads, .EApply _ (.cons "bootstrapState" (CommentBootstrapState.value_hasType
      hDeclares.commentBootstrapState hT.hasType hB hC) .nil)
    (Eval.Yields.structNew (.cons "comments" (.app_global
        (by yields_lookup using hDeclares.commentsByRef) (by yields_lookup)
        (.cons (.app_global (by yields_lookup using hDeclares.allComments) (by yields_lookup)
          (.cons (.varRef (by yields_lookup)) .nil) hall) (.cons .hashmapEmpty .nil)) hm)
      (.cons "topLevelThreads" (.app_global (by yields_lookup using hDeclares.assembleCommentTrees)
          (by yields_lookup) (.cons (.structGet (.varRef (by yields_lookup)) rfl) .nil) hthreads)
        (.cons "selectedComment" .optionNone .nil)))), hM, hasm, fun c hc k hk => ?_⟩
  have hcm := hin c hc
  obtain ⟨k', hk', hkTy⟩ := Comment.hasType_ref hd (hcs c hcm)
  obtain rfl : k = k' := Option.some.inj (hk.symm.trans hk')
  exact hcov k hkTy (.inl ⟨c, hcm, hk⟩)

theorem FileThreadsBootstrapState.toModifiedFileManager.apply_exists {td : TypeDecls}
    {gs : Globals} (hDeclares : Model.Declares td gs) {S : KeyValues} {fm : Value}
    (hS : (Value.struct "FileThreadsBootstrapState" [("state", .hashmap S)]).HasType td
      (.struct "FileThreadsBootstrapState"))
    (hfm : fm.HasType td (.struct "ModifiedFileManager")) :
    ∃ mf, FileThreadsBootstrapState.toModifiedFileManager.Apply td gs
      [.struct "FileThreadsBootstrapState" [("state", .hashmap S)], fm]
      (.struct "ModifiedFileManager" [("state", .hashmap S), ("modifiedFiles", mf)]) ∧
      fm.field? "modifiedFiles" = some mf := by
  obtain ⟨mf, hmfF, -⟩ := Value.hasType_field hfm hDeclares.modifiedFileManager
    (f := "modifiedFiles") (t := .list (.struct "ModifiedFileRef")) rfl
  exact ⟨mf, .EApply _ (.cons "bootstrapState" hS (.cons "fileManager" hfm .nil))
    (Eval.Yields.structNew (.cons "state" (.structGet (.varRef (by yields_lookup)) rfl)
      (.cons "modifiedFiles" (.structGet (.varRef (by yields_lookup)) hmfF) .nil))), hmfF⟩

/-- Rebinding a file's selection to none and one of its pools to a good one keeps it good. -/
theorem ModifiedFileState.Good.update {td : TypeDecls} {cm threads : Value} {mfvs : FieldValues}
    {pool : FieldName} (hpool : pool = "baseThreads" ∨ pool = "currentThreads")
    (hg : ModifiedFileState.Good td cm (.struct "ModifiedFileState" mfvs))
    (hWF : CommentThreads.WellFormed td threads) (hcov : CommentThreads.NodesCovered cm threads)
    (hroots : CommentThreads.RootsRegistered threads) :
    ModifiedFileState.Good td cm (.struct "ModifiedFileState" (FieldValues.update mfvs
      [("selectedComment", .option none), (pool, threads)])) := by
  obtain ⟨hsel, hpools⟩ := hg
  have hselL : mfvs.lookup "selectedComment" = some (.option none) := hsel
  rcases hpool with rfl | rfl
  · refine ⟨by simp [Value.field?, hselL, List.lookup], fun t ht => ?_⟩
    rcases ht with ht | ht
    · cases hl : mfvs.lookup "baseThreads" <;> simp [Value.field?, hl, List.lookup] at ht
      subst ht
      exact ⟨hWF, hcov, hroots⟩
    · exact hpools t (.inr (by simpa [Value.field?, List.lookup] using ht))
  · refine ⟨by simp [Value.field?, hselL, List.lookup], fun t ht => ?_⟩
    rcases ht with ht | ht
    · exact hpools t (.inl (by simpa [Value.field?, List.lookup] using ht))
    · cases hl : mfvs.lookup "currentThreads" <;> simp [Value.field?, hl, List.lookup] at ht
      subst ht
      exact ⟨hWF, hcov, hroots⟩

/-- The configuration's `getRemoteConversationsFunction` always answers on a `ModifiedFileManager`. -/
def State.GetRemoteConversationsReturns (td : TypeDecls) (state : Value) : Prop :=
  ∀ cfg f, state.field? "configuration" = some cfg → cfg.field? "getRemoteConversationsFunction" = some f →
    ∀ fm, fm.HasType td (.struct "ModifiedFileManager") → Value.CallYields td f [fm]

/-- Whatever the call to `getRemoteConversationsFunction` answers is an optional list of comments. -/
theorem addRemoteComments.call_hasType {td : TypeDecls} {gs : Globals} {state o : Value}
    (hd : Model.DeclaresTypes td) (hstate : state.HasType td (.struct "State"))
    (h : Eval td (addRemoteComments.callEnv gs [state])
      ((((Expression.varRef "state0").structGet "configuration").structGet
        "getRemoteConversationsFunction").app [(Expression.varRef "state0").structGet "fileManager"]) o) :
    o.HasType td (.option (.list (.struct "Comment"))) := by
  obtain ⟨cfg, hcfgF, hcfgTy⟩ := Value.hasType_field hstate hd.state
    (f := "configuration") (t := .struct "Configuration") rfl
  obtain ⟨fv, hfF, hfTy⟩ := Value.hasType_field hcfgTy hd.configuration
    (f := "getRemoteConversationsFunction")
    (t := .fn [.struct "ModifiedFileManager"] (.option (.list (.struct "Comment")))) rfl
  obtain ⟨cb, cg, ps, fbody, rfl⟩ : fv.IsClosure := by
    cases fv with
    | closure => exact ⟨_, _, _, _, rfl⟩
    | _ => cases hfTy
  obtain ⟨cctx, r, henv, hinfer, hty⟩ := Value.hasType_closure_iff.mp hfTy
  obtain ⟨hps, rfl⟩ := Ty.fn.inj hty
  cases h with
  | EApp _ _ hf _ _ hat hbody =>
  have hclo := (Eval.Yields.structGet (.structGet (.varRef (by yields_lookup)) hcfgF) hfF).unique hf
  simp only [Value.closure.injEq] at hclo
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hclo
  exact Eval.hasType hbody (Env.hasType_extend hat henv) (by simpa using hinfer)

/-- The state `addRemoteComments` builds is well formed: comments under their own refs, assembled
pools, the same files with no selection, and nothing being edited. -/
theorem addRemoteComments.result_wellFormed {td : TypeDecls} {sfvs ffvs : FieldValues}
    {M kvs kvs' S1 S2 : KeyValues} {tl mf : Value} {T : List Value}
    (hd : Model.DeclaresTypes td)
    (hstate : (Value.struct "State" sfvs).HasType td (.struct "State"))
    (hWF : State.WellFormed td (.struct "State" sfvs))
    (hcmTy : (Value.struct "CommentManager" [("comments", .hashmap M), ("topLevelThreads", tl),
      ("selectedComment", .option none)]).HasType td (.struct "CommentManager"))
    (hM : ∀ q ∈ M, CommentBootstrapState.RefEntry td q)
    (hasm : CommentThreads.AssembledFrom td T tl)
    (hfm2Ty : (Value.struct "ModifiedFileManager" [("state", .hashmap S2),
      ("modifiedFiles", mf)]).HasType td (.struct "ModifiedFileManager"))
    (hfmF : (Value.struct "State" sfvs).field? "fileManager" =
      some (.struct "ModifiedFileManager" ffvs))
    (hkvsF : ffvs.lookup "state" = some (.hashmap kvs))
    (hmfF : (Value.struct "ModifiedFileManager" ffvs).field? "modifiedFiles" = some mf)
    (hkeys : kvs.map Prod.fst = kvs'.map Prod.fst)
    (hkeep1 : ∀ k fs, k.HasType td (.struct "ModifiedFileRef") →
      KeyValues.lookup? kvs' k = some (some fs) → ∃ fs', KeyValues.lookup? S1 k = some (some fs'))
    (hkeep2 : ∀ k fs, k.HasType td (.struct "ModifiedFileRef") →
      KeyValues.lookup? S1 k = some (some fs) → ∃ fs', KeyValues.lookup? S2 k = some (some fs'))
    (hS2P : ∀ q ∈ S2, ModifiedFileState.Good td (.struct "CommentManager"
      [("comments", .hashmap M), ("topLevelThreads", tl), ("selectedComment", .option none)]) q.2) :
    State.WellFormed td (.struct "State" (FieldValues.update sfvs
      [("commentBeingEdited", .option none),
        ("commentManager", .struct "CommentManager" [("comments", .hashmap M),
          ("topLevelThreads", tl), ("selectedComment", .option none)]),
        ("fileManager", .struct "ModifiedFileManager" [("state", .hashmap S2),
          ("modifiedFiles", mf)])])) := by
  obtain ⟨wc, hwc, -⟩ := Value.hasType_field hstate hd.state
    (f := "commentBeingEdited") (t := .option (.struct "Comment")) rfl
  obtain ⟨wm, hwm, -⟩ := Value.hasType_field hstate hd.state
    (f := "commentManager") (t := .struct "CommentManager") rfl
  have hwcL : sfvs.lookup "commentBeingEdited" = some wc := hwc
  have hwmL : sfvs.lookup "commentManager" = some wm := hwm
  have hfmL : sfvs.lookup "fileManager" = some (.struct "ModifiedFileManager" ffvs) := hfmF
  have hcbe : (Value.struct "State" (FieldValues.update sfvs
      [("commentBeingEdited", .option none),
        ("commentManager", .struct "CommentManager" [("comments", .hashmap M),
          ("topLevelThreads", tl), ("selectedComment", .option none)]),
        ("fileManager", .struct "ModifiedFileManager" [("state", .hashmap S2),
          ("modifiedFiles", mf)])])).field? "commentBeingEdited" = some (.option none) := by
    simp [Value.field?, hwcL, List.lookup]
  have hcmS : (Value.struct "State" (FieldValues.update sfvs
      [("commentBeingEdited", .option none),
        ("commentManager", .struct "CommentManager" [("comments", .hashmap M),
          ("topLevelThreads", tl), ("selectedComment", .option none)]),
        ("fileManager", .struct "ModifiedFileManager" [("state", .hashmap S2),
          ("modifiedFiles", mf)])])).field? "commentManager" =
      some (.struct "CommentManager" [("comments", .hashmap M), ("topLevelThreads", tl),
        ("selectedComment", .option none)]) := by
    simp [Value.field?, hwmL, List.lookup]
  have hfmS : (Value.struct "State" (FieldValues.update sfvs
      [("commentBeingEdited", .option none),
        ("commentManager", .struct "CommentManager" [("comments", .hashmap M),
          ("topLevelThreads", tl), ("selectedComment", .option none)]),
        ("fileManager", .struct "ModifiedFileManager" [("state", .hashmap S2),
          ("modifiedFiles", mf)])])).field? "fileManager" =
      some (.struct "ModifiedFileManager" [("state", .hashmap S2), ("modifiedFiles", mf)]) := by
    simp [Value.field?, hfmL, List.lookup]
  have harS : (Value.struct "State" (FieldValues.update sfvs
      [("commentBeingEdited", .option none),
        ("commentManager", .struct "CommentManager" [("comments", .hashmap M),
          ("topLevelThreads", tl), ("selectedComment", .option none)]),
        ("fileManager", .struct "ModifiedFileManager" [("state", .hashmap S2),
          ("modifiedFiles", mf)])])).field? "activeReviewedFile" =
      (Value.struct "State" sfvs).field? "activeReviewedFile" := by
    cases hl : sfvs.lookup "activeReviewedFile" <;> simp [Value.field?, hl, List.lookup]
  have hfmEq : ∀ fm kvs2, (Value.struct "State" (FieldValues.update sfvs
      [("commentBeingEdited", .option none),
        ("commentManager", .struct "CommentManager" [("comments", .hashmap M),
          ("topLevelThreads", tl), ("selectedComment", .option none)]),
        ("fileManager", .struct "ModifiedFileManager" [("state", .hashmap S2),
          ("modifiedFiles", mf)])])).field? "fileManager" = some fm →
      fm.field? "state" = some (.hashmap kvs2) → kvs2 = S2 := by
    intro fm kvs2 h1 h2
    rw [hfmS] at h1
    obtain rfl := Option.some.inj h1
    simpa [Value.field?, List.lookup] using h2.symm
  have hcmEq : ∀ cm, (Value.struct "State" (FieldValues.update sfvs
      [("commentBeingEdited", .option none),
        ("commentManager", .struct "CommentManager" [("comments", .hashmap M),
          ("topLevelThreads", tl), ("selectedComment", .option none)]),
        ("fileManager", .struct "ModifiedFileManager" [("state", .hashmap S2),
          ("modifiedFiles", mf)])])).field? "commentManager" = some cm →
      cm = .struct "CommentManager" [("comments", .hashmap M), ("topLevelThreads", tl),
        ("selectedComment", .option none)] := by
    intro cm h
    rw [hcmS] at h
    exact (Option.some.inj h).symm
  have hsTy := Value.hasType_struct_update hd.state hstate
    (us := [("commentBeingEdited", .option none),
        ("commentManager", .struct "CommentManager" [("comments", .hashmap M),
          ("topLevelThreads", tl), ("selectedComment", .option none)]),
        ("fileManager", .struct "ModifiedFileManager" [("state", .hashmap S2),
          ("modifiedFiles", mf)])]) fun f t w hft hw => by
    by_cases h1 : f = "commentBeingEdited"
    · subst h1
      obtain rfl : t = .option (.struct "Comment") := by simpa [State, List.lookup] using hft.symm
      obtain rfl : w = .option none := by simpa [List.lookup] using hw.symm
      exact .optionNone
    · by_cases h2 : f = "commentManager"
      · subst h2
        obtain rfl : t = .struct "CommentManager" := by simpa [State, List.lookup] using hft.symm
        obtain rfl := by simpa [List.lookup] using hw.symm
        exact hcmTy
      · by_cases h3 : f = "fileManager"
        · subst h3
          obtain rfl : t = .struct "ModifiedFileManager" := by
            simpa [State, List.lookup] using hft.symm
          obtain rfl := by simpa [List.lookup] using hw.symm
          exact hfm2Ty
        · have h1' : (f == "commentBeingEdited") = false := by simpa using h1
          have h2' : (f == "commentManager") = false := by simpa using h2
          have h3' : (f == "fileManager") = false := by simpa using h3
          simp [List.lookup, h1', h2', h3'] at hw
  refine ⟨hsTy, fun cm h => ?_, fun cm t h1 h2 => ?_, fun fm kvs2 h1 h2 p hp t ht => ?_,
    fun c t pid hc => ?_, fun c t ref hc => ?_, fun ar fm kvs2 ha h1 h2 => ?_,
    fun cm fm kvs2 hcm h1 h2 p hp t ht => ?_, fun fm kvs2 h1 h2 p hp sel v t hsel _ _ => ?_,
    fun cm t h1 h2 => ?_, fun fm kvs2 refs r h1 h2 h3 hr => ?_⟩
  · obtain rfl := hcmEq cm h
    refine ⟨hcmTy, fun ref c hget => ?_⟩
    have hl : KeyValues.lookup? M ref = some (some c) := by
      simpa [CommentManager.get?, Value.lookupField?, Value.field?, List.lookup,
        Option.join_eq_some_iff] using hget
    obtain ⟨k', hmem, hb⟩ := KeyValues.mem_of_lookup?_key hl
    obtain ⟨hk'Ty, -, hcref⟩ := hM _ hmem
    obtain rfl := hd.rigidCommentRef.2 k' ref hk'Ty hb
    exact hcref
  · obtain rfl := hcmEq cm h1
    obtain rfl : t = tl := by simpa [Value.field?, List.lookup] using h2.symm
    exact hasm.wellFormed
  · obtain rfl := hfmEq fm kvs2 h1 h2
    exact ((hS2P p hp).2 t ht).1
  · rw [hcbe] at hc
    cases hc
  · rw [hcbe] at hc
    cases hc
  · obtain rfl := hfmEq fm kvs2 h1 h2
    have ha0 : (Value.struct "State" sfvs).field? "activeReviewedFile" =
        some (.option (some ar)) := harS ▸ ha
    obtain ⟨w, hw⟩ := hWF.activeFileTracked ar _ kvs ha0 hfmF hkvsF
    obtain ⟨av, haF, haTy⟩ := Value.hasType_field hstate hd.state
      (f := "activeReviewedFile") (t := .option (.struct "ModifiedFileRef")) rfl
    obtain rfl := Option.some.inj (haF.symm.trans ha0)
    obtain ⟨_, harTy, he⟩ := Value.hasType_option_some_iff.mp haTy
    cases he
    obtain ⟨w1, h1'⟩ := KeyValues.lookup?_some_of_keys hkeys hw
    obtain ⟨w2, h2'⟩ := hkeep1 ar w1 harTy h1'
    exact hkeep2 ar w2 harTy h2'
  · obtain rfl := hcmEq cm hcm
    obtain rfl := hfmEq fm kvs2 h1 h2
    exact ((hS2P p hp).2 t ht).2
  · obtain rfl := hfmEq fm kvs2 h1 h2
    rw [(hS2P p hp).1] at hsel
    cases hsel
  · obtain rfl := hcmEq cm h1
    obtain rfl : t = tl := by simpa [Value.field?, List.lookup] using h2.symm
    exact hasm.rootsRegistered
  · obtain rfl := hfmEq fm kvs2 h1 h2
    rw [hfmS] at h1
    obtain rfl := Option.some.inj h1
    obtain rfl : mf = .list refs := by simpa [Value.field?, List.lookup] using h3
    obtain ⟨w, hw⟩ := hWF.filesTracked _ kvs refs r hfmF hkvsF hmfF hr
    have hrTy := State.modifiedFiles_hasType hd hstate hfmF hmfF r hr
    obtain ⟨w1, h1'⟩ := KeyValues.lookup?_some_of_keys hkeys hw
    obtain ⟨w2, h2'⟩ := hkeep1 r w1 hrTy h1'
    exact hkeep2 r w2 hrTy h2'

/-- After `getRemoteConversationsFunction` answers, the rest of the body answers, and preserves
well-formedness on success. -/
theorem addRemoteComments.exists_of_call {td : TypeDecls} {gs : Globals} {state o : Value}
    (hDeclares : Model.Declares td gs) (hWellTyped : Globals.WellTyped td gs)
    (hstate : state.HasType td (.struct "State"))
    (hget : Eval.Yields td (addRemoteComments.callEnv gs [state])
      ((((Expression.varRef "state0").structGet "configuration").structGet
        "getRemoteConversationsFunction").app [(Expression.varRef "state0").structGet "fileManager"]) o)
    (hoTy : o.HasType td (.option (.list (.struct "Comment")))) :
    ∃ v, Eval.Yields td (addRemoteComments.callEnv gs [state]) addRemoteComments.body v ∧
      (State.WellFormed td state → ∀ s, v = .except (.ok s) → State.WellFormed td s) := by
  have hd := hDeclares.toDeclaresTypes
  obtain ⟨fm, hfmF, hfmTy⟩ := Value.hasType_field hstate hd.state
    (f := "fileManager") (t := .struct "ModifiedFileManager") rfl
  refine Eval.Yields.existsQ_let_ hget ?_
  cases hoTy with
  | optionNone =>
    exact ⟨_, Eval.Yields.optionMatch_none (.varRef (by yields_lookup)) (.exceptError .stringLit),
      fun _ s hs => by cases hs⟩
  | @optionSome w _ hwTy =>
  obtain ⟨comments, rfl, hcs⟩ := Value.eq_list_of_hasType hwTy
  refine Eval.Yields.existsQ_optionMatch_some (.varRef (by yields_lookup)) ?_
  have hnil : CommentBootstrapState.FileMapTy td [] := by simp [CommentBootstrapState.FileMapTy]
  obtain ⟨T, B, C, hgroup, hT, hB, hC⟩ :=
    addRemoteComments.groupComments.apply_exists hDeclares comments [] [] [] (by simp) hnil hnil hcs
  refine Eval.Yields.existsQ_let_ (w := CommentBootstrapState.value [] [] [])
    (.structNew (.cons "topLevelComments" .listNil (.cons "baseComments" .hashmapEmpty
      (.cons "currentComments" .hashmapEmpty .nil)))) ?_
  refine Eval.Yields.existsQ_let_ (.app_global (by yields_lookup using hDeclares.groupComments)
    (by yields_lookup) (.cons (.varRef (by yields_lookup)) (.cons (.varRef (by yields_lookup)) .nil))
    hgroup) ?_
  obtain ⟨ffvs, kvs, hfmF', hkvsF, hkvsK, hkvsV⟩ := State.fileManagerFields hd hstate
  obtain rfl : fm = .struct "ModifiedFileManager" ffvs := Option.some.inj (hfmF.symm.trans hfmF')
  obtain ⟨b1, hb1⟩ := CommentBatch.isWellFormed.apply_exists hDeclares hT
  obtain ⟨b2, hb2, hgood2⟩ := CommentBootstrapState.checkFileCommentBatchesWellFormed.apply_exists
    hDeclares hWellTyped hkvsK hkvsV hB.entries
  obtain ⟨b3, hb3, hgood3⟩ := CommentBootstrapState.checkFileCommentBatchesWellFormed.apply_exists
    hDeclares hWellTyped hkvsK hkvsV hC.entries
  refine Eval.Yields.existsQ_ite (.boolAnd (.boolAnd
      (.app_global (by yields_lookup using hDeclares.isWellFormed) (by yields_lookup)
        (.cons (.structGet (.varRef (by yields_lookup)) rfl) .nil) hb1)
      fun _ => .app_global (by yields_lookup using hDeclares.checkFileCommentBatchesWellFormed)
        (by yields_lookup) (.cons (.structGet (.structGet (.varRef (by yields_lookup)) hfmF) hkvsF)
          (.cons (.hashmapToList (.structGet (.varRef (by yields_lookup)) rfl)) .nil)) hb2)
      fun _ => .app_global (by yields_lookup using hDeclares.checkFileCommentBatchesWellFormed)
        (by yields_lookup) (.cons (.structGet (.structGet (.varRef (by yields_lookup)) hfmF) hkvsF)
          (.cons (.hashmapToList (.structGet (.varRef (by yields_lookup)) rfl)) .nil)) hb3)
    (fun hall => ?_) (fun _ => ⟨_, .exceptError .stringLit, fun _ s hs => by cases hs⟩)
  simp only [Bool.and_eq_true] at hall
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hall
  have hTWF := CommentBatch.wellFormed_of_isWellFormed hd hb1
  have hgB := hgood2 rfl
  have hgC := hgood3 rfl
  -- the new manager, and what it binds
  obtain ⟨M, tl, hcm, hM, hasm, hcov⟩ :=
    CommentBootstrapState.toCommentManager.apply_exists hDeclares hTWF hB hC
  have hcmTy : (Value.struct "CommentManager" [("comments", .hashmap M), ("topLevelThreads", tl),
      ("selectedComment", .option none)]).HasType td (.struct "CommentManager") :=
    Globals.apply_hasType hWellTyped hDeclares.toCommentManager hcm
  -- a pool assembled from a batch of the groups names only comments the manager holds
  have hcovPool : ∀ cs threads, (∀ c ∈ cs, CommentBootstrapState.InBatches T B C c) →
      CommentThreads.AssembledFrom td cs threads →
      CommentThreads.NodesCovered (.struct "CommentManager" [("comments", .hashmap M),
        ("topLevelThreads", tl), ("selectedComment", .option none)]) threads := by
    intro cs threads hin hasm' ref node hn
    obtain ⟨c, hc, hcr⟩ := hasm'.nodeIsComment ref node hn
    obtain ⟨w, hw⟩ := hcov c (hin c hc) ref hcr
    exact ⟨w, by simp [CommentManager.get?, Value.lookupField?, Value.field?, List.lookup, hw]⟩
  have hstepFor : ∀ (G : KeyValues) (pool : FieldName),
      (pool = "baseThreads" ∨ pool = "currentThreads") →
      (∀ q ∈ G, ∀ ds, q.2 = .list ds → ∀ c ∈ ds, CommentBootstrapState.InBatches T B C c) →
      ∀ fr cs mfvs threads, Value.tuple [fr, .list cs] ∈ G.map (fun p => Value.tuple [p.1, p.2]) →
        ModifiedFileState.Good td (.struct "CommentManager" [("comments", .hashmap M),
          ("topLevelThreads", tl), ("selectedComment", .option none)])
          (.struct "ModifiedFileState" mfvs) →
        CommentThreads.AssembledFrom td cs threads →
        ModifiedFileState.Good td (.struct "CommentManager" [("comments", .hashmap M),
          ("topLevelThreads", tl), ("selectedComment", .option none)])
          (.struct "ModifiedFileState" (FieldValues.update mfvs
            [("selectedComment", .option none), (pool, threads)])) := by
    intro G pool hpool hG fr cs mfvs threads hmem hg hasm'
    obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hmem
    have hq2 : q.2 = .list cs := by simp at hqe; exact hqe.2
    exact hg.update hpool hasm'.wellFormed (hcovPool cs threads (hG q hq cs hq2) hasm')
      hasm'.rootsRegistered
  -- clearing the file states keeps the files
  obtain ⟨fm', kvs₁, kvs', hreset, hkvs₁, hfm'S, hkeys, hReset⟩ :=
    ModifiedFileManager.resetCommentState.apply_exists hDeclares hfmTy
  obtain rfl : kvs₁ = kvs := by simpa [Value.field?, hkvsF] using hkvs₁.symm
  have hfm'Ty : fm'.HasType td (.struct "ModifiedFileManager") :=
    Globals.apply_hasType hWellTyped hDeclares.resetCommentState hreset
  obtain ⟨m', hm'F, hm'Ty⟩ := Value.hasType_field hfm'Ty hd.modifiedFileManager
    (f := "state") (t := .hashmap (.struct "ModifiedFileRef") (.struct "ModifiedFileState")) rfl
  obtain rfl : m' = .hashmap kvs' := Option.some.inj (hm'F.symm.trans hfm'S)
  have hk' : (∀ q ∈ kvs', q.1.HasType td (.struct "ModifiedFileRef")) ∧
      ∀ q ∈ kvs', q.2.HasType td (.struct "ModifiedFileState") := by
    cases hm'Ty with
    | hashmap hk hv => exact ⟨hk, hv⟩
  have hentB : ∀ x ∈ B.map (fun p => Value.tuple [p.1, p.2]), ∃ fr cs fs, x = .tuple [fr, .list cs] ∧
      fr.HasType td (.struct "ModifiedFileRef") ∧ KeyValues.lookup? kvs' fr = some (some fs) ∧
      CommentBatch.WellFormed td cs := by
    intro y hy
    obtain ⟨fr, cs, fs, rfl, hlk, hwf⟩ := hgB y hy
    obtain ⟨fr', cs', heq, hfr, -⟩ := hB.entries _ hy
    obtain ⟨rfl, rfl⟩ : fr = fr' ∧ cs = cs' := by simpa using heq
    obtain ⟨fs', h⟩ := KeyValues.lookup?_some_of_keys hkeys hlk
    exact ⟨fr, cs, fs', rfl, hfr, h, CommentBatch.wellFormed_of_isWellFormed hd hwf⟩
  obtain ⟨S1, hbase, hS1k, hS1v, hkeep1, hS1P⟩ := FileThreadsBootstrapState.applyBaseThreads.apply_exists
    hDeclares (ModifiedFileState.Good td (.struct "CommentManager" [("comments", .hashmap M),
      ("topLevelThreads", tl), ("selectedComment", .option none)])) _ kvs' hk'.1 hk'.2 hentB
    (fun q hq => (hReset q hq).good hd)
    (hstepFor B "baseThreads" (.inl rfl) fun q hq ds hds c hc => .inr (.inl ⟨q, hq, ds, hds, hc⟩))
  have hentC : ∀ x ∈ C.map (fun p => Value.tuple [p.1, p.2]), ∃ fr cs fs, x = .tuple [fr, .list cs] ∧
      fr.HasType td (.struct "ModifiedFileRef") ∧ KeyValues.lookup? S1 fr = some (some fs) ∧
      CommentBatch.WellFormed td cs := by
    intro y hy
    obtain ⟨fr, cs, fs, rfl, hlk, hwf⟩ := hgC y hy
    obtain ⟨fr', cs', heq, hfr, -⟩ := hC.entries _ hy
    obtain ⟨rfl, rfl⟩ : fr = fr' ∧ cs = cs' := by simpa using heq
    obtain ⟨fs', h⟩ := KeyValues.lookup?_some_of_keys hkeys hlk
    obtain ⟨fs'', h'⟩ := hkeep1 fr fs' hfr h
    exact ⟨fr, cs, fs'', rfl, hfr, h', CommentBatch.wellFormed_of_isWellFormed hd hwf⟩
  obtain ⟨S2, hcurrent, hS2k, hS2v, hkeep2, hS2P⟩ :=
    FileThreadsBootstrapState.applyCurrentThreads.apply_exists hDeclares
      (ModifiedFileState.Good td (.struct "CommentManager" [("comments", .hashmap M),
        ("topLevelThreads", tl), ("selectedComment", .option none)])) _ S1 hS1k hS1v hentC hS1P
      (hstepFor C "currentThreads" (.inr rfl) fun q hq ds hds c hc => .inr (.inr ⟨q, hq, ds, hds, hc⟩))
  have hS2Ty : (Value.struct "FileThreadsBootstrapState" [("state", .hashmap S2)]).HasType td
      (.struct "FileThreadsBootstrapState") :=
    Value.hasType_struct_of_fields hDeclares.fileThreadsBootstrapState rfl fun p hp => by
      simp only [FileThreadsBootstrapState, List.zip_cons_cons, List.zip_nil_right,
        List.mem_singleton] at hp
      subst hp
      exact .hashmap hS2k hS2v
  obtain ⟨mf, hfm2, hmfF⟩ :=
    FileThreadsBootstrapState.toModifiedFileManager.apply_exists hDeclares hS2Ty hfmTy
  have hfm2Ty : (Value.struct "ModifiedFileManager" [("state", .hashmap S2),
      ("modifiedFiles", mf)]).HasType td (.struct "ModifiedFileManager") :=
    Globals.apply_hasType hWellTyped hDeclares.toModifiedFileManager hfm2
  obtain ⟨sfvs, rfl⟩ := Value.eq_struct_of_hasType hstate
  refine ⟨_, .let_ (.app_global (by yields_lookup using hDeclares.resetCommentState) (by yields_lookup)
      (.cons (.structGet (.varRef (by yields_lookup)) hfmF) .nil) hreset)
    (.let_ (.structNew (.cons "state" (.structGet (.varRef (by yields_lookup)) hfm'S) .nil))
      (.let_ (.app_global (by yields_lookup using hDeclares.applyBaseThreads) (by yields_lookup)
          (.cons (.varRef (by yields_lookup)) (.cons (.hashmapToList
            (.structGet (.varRef (by yields_lookup)) rfl)) .nil)) hbase)
        (.let_ (.app_global (by yields_lookup using hDeclares.applyCurrentThreads) (by yields_lookup)
            (.cons (.varRef (by yields_lookup)) (.cons (.hashmapToList
              (.structGet (.varRef (by yields_lookup)) rfl)) .nil)) hcurrent)
          (.let_ (.structUpdate (.varRef (by yields_lookup))
              (.cons "commentBeingEdited" .optionNone
                (.cons "commentManager" (.app_global (by yields_lookup using hDeclares.toCommentManager)
                    (by yields_lookup) (.cons (.varRef (by yields_lookup)) .nil) hcm)
                  (.cons "fileManager" (.app_global
                      (by yields_lookup using hDeclares.toModifiedFileManager) (by yields_lookup)
                      (.cons (.varRef (by yields_lookup))
                        (.cons (.structGet (.varRef (by yields_lookup)) hfmF) .nil)) hfm2) .nil))))
            (.exceptOk (.varRef (by yields_lookup))))))), fun hWF s hs => ?_⟩
  obtain rfl : _ = s := by simpa using hs
  exact addRemoteComments.result_wellFormed hd hstate hWF hcmTy hM hasm hfm2Ty hfmF hkvsF hmfF
    hkeys hkeep1 hkeep2 hS2P

/-- `addRemoteComments` answers on a `State`, given a `getRemoteConversationsFunction` that always
answers. -/
theorem addRemoteComments.apply_exists {td : TypeDecls} {gs : Globals} {state : Value}
    (hDeclares : Model.Declares td gs) (hWellTyped : Globals.WellTyped td gs)
    (hstate : state.HasType td (.struct "State"))
    (hReturns : State.GetRemoteConversationsReturns td state) :
    ∃ v, addRemoteComments.Apply td gs [state] v := by
  have hd := hDeclares.toDeclaresTypes
  obtain ⟨cfg, hcfgF, hcfgTy⟩ := Value.hasType_field hstate hd.state
    (f := "configuration") (t := .struct "Configuration") rfl
  obtain ⟨fv, hfF, hfTy⟩ := Value.hasType_field hcfgTy hd.configuration
    (f := "getRemoteConversationsFunction")
    (t := .fn [.struct "ModifiedFileManager"] (.option (.list (.struct "Comment")))) rfl
  obtain ⟨cb, cg, ps, fbody, rfl⟩ : fv.IsClosure := by
    cases fv with
    | closure => exact ⟨_, _, _, _, rfl⟩
    | _ => cases hfTy
  obtain ⟨cctx, r, henv, hinfer, hty⟩ := Value.hasType_closure_iff.mp hfTy
  obtain ⟨hps, rfl⟩ := Ty.fn.inj hty
  obtain ⟨⟨x, tx⟩, rfl⟩ := List.length_eq_one_iff.mp (by simpa using congrArg List.length hps.symm)
  obtain rfl : tx = .struct "ModifiedFileManager" := by simpa using hps.symm
  obtain ⟨fm, hfmF, hfmTy⟩ := Value.hasType_field hstate hd.state
    (f := "fileManager") (t := .struct "ModifiedFileManager") rfl
  obtain ⟨o, hcall⟩ := hReturns _ _ hcfgF hfF _ hfmTy _ _ _ _ rfl
  have hoTy : o.HasType td (.option (.list (.struct "Comment"))) :=
    Eval.hasType hcall (Env.hasType_extend (.cons x hfmTy .nil) henv) (by simpa using hinfer)
  have hget : Eval.Yields td (addRemoteComments.callEnv gs [state])
      ((((Expression.varRef "state0").structGet "configuration").structGet
        "getRemoteConversationsFunction").app [(Expression.varRef "state0").structGet "fileManager"]) o :=
    .app (.structGet (.structGet (.varRef (by yields_lookup)) hcfgF) hfF)
      (.cons (.structGet (.varRef (by yields_lookup)) hfmF) .nil) (.cons x hfmTy .nil) hcall
  obtain ⟨v, hv, -⟩ := addRemoteComments.exists_of_call hDeclares hWellTyped hstate hget hoTy
  exact ⟨v, .EApply _ (.cons "state0" hstate .nil) hv⟩


/-! ## Selection navigation

`selectNextThread` and friends: what their bodies call has a value, from `toThreadsOrdered` up. -/

/-- `withFileSelection` answers on arguments of the right types. -/
theorem State.withFileSelection.apply_exists {td : TypeDecls} {gs : Globals}
    {state fileRef fs sel : Value}
    (hd : Model.DeclaresTypes td)
    (hstate : state.HasType td (.struct "State"))
    (hfr : fileRef.HasType td (.struct "ModifiedFileRef"))
    (hfs : fs.HasType td (.struct "ModifiedFileState"))
    (hsel : sel.HasType td (.option (.struct "SelectedComment"))) :
    ∃ v, State.withFileSelection.Apply td gs [state, fileRef, fs, sel] v := by
  obtain ⟨sfvs, rfl⟩ := Value.eq_struct_of_hasType hstate
  obtain ⟨ffvs, fkvs, hfmF, hfsF, hfkeys, -⟩ := State.fileManagerFields hd hstate
  obtain ⟨fkvs', hferase⟩ := KeyValues.erase?_of_comparable hd.comparableModifiedFileRef hfkeys hfr
  obtain ⟨mfvs, rfl⟩ := Value.eq_struct_of_hasType hfs
  exact ⟨_, .EApply _ (.cons "state0" hstate (.cons "fileRef" hfr (.cons "fileState0" hfs
      (.cons "selection" hsel .nil))))
    (Eval.Yields.let_ (.structUpdate (.varRef (by yields_lookup))
        (.cons "selectedComment" (.varRef (by yields_lookup)) .nil))
      (.let_ (.structUpdate (.structGet (.varRef (by yields_lookup)) hfmF)
          (.cons "state" (.hashmapPut (.structGet (.structGet (.varRef (by yields_lookup)) hfmF)
              (by exact hfsF)) (.varRef (by yields_lookup)) (.varRef (by yields_lookup)) hferase)
            .nil))
        (.structUpdate (.varRef (by yields_lookup))
          (.cons "fileManager" (.varRef (by yields_lookup)) .nil))))⟩

/-- `withFileSelection` rebinds the file's state, with the selection replaced, and nothing else. -/
theorem State.withFileSelection.apply_inv {td : TypeDecls} {gs : Globals}
    {state fileRef fs sel res : Value}
    (hd : Model.DeclaresTypes td)
    (h : State.withFileSelection.Apply td gs [state, fileRef, fs, sel] res) :
    state.HasType td (.struct "State") ∧ fileRef.HasType td (.struct "ModifiedFileRef") ∧
    fs.HasType td (.struct "ModifiedFileState") ∧
    ∃ sfvs ffvs fkvs fkvs' mfvs, state = .struct "State" sfvs ∧
      state.field? "fileManager" = some (.struct "ModifiedFileManager" ffvs) ∧
      ffvs.lookup "state" = some (.hashmap fkvs) ∧ KeyValues.erase? fkvs fileRef = some fkvs' ∧
      fs = .struct "ModifiedFileState" mfvs ∧
      res = .struct "State" (FieldValues.update sfvs
        [("fileManager", .struct "ModifiedFileManager" (FieldValues.update ffvs
          [("state", .hashmap ((fileRef, .struct "ModifiedFileState"
            (FieldValues.update mfvs [("selectedComment", sel)])) :: fkvs'))]))]) := by
  have hd' := hd
  cases h with | EApply _ hargs hb =>
  cases hargs with | cons _ hstate hargs =>
  cases hargs with | cons _ hfr hargs =>
  cases hargs with | cons _ hfs hargs =>
  cases hargs with | cons _ hsel _ =>
  obtain ⟨sfvs, rfl⟩ := Value.eq_struct_of_hasType hstate
  obtain ⟨ffvs, fkvs, hfmF, hfsF, hfkeys, -⟩ := State.fileManagerFields hd' hstate
  obtain ⟨fkvs', hferase⟩ := KeyValues.erase?_of_comparable hd'.comparableModifiedFileRef hfkeys hfr
  obtain ⟨mfvs, rfl⟩ := Value.eq_struct_of_hasType hfs
  refine ⟨hstate, hfr, hfs, sfvs, ffvs, fkvs, fkvs', mfvs, rfl, hfmF, hfsF, hferase, rfl, ?_⟩
  rw [show State.withFileSelection.callEnv gs [.struct "State" sfvs, fileRef,
      .struct "ModifiedFileState" mfvs, sel] =
    ⟨[("state0", .struct "State" sfvs), ("fileRef", fileRef),
      ("fileState0", .struct "ModifiedFileState" mfvs), ("selection", sel)], gs⟩ from rfl] at hb
  exact ((Eval.Yields.let_ (.structUpdate (.varRef (by yields_lookup))
        (.cons "selectedComment" (.varRef (by yields_lookup)) .nil))
      (.let_ (.structUpdate (.structGet (.varRef (by yields_lookup)) hfmF)
          (.cons "state" (.hashmapPut (.structGet (.structGet (.varRef (by yields_lookup)) hfmF)
              (by exact hfsF)) (.varRef (by yields_lookup)) (.varRef (by yields_lookup)) hferase)
            .nil))
        (.structUpdate (.varRef (by yields_lookup))
          (.cons "fileManager" (.varRef (by yields_lookup)) .nil)))).unique hb)

/-- Looking up keys that compare equal finds the same binding. -/
theorem KeyValues.lookup?_congr {td : TypeDecls} {kt : Ty} (hK : Value.Comparable td kt) :
    ∀ {kvs : KeyValues} {k x : Value}, (∀ p ∈ kvs, p.1.HasType td kt) →
      k.HasType td kt → x.HasType td kt → Value.Equiv k x →
      KeyValues.lookup? kvs x = KeyValues.lookup? kvs k
  | [], _, _, _, _, _, _ => rfl
  | (a, u) :: kvs, k, x, hkeys, hk, hx, he => by
    have ha := hkeys (a, u) List.mem_cons_self
    obtain ⟨y, hy⟩ := hK a x ha hx
    obtain ⟨z, hz⟩ := hK a k ha hk
    have h1 := Value.beq?_eq_some_iff a x y hy
    have h2 := Value.beq?_eq_some_iff a k z hz
    have hiff : Value.Equiv a x ↔ Value.Equiv a k :=
      ⟨fun h => Value.Equiv.trans _ _ _ h (Value.Equiv.symm _ _ he),
        fun h => Value.Equiv.trans _ _ _ h he⟩
    obtain rfl : y = z := by cases y <;> cases z <;> simp_all
    have ih := KeyValues.lookup?_congr hK (fun p hp => hkeys p (List.mem_cons_of_mem _ hp)) hk hx he
    cases y <;> simp [KeyValues.lookup?, hy, hz, ih]

/-- Erasing a key leaves the binding of any key it does not compare equal to. -/
theorem KeyValues.lookup?_erase_of_not_equiv {td : TypeDecls} {kt : Ty}
    (hK : Value.Comparable td kt) :
    ∀ {kvs kvs' : KeyValues} {k x : Value}, (∀ p ∈ kvs, p.1.HasType td kt) →
      k.HasType td kt → x.HasType td kt → ¬Value.Equiv k x →
      KeyValues.erase? kvs k = some kvs' → KeyValues.lookup? kvs' x = KeyValues.lookup? kvs x
  | [], kvs', _, _, _, _, _, _, her => by
    obtain rfl : kvs' = [] := by simpa [KeyValues.erase?] using her.symm
    rfl
  | (a, u) :: kvs, kvs', k, x, hkeys, hk, hx, hne, her => by
    have ha := hkeys (a, u) List.mem_cons_self
    have hkeys' : ∀ p ∈ kvs, p.1.HasType td kt := fun p hp => hkeys p (List.mem_cons_of_mem _ hp)
    obtain ⟨y, hy⟩ := hK a x ha hx
    obtain ⟨z, hz⟩ := hK a k ha hk
    obtain ⟨r, hr⟩ := KeyValues.erase?_of_comparable hK hkeys' hk
    have ih := KeyValues.lookup?_erase_of_not_equiv hK hkeys' hk hx hne hr
    rw [KeyValues.erase?, hz, hr] at her
    cases z with
    | true =>
      obtain rfl : kvs' = r := by simpa using her.symm
      cases y with
      | true =>
        exact absurd (Value.Equiv.trans _ _ _ (Value.Equiv.symm _ _ (Value.equiv_of_beq? hz))
          (Value.equiv_of_beq? hy)) hne
      | false => simp [KeyValues.lookup?, hy, ih]
    | false =>
      obtain rfl : kvs' = (a, u) :: r := by simpa using her.symm
      cases y <;> simp [KeyValues.lookup?, hy, ih]

/-- A lookup after a put finds the new binding at an equal key, else the old binding. -/
theorem KeyValues.lookup?_put_cases {td : TypeDecls} {kt : Ty} (hK : Value.Comparable td kt)
    {kvs kvs' : KeyValues} {k x v : Value} (hkeys : ∀ p ∈ kvs, p.1.HasType td kt)
    (hk : k.HasType td kt) (hx : x.HasType td kt) (herase : KeyValues.erase? kvs k = some kvs') :
    (KeyValues.lookup? ((k, v) :: kvs') x = some (some v) ∧
        KeyValues.lookup? kvs x = KeyValues.lookup? kvs k) ∨
      KeyValues.lookup? ((k, v) :: kvs') x = KeyValues.lookup? kvs x := by
  obtain ⟨b, hb⟩ := hK k x hk hx
  cases b with
  | true =>
    exact .inl ⟨by simp [KeyValues.lookup?, hb],
      KeyValues.lookup?_congr hK hkeys hk hx (Value.equiv_of_beq? hb)⟩
  | false =>
    have hne : ¬Value.Equiv k x := fun h => by
      simpa using (Value.beq?_eq_some_iff k x false hb).mpr h
    refine .inr ?_
    rw [show KeyValues.lookup? ((k, v) :: kvs') x = KeyValues.lookup? kvs' x by
      simp [KeyValues.lookup?, hb]]
    exact KeyValues.lookup?_erase_of_not_equiv hK hkeys hk hx hne herase

/-- The selection `sel` of a file whose state is `fs` is in the pool for its version. -/
def ModifiedFileState.SelectionValid (fs sel : Value) : Prop :=
  ∀ s v t, sel = .option (some s) → s.field? "version" = some v →
    (v = .ind "FileVersion" "Base" [] ∧ fs.field? "baseThreads" = some t) ∨
      (v = .ind "FileVersion" "Current" [] ∧ fs.field? "currentThreads" = some t) →
    ∃ thread ref rootRef, s.field? "thread" = some thread ∧ s.field? "comment" = some ref ∧
      CommentThreads.node? t rootRef = some thread ∧ CommentThread.HasRef t thread ref

/-- Rebinding a file's state to one with the same pools keeps the pool every comment is added to. -/
theorem State.threadsFor?_withFileSelection {td : TypeDecls} {sfvs ffvs mfvs : FieldValues}
    {fkvs fkvs' : KeyValues} {fileRef sel c t : Value}
    (hd : Model.DeclaresTypes td)
    (hfmF : sfvs.lookup "fileManager" = some (.struct "ModifiedFileManager" ffvs))
    (hfsF : ffvs.lookup "state" = some (.hashmap fkvs))
    (hfkeys : ∀ p ∈ fkvs, p.1.HasType td (.struct "ModifiedFileRef"))
    (hfrTy : fileRef.HasType td (.struct "ModifiedFileRef"))
    (hlk : KeyValues.lookup? fkvs fileRef = some (some (.struct "ModifiedFileState" mfvs)))
    (herase : KeyValues.erase? fkvs fileRef = some fkvs')
    (hc : c.HasType td (.struct "Comment"))
    (h : State.threadsFor? (.struct "State" (FieldValues.update sfvs
        [("fileManager", .struct "ModifiedFileManager" (FieldValues.update ffvs
          [("state", .hashmap ((fileRef, .struct "ModifiedFileState"
            (FieldValues.update mfvs [("selectedComment", sel)])) :: fkvs'))]))])) c = some t) :
    State.threadsFor? (.struct "State" sfvs) c = some t := by
  have hcmNew : (Value.struct "State" (FieldValues.update sfvs
      [("fileManager", .struct "ModifiedFileManager" (FieldValues.update ffvs
        [("state", .hashmap ((fileRef, .struct "ModifiedFileState"
          (FieldValues.update mfvs [("selectedComment", sel)])) :: fkvs'))]))])).field?
        "commentManager" = (Value.struct "State" sfvs).field? "commentManager" := by
    cases hl : sfvs.lookup "commentManager" <;> simp [Value.field?, hl, List.lookup]
  have hfmNew : (Value.struct "State" (FieldValues.update sfvs
      [("fileManager", .struct "ModifiedFileManager" (FieldValues.update ffvs
        [("state", .hashmap ((fileRef, .struct "ModifiedFileState"
          (FieldValues.update mfvs [("selectedComment", sel)])) :: fkvs'))]))])).field?
        "fileManager" = some (.struct "ModifiedFileManager" (FieldValues.update ffvs
          [("state", .hashmap ((fileRef, .struct "ModifiedFileState"
            (FieldValues.update mfvs [("selectedComment", sel)])) :: fkvs'))])) := by
    simp [Value.field?, hfmF, List.lookup]
  have hstNew : (Value.struct "ModifiedFileManager" (FieldValues.update ffvs
      [("state", .hashmap ((fileRef, .struct "ModifiedFileState"
        (FieldValues.update mfvs [("selectedComment", sel)])) :: fkvs'))])).field? "state" =
      some (.hashmap ((fileRef, .struct "ModifiedFileState"
        (FieldValues.update mfvs [("selectedComment", sel)])) :: fkvs')) := by
    simp [Value.field?, hfsF, List.lookup]
  have hfmOld : (Value.struct "State" sfvs).field? "fileManager" =
      some (.struct "ModifiedFileManager" ffvs) := hfmF
  have hstOld : (Value.struct "ModifiedFileManager" ffvs).field? "state" =
      some (.hashmap fkvs) := hfsF
  have hpool : ∀ f, f ≠ "selectedComment" → (Value.struct "ModifiedFileState"
      (FieldValues.update mfvs [("selectedComment", sel)])).field? f =
      (Value.struct "ModifiedFileState" mfvs).field? f := by
    intro f hf
    have hf' : (f == "selectedComment") = false := by simpa using hf
    cases hl : mfvs.lookup f <;> simp [Value.field?, hl, List.lookup, hf']
  obtain ⟨loc, hlocF, hlocTy⟩ := Comment.hasType_location hd hc
  rcases CommentLocation.eq_of_hasType hd.commentLocation hlocTy with rfl | ⟨floc, rfl, hflTy⟩
  · simp only [State.threadsFor?, hlocF, hcmNew] at h ⊢
    exact h
  obtain ⟨x, hxF, hxTy⟩ := Value.hasType_field hflTy hd.commentFileLocation
    (f := "fileRef") (t := .struct "ModifiedFileRef") rfl
  obtain ⟨ver, hverF, hverTy⟩ := Value.hasType_field hflTy hd.commentFileLocation
    (f := "version") (t := .ind "FileVersion") rfl
  simp only [State.threadsFor?, hlocF, hxF, hfmNew, hstNew, hfmOld, hstOld] at h ⊢
  rcases KeyValues.lookup?_put_cases (v := .struct "ModifiedFileState"
      (FieldValues.update mfvs [("selectedComment", sel)]))
      hd.comparableModifiedFileRef hfkeys hfrTy hxTy herase with ⟨h1, h2⟩ | h1
  · rw [h1] at h
    rw [h2, hlk]
    rcases FileVersion.eq_of_hasType hd.fileVersion hverTy with rfl | rfl <;>
      simp only [hverF] at h ⊢
    · rwa [hpool _ (by decide)] at h
    · rwa [hpool _ (by decide)] at h
  · rw [h1] at h
    exact h

/-- `withFileSelection` keeps a state well formed when the selection it is given is in the pool for
its version. -/
theorem State.withFileSelection.wellFormed {td : TypeDecls} {gs : Globals}
    {state fileRef fs sel res : Value}
    (hDeclares : Model.Declares td gs) (hWellTyped : Globals.WellTyped td gs)
    (hWF : State.WellFormed td state)
    (hlk : ∀ fm kvs, state.field? "fileManager" = some fm → fm.field? "state" = some (.hashmap kvs) →
      KeyValues.lookup? kvs fileRef = some (some fs))
    (hsel : ModifiedFileState.SelectionValid fs sel)
    (h : State.withFileSelection.Apply td gs [state, fileRef, fs, sel] res) :
    State.WellFormed td res := by
  have hd := hDeclares.toDeclaresTypes
  have hresTy : res.HasType td (.struct "State") :=
    h.hasType hWellTyped (hWellTyped _ _ hDeclares.withFileSelection)
  obtain ⟨hstate, hfrTy, hfsTy, sfvs, ffvs, fkvs, fkvs', mfvs, rfl, hfmF, hfsF, herase, rfl, rfl⟩ :=
    State.withFileSelection.apply_inv hd h
  obtain ⟨ffvs2, fkvs2, hfmF2, hfsF2, hfkeys, -⟩ := State.fileManagerFields hd hstate
  have e1 : ffvs = ffvs2 := by simpa [hfmF] using hfmF2
  subst e1
  have e2 : fkvs = fkvs2 := by simpa [hfsF] using hfsF2
  subst e2
  have hlk' := hlk _ fkvs hfmF hfsF
  obtain ⟨k0, hmem⟩ := KeyValues.mem_of_lookup? hlk'
  have hfmL : sfvs.lookup "fileManager" = some (.struct "ModifiedFileManager" ffvs) := hfmF
  have hother : ∀ f, f ≠ "fileManager" → (Value.struct "State" (FieldValues.update sfvs
      [("fileManager", .struct "ModifiedFileManager" (FieldValues.update ffvs
        [("state", .hashmap ((fileRef, .struct "ModifiedFileState"
          (FieldValues.update mfvs [("selectedComment", sel)])) :: fkvs'))]))])).field? f =
      (Value.struct "State" sfvs).field? f := by
    intro f hf
    have hf' : (f == "fileManager") = false := by simpa using hf
    cases hl : sfvs.lookup f <;> simp [Value.field?, hl, List.lookup, hf']
  -- the file manager and its map, as rebound
  have hfm : ∀ fm kvs, (Value.struct "State" (FieldValues.update sfvs
      [("fileManager", .struct "ModifiedFileManager" (FieldValues.update ffvs
        [("state", .hashmap ((fileRef, .struct "ModifiedFileState"
          (FieldValues.update mfvs [("selectedComment", sel)])) :: fkvs'))]))])).field?
        "fileManager" = some fm → fm.field? "state" = some (.hashmap kvs) →
      kvs = (fileRef, .struct "ModifiedFileState"
        (FieldValues.update mfvs [("selectedComment", sel)])) :: fkvs' := by
    intro fm kvs h1 h2
    simp only [Value.field?, FieldValues.lookup_update, hfmL, List.lookup] at h1
    obtain rfl := Option.some.inj h1.symm
    simpa [Value.field?, List.lookup, hfsF] using h2.symm
  -- the file's pools are as they were
  have hpools : ∀ f, f ≠ "selectedComment" → (Value.struct "ModifiedFileState"
      (FieldValues.update mfvs [("selectedComment", sel)])).field? f =
      (Value.struct "ModifiedFileState" mfvs).field? f := by
    intro f hf
    have hf' : (f == "selectedComment") = false := by simpa using hf
    cases hl : mfvs.lookup f <;> simp [Value.field?, hl, List.lookup, hf']
  have hmemNew : ∀ p ∈ (fileRef, Value.struct "ModifiedFileState"
      (FieldValues.update mfvs [("selectedComment", sel)])) :: fkvs',
      p = (fileRef, .struct "ModifiedFileState"
        (FieldValues.update mfvs [("selectedComment", sel)])) ∨ p ∈ fkvs := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact .inl rfl
    · exact .inr (KeyValues.mem_of_erase? herase hp)
  have hpoolNew : ∀ p ∈ (fileRef, Value.struct "ModifiedFileState"
      (FieldValues.update mfvs [("selectedComment", sel)])) :: fkvs', ∀ t,
      p.2.field? "baseThreads" = some t ∨ p.2.field? "currentThreads" = some t →
      ∃ q ∈ fkvs, q.2.field? "baseThreads" = some t ∨ q.2.field? "currentThreads" = some t := by
    intro p hp t ht
    rcases hmemNew p hp with rfl | hq
    · refine ⟨_, hmem, ?_⟩
      simpa only [hpools _ (by decide : "baseThreads" ≠ "selectedComment"),
        hpools _ (by decide : "currentThreads" ≠ "selectedComment")] using ht
    · exact ⟨p, hq, ht⟩
  -- the pool a comment being edited is added to is as it was
  have hthr : ∀ c t, (Value.struct "State" (FieldValues.update sfvs
      [("fileManager", .struct "ModifiedFileManager" (FieldValues.update ffvs
        [("state", .hashmap ((fileRef, .struct "ModifiedFileState"
          (FieldValues.update mfvs [("selectedComment", sel)])) :: fkvs'))]))])).field?
        "commentBeingEdited" = some (.option (some c)) →
      State.threadsFor? (.struct "State" (FieldValues.update sfvs
        [("fileManager", .struct "ModifiedFileManager" (FieldValues.update ffvs
          [("state", .hashmap ((fileRef, .struct "ModifiedFileState"
            (FieldValues.update mfvs [("selectedComment", sel)])) :: fkvs'))]))])) c = some t →
      State.threadsFor? (.struct "State" sfvs) c = some t := by
    intro c t hc ht
    rw [hother _ (by decide)] at hc
    obtain ⟨w, hw, hwTy⟩ := Value.hasType_field hstate hd.state
      (f := "commentBeingEdited") (t := .option (.struct "Comment")) rfl
    obtain rfl := Option.some.inj (hw.symm.trans hc)
    obtain ⟨_, hcTy, he⟩ := Value.hasType_option_some_iff.mp hwTy
    cases he
    exact State.threadsFor?_withFileSelection hd hfmL hfsF hfkeys hfrTy hlk' herase hcTy ht
  refine ⟨hresTy, fun cm hcm => hWF.commentManager cm (hother "commentManager" (by decide) ▸ hcm),
    fun cm t hcm ht => hWF.topLevel cm t (hother "commentManager" (by decide) ▸ hcm) ht,
    fun fm kvs h1 h2 p hp t ht => ?_, fun c t pid hc ht hp => ?_, fun c t ref hc ht hr => ?_,
    fun ar fm kvs ha h1 h2 => ?_, fun cm fm kvs hcm h1 h2 p hp t ht => ?_,
    fun fm kvs h1 h2 p hp s v t hs hv hpl => ?_,
    fun cm t hcm ht => hWF.topLevelRootsRegistered cm t (hother "commentManager" (by decide) ▸ hcm) ht,
    fun fm kvs refs r h1 h2 h3 hr => ?_⟩
  · obtain rfl := hfm fm kvs h1 h2
    obtain ⟨q, hq, hqt⟩ := hpoolNew p hp t ht
    exact hWF.files _ fkvs hfmF hfsF q hq t hqt
  · exact hWF.parentRegistered c t pid (hother "commentBeingEdited" (by decide) ▸ hc) (hthr c t hc ht) hp
  · exact hWF.editedFresh c t ref (hother "commentBeingEdited" (by decide) ▸ hc) (hthr c t hc ht) hr
  · obtain rfl := hfm fm kvs h1 h2
    have ha0 := hother "activeReviewedFile" (by decide) ▸ ha
    obtain ⟨w, hw⟩ := hWF.activeFileTracked ar _ fkvs ha0 hfmF hfsF
    obtain ⟨av, haF, haTy⟩ := Value.hasType_field hstate hd.state
      (f := "activeReviewedFile") (t := .option (.struct "ModifiedFileRef")) rfl
    obtain rfl := Option.some.inj (haF.symm.trans ha0)
    obtain ⟨_, harTy, he⟩ := Value.hasType_option_some_iff.mp haTy
    cases he
    exact KeyValues.lookup?_put_of_lookup? hd.comparableModifiedFileRef hfkeys harTy hfrTy herase hw
  · obtain rfl := hfm fm kvs h1 h2
    obtain ⟨q, hq, hqt⟩ := hpoolNew p hp t ht
    exact hWF.filePoolsCovered cm _ fkvs (hother "commentManager" (by decide) ▸ hcm) hfmF hfsF q hq t hqt
  · obtain rfl := hfm fm kvs h1 h2
    rcases hmemNew p hp with rfl | hq
    · have hselL : ∃ w, mfvs.lookup "selectedComment" = some w := by
        obtain ⟨w, hw, -⟩ := Value.hasType_field hfsTy hd.modifiedFileState
          (f := "selectedComment") (t := .option (.struct "SelectedComment")) rfl
        exact ⟨w, hw⟩
      obtain ⟨w, hw⟩ := hselL
      have hsF : sel = .option (some s) := by
        simpa [Value.field?, hw, List.lookup] using hs
      refine hsel s v t hsF hv ?_
      simpa only [hpools _ (by decide : "baseThreads" ≠ "selectedComment"),
        hpools _ (by decide : "currentThreads" ≠ "selectedComment")] using hpl
    · exact hWF.selectionsValid _ fkvs hfmF hfsF p hq s v t hs hv hpl
  · obtain rfl := hfm fm kvs h1 h2
    simp only [Value.field?, FieldValues.lookup_update, hfmL, List.lookup] at h1
    obtain rfl := Option.some.inj h1.symm
    have h3' : (Value.struct "ModifiedFileManager" ffvs).field? "modifiedFiles" =
        some (.list refs) := by
      simpa [Value.field?, FieldValues.lookup_update, List.lookup] using h3
    obtain ⟨w, hw⟩ := hWF.filesTracked _ fkvs refs r hfmF hfsF h3' hr
    have hrTy := State.modifiedFiles_hasType hd hstate hfmF h3' r hr
    exact KeyValues.lookup?_put_of_lookup? hd.comparableModifiedFileRef hfkeys hrTy hfrTy herase hw

/-- A file state has one pool per version. -/
theorem ModifiedFileState.pool_unique {fs v t t' : Value}
    (h1 : (v = .ind "FileVersion" "Base" [] ∧ fs.field? "baseThreads" = some t) ∨
      (v = .ind "FileVersion" "Current" [] ∧ fs.field? "currentThreads" = some t))
    (h2 : (v = .ind "FileVersion" "Base" [] ∧ fs.field? "baseThreads" = some t') ∨
      (v = .ind "FileVersion" "Current" [] ∧ fs.field? "currentThreads" = some t')) :
    t' = t := by
  rcases h1 with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;> rcases h2 with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;>
    first | exact Option.some.inj (h3.symm.trans h1) | (simp at h2)

/-- A selection moved within its thread to a comment of the linearized thread stays valid. -/
theorem ModifiedFileState.SelectionValid.of_linearize {td : TypeDecls} {gs : Globals}
    {t cm thread rootRef fs sel1 ver r : Value} {cs refs : List Value}
    (hDeclares : Model.Declares td gs)
    (htWF : CommentThreads.WellFormed td t) (hcmWF : CommentManager.WellFormed td cm)
    (hnode : CommentThreads.node? t rootRef = some thread)
    (hL : CommentThread.linearize.Apply td gs [t, cm, thread] (.list cs))
    (hlen : cs.length = refs.length) (hrefs : ∀ p ∈ cs.zip refs, p.1.field? "ref" = some p.2)
    (hr : r ∈ refs)
    (hver1 : sel1.field? "version" = some ver) (hthr1 : sel1.field? "thread" = some thread)
    (hcom1 : sel1.field? "comment" = some r)
    (hpool : (ver = .ind "FileVersion" "Base" [] ∧ fs.field? "baseThreads" = some t) ∨
      (ver = .ind "FileVersion" "Current" [] ∧ fs.field? "currentThreads" = some t)) :
    ModifiedFileState.SelectionValid fs (.option (some sel1)) := by
  intro s v t' hs hv hpl
  obtain rfl : sel1 = s := by simpa using hs
  obtain rfl : v = ver := Option.some.inj (hv.symm.trans hver1)
  obtain rfl := ModifiedFileState.pool_unique hpool hpl
  obtain ⟨c, hc⟩ := exists_mem_zip_of_mem_right hlen hr
  obtain ⟨-, hsound⟩ := CommentThread.linearize_nodup_sound hDeclares htWF hcmWF thread rootRef cs
    hnode hL
  obtain ⟨r₀, hhas, hget⟩ := hsound c (List.of_mem_zip hc).1
  obtain rfl : r₀ = r := Option.some.inj ((hcmWF.refMatchesKey _ _ hget).symm.trans (hrefs _ hc))
  exact ⟨thread, r₀, rootRef, hthr1, hcom1, hnode, hhas⟩

/-- `CommentRef` values always compare. -/
theorem Model.DeclaresTypes.comparableCommentRef {td : TypeDecls}
    (hd : Model.DeclaresTypes td) : Value.Comparable td (.struct "CommentRef") :=
  Value.comparable_struct hd.commentRef (by decide) (by simp [CommentRef, Value.comparable_string])

/-- Binding a comment in the manager keeps every comment it had. -/
theorem CommentManager.get?_put_of_get? {td : TypeDecls} {cmfvs rest : FieldValues}
    {kvs kvs' : KeyValues} {ref c r c0 : Value} (hd : Model.DeclaresTypes td)
    (hWF : CommentManager.WellFormed td (.struct "CommentManager" cmfvs))
    (hcF : cmfvs.lookup "comments" = some (.hashmap kvs))
    (hrefTy : ref.HasType td (.struct "CommentRef"))
    (herase : KeyValues.erase? kvs ref = some kvs')
    (h : CommentManager.get? (.struct "CommentManager" cmfvs) r = some c0) :
    ∃ c', CommentManager.get? (.struct "CommentManager" (FieldValues.update cmfvs
      (("comments", .hashmap ((ref, c) :: kvs')) :: rest))) r = some c' := by
  obtain ⟨m, hmF, hmTy⟩ := Value.hasType_field hWF.hasType hd.commentManager
    (f := "comments") (t := .hashmap (.struct "CommentRef") (.struct "Comment")) rfl
  obtain rfl : m = .hashmap kvs := Option.some.inj (hmF.symm.trans hcF)
  have hkeys : ∀ p ∈ kvs, p.1.HasType td (.struct "CommentRef") := by
    cases hmTy with
    | hashmap hkeys _ => exact hkeys
  have hl : KeyValues.lookup? kvs r = some (some c0) := by
    simpa [CommentManager.get?, Value.lookupField?, Value.field?, hcF, Option.join_eq_some_iff]
      using h
  have hrTy := KeyValues.keyHasType_of_lookup? (CommentRef.eq_of_beq? hd) hkeys hl
  obtain ⟨c', hc'⟩ := KeyValues.lookup?_put_of_lookup? (v := c) hd.comparableCommentRef hkeys hrTy
    hrefTy herase hl
  exact ⟨c', by simp [CommentManager.get?, Value.lookupField?, Value.field?, hcF, List.lookup, hc']⟩

/-- So does every pool whose nodes it covered. -/
theorem CommentThreads.NodesCovered.put {td : TypeDecls} {cmfvs rest : FieldValues}
    {kvs kvs' : KeyValues} {ref c t : Value} (hd : Model.DeclaresTypes td)
    (hWF : CommentManager.WellFormed td (.struct "CommentManager" cmfvs))
    (hcF : cmfvs.lookup "comments" = some (.hashmap kvs))
    (hrefTy : ref.HasType td (.struct "CommentRef"))
    (herase : KeyValues.erase? kvs ref = some kvs')
    (h : CommentThreads.NodesCovered (.struct "CommentManager" cmfvs) t) :
    CommentThreads.NodesCovered (.struct "CommentManager" (FieldValues.update cmfvs
      (("comments", .hashmap ((ref, c) :: kvs')) :: rest))) t := fun r n hn =>
  let ⟨_, hc0⟩ := h r n hn
  CommentManager.get?_put_of_get? hd hWF hcF hrefTy herase hc0

/-- `selectNextComment` answers on a well-formed state. -/
theorem selectNextComment.apply_exists {td : TypeDecls} {gs : Globals} {state : Value}
    (hDeclares : Model.Declares td gs) (hWellTyped : Globals.WellTyped td gs)
    (hWF : State.WellFormed td state) :
    ∃ v, selectNextComment.Apply td gs [state] v ∧ State.WellFormed td v := by
  have hd := hDeclares.toDeclaresTypes
  have hstate := hWF.hasType
  have hargs : ArgsHaveType td selectNextComment.parameters [state] := .cons "state0" hstate .nil
  obtain ⟨arv, harF, harTy⟩ := Value.hasType_field hstate hd.state
    (f := "activeReviewedFile") (t := .option (.struct "ModifiedFileRef")) rfl
  cases harTy with
  | optionNone =>
    exact ⟨_, .EApply _ hargs (Eval.Yields.optionMatch_none
      (.structGet (.varRef (by yields_lookup)) harF) (.varRef (by yields_lookup))), hWF⟩
  | @optionSome fr _ hfrTy =>
  obtain ⟨ffvs, fkvs, hfmF, hfsF, hfkeys, hfvals⟩ := State.fileManagerFields hd hstate
  obtain ⟨fs, hlk⟩ := hWF.activeFileTracked fr _ fkvs harF hfmF hfsF
  obtain ⟨k', hmem⟩ := KeyValues.mem_of_lookup? hlk
  have hfsTy := hfvals _ hmem
  obtain ⟨selv, hselF, hselTy⟩ := Value.hasType_field hfsTy hd.modifiedFileState
    (f := "selectedComment") (t := .option (.struct "SelectedComment")) rfl
  cases hselTy with
  | optionNone =>
    exact ⟨_, .EApply _ hargs (Eval.Yields.optionMatch_some
      (.structGet (.varRef (by yields_lookup)) harF)
      (.optionMatch_some (.hashmapGet (.structGet (.structGet (.varRef (by yields_lookup)) hfmF)
          (by exact hfsF)) (.varRef (by yields_lookup)) hlk)
        (.optionMatch_none (.structGet (.varRef (by yields_lookup)) hselF)
          (.varRef (by yields_lookup))))), hWF⟩
  | @optionSome sel _ hsTy =>
  obtain ⟨ver, hverF, hverTy⟩ := Value.hasType_field hsTy hd.selectedComment
    (f := "version") (t := .ind "FileVersion") rfl
  obtain ⟨t, hthrApp, hpool⟩ := ModifiedFileState.threadsFor.apply_eval (gs := gs) hd hfsTy hverTy
  have hpoolF : (fk : Value × Value) → fk = (k', fs) →
      fk.2.field? "baseThreads" = some t ∨ fk.2.field? "currentThreads" = some t := by
    rintro _ rfl
    rcases hpool with ⟨-, h⟩ | ⟨-, h⟩
    · exact .inl h
    · exact .inr h
  have htWF := hWF.files _ fkvs hfmF hfsF _ hmem t (hpoolF _ rfl)
  obtain ⟨cmv, hcmF, -⟩ := Value.hasType_field hstate hd.state
    (f := "commentManager") (t := .struct "CommentManager") rfl
  have hcmWF := hWF.commentManager _ hcmF
  have htCov := (hWF.filePoolsCovered _ _ fkvs hcmF hfmF hfsF _ hmem t (hpoolF _ rfl)).1
  obtain ⟨thread, ref, rootRef, hthF, hrefF, hnode, hhas⟩ :=
    hWF.selectionsValid _ fkvs hfmF hfsF _ hmem sel ver t hselF hverF hpool
  obtain ⟨-, sel1, happ⟩ := CommentThreads.nextCommentInThread.progress hDeclares hWellTyped htWF
    hcmWF htCov hsTy hthF hrefF hnode hhas
  have hsel1Ty : sel1.HasType td (.struct "SelectedComment") :=
    happ.hasType hWellTyped (hWellTyped _ _ hDeclares.nextCommentInThread)
  obtain ⟨res, hres⟩ := State.withFileSelection.apply_exists (gs := gs) hd hstate hfrTy hfsTy
    (.optionSome hsel1Ty)
  have hlkAll : ∀ fm kvs, state.field? "fileManager" = some fm →
      fm.field? "state" = some (.hashmap kvs) → KeyValues.lookup? kvs fr = some (some fs) := by
    intro fm kvs h1 h2
    obtain rfl := Option.some.inj (hfmF.symm.trans h1)
    obtain rfl : fkvs = kvs := by simpa [Value.field?, hfsF] using h2
    exact hlk
  obtain ⟨thread', ref', cs, refs, pre, w, post, r, hT, hR, hL, hlen, hrefs, -, -, -, hidx, hver1,
    hthr1, hcom1⟩ := CommentThreads.nextCommentInThread.apply_inv hDeclares happ
  obtain rfl : thread = thread' := Option.some.inj (hthF.symm.trans hT)
  have hselValid : ModifiedFileState.SelectionValid fs (.option (some sel1)) :=
    ModifiedFileState.SelectionValid.of_linearize hDeclares htWF hcmWF hnode hL hlen hrefs
      (Value.mem_of_index? hidx) (hver1.trans hverF) hthr1 hcom1 hpool
  exact ⟨_, .EApply _ hargs (Eval.Yields.optionMatch_some
    (.structGet (.varRef (by yields_lookup)) harF)
    (.optionMatch_some (.hashmapGet (.structGet (.structGet (.varRef (by yields_lookup)) hfmF)
        (by exact hfsF)) (.varRef (by yields_lookup)) hlk)
      (.optionMatch_some (.structGet (.varRef (by yields_lookup)) hselF)
        (.let_ (.app_global (by yields_lookup using hDeclares.threadsFor) (by yields_lookup)
            (.cons (.varRef (by yields_lookup))
              (.cons (.structGet (.varRef (by yields_lookup)) hverF) .nil)) hthrApp)
          (.let_ (.app_global (by yields_lookup using hDeclares.nextCommentInThread)
              (by yields_lookup)
              (.cons (.varRef (by yields_lookup)) (.cons (.structGet (.varRef (by yields_lookup))
                hcmF) (.cons (.varRef (by yields_lookup)) .nil))) happ)
            (.app_global (by yields_lookup using hDeclares.withFileSelection) (by yields_lookup)
              (.cons (.varRef (by yields_lookup)) (.cons (.varRef (by yields_lookup))
                (.cons (.varRef (by yields_lookup))
                  (.cons (.optionSome (.varRef (by yields_lookup))) .nil)))) hres)))))),
    State.withFileSelection.wellFormed hDeclares hWellTyped hWF hlkAll hselValid hres⟩

/-- `ThreadLocation.compare` answers a `bool` on any two locations. -/
theorem ThreadLocation.compare.apply_exists {td : TypeDecls} {gs : Globals} {a b : Value}
    (hd : Model.DeclaresTypes td)
    (ha : a.HasType td (.ind "ThreadLocation")) (hb : b.HasType td (.ind "ThreadLocation")) :
    ∃ r : Bool, ThreadLocation.compare.Apply td gs [a, b] (.bool r) := by
  have hargs : ArgsHaveType td ThreadLocation.compare.parameters [a, b] :=
    .cons "loc1" ha (.cons "loc2" hb .nil)
  rcases ThreadLocation.eq_of_hasType hd.threadLocation ha with rfl | ⟨n1, rfl⟩
  · exact ⟨_, .EApply _ hargs (Eval.Yields.indMatch (.varRef (by yields_lookup)) rfl
      Eval.Yields.boolLit)⟩
  rcases ThreadLocation.eq_of_hasType hd.threadLocation hb with rfl | ⟨n2, rfl⟩
  · exact ⟨_, .EApply _ hargs (Eval.Yields.indMatch (.varRef (by yields_lookup)) rfl
      (.indMatch (.varRef (by yields_lookup)) rfl Eval.Yields.boolLit))⟩
  · exact ⟨_, .EApply _ hargs (Eval.Yields.indMatch (.varRef (by yields_lookup)) rfl
      (.indMatch (.varRef (by yields_lookup)) rfl
        (.le (.varRef (by yields_lookup)) (.varRef (by yields_lookup)) rfl)))⟩

/-- A node the pool holds, as the lookup `commentTreeNodes[ref]` runs. -/
theorem CommentThreads.lookup?_of_node?' {threads ref node : Value} {kvs : KeyValues}
    (hfield : threads.field? "commentTreeNodes" = some (.hashmap kvs))
    (h : CommentThreads.node? threads ref = some node) :
    KeyValues.lookup? kvs ref = some (some node) := by
  simp only [CommentThreads.node?, Value.lookupField?, hfield] at h
  simpa [Option.join_eq_some_iff] using h

/-- `sortThreadLists` answers on roots that each have an `int` timestamp and a node, and returns
nodes of the pool. -/
theorem CommentThreads.asAlist.sortThreadLists.apply_exists {td : TypeDecls} {gs : Globals}
    {threads manager loc : Value} {roots : List Value}
    (hd : Model.DeclaresTypes td)
    (hThreadsWF : CommentThreads.WellFormed td threads)
    (hManager : manager.HasType td (.struct "CommentManager"))
    (hloc : loc.HasType td (.ind "ThreadLocation"))
    (hroots : ∀ c ∈ roots, c.HasType td (.struct "Comment") ∧
      (∃ i : Int, c.field? "createdTimestamp" = some (.int i)) ∧
      ∃ r node, c.field? "ref" = some r ∧ CommentThreads.node? threads r = some node) :
    ∃ ts, CommentThreads.asAlist.sortThreadLists.Apply td gs
        [threads, manager, .tuple [loc, .list roots]] (.tuple [loc, .list ts]) ∧
      ∀ t ∈ ts, ∃ r, CommentThreads.node? threads r = some t := by
  obtain ⟨mv, hmF, hmTy⟩ := Value.hasType_field hThreadsWF.hasType hd.commentThreads
    (f := "commentTreeNodes") (t := .hashmap (.struct "CommentRef") (.struct "CommentThread")) rfl
  obtain ⟨kvs, rfl⟩ := Value.eq_hashmap_of_hasType hmTy
  have hrootsTy : (Value.list roots).HasType td (.list (.struct "Comment")) :=
    .list fun c hc => (hroots c hc).1
  have hargs : ArgsHaveType td CommentThreads.asAlist.sortThreadLists.parameters
      [threads, manager, .tuple [loc, .list roots]] :=
    .cons "threads" hThreadsWF.hasType (.cons "manager" hManager
      (.cons "commentThreadRoots" (Value.hasType_tuple2 hloc hrootsTy) .nil))
  -- the keys the sort reads, one per root
  obtain ⟨ks, hklen, hks⟩ := exists_zip_of_forall_exists (l := roots)
    (P := fun (c k : Value) => ∃ i : Int, k = .int i ∧ c.field? "createdTimestamp" = some (.int i))
    fun c hc => by
      obtain ⟨i, hi⟩ := (hroots c hc).2.1
      exact ⟨_, i, rfl, hi⟩
  -- the node each sorted root resolves to
  obtain ⟨ts, htlen, hts⟩ := exists_zip_of_forall_exists
    (l := (Value.sortByKey (roots.zip ks)).map Prod.fst)
    (P := fun (c t : Value) => ∃ r, c.field? "ref" = some r ∧ CommentThreads.node? threads r = some t)
    fun c hc => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
      obtain ⟨r, node, hr, hn⟩ := (hroots p.1 (List.of_mem_zip (Value.mem_sortByKey.mp hp)).1).2.2
      exact ⟨node, r, hr, hn⟩
  refine ⟨ts, .EApply _ hargs ?_, fun t ht => ?_⟩
  · refine Eval.Yields.let_ (Eval.listSortOn_intro
      (Eval.Yields.tupleGet (.varRef (by yields_lookup)) rfl) Eval.Yields.lam hklen
      (fun p hp => .cons "c" (hroots p.1 (List.of_mem_zip hp).1).1 .nil)
      (fun p hp => by
        obtain ⟨i, hk, hi⟩ := hks p hp
        rw [hk]
        exact Eval.Yields.structGet (.varRef (by yields_lookup)) hi)
      (fun k hk k' hk' => by
        obtain ⟨c, hc⟩ := exists_mem_zip_of_mem_right hklen hk
        obtain ⟨c', hc'⟩ := exists_mem_zip_of_mem_right hklen hk'
        obtain ⟨i, hi, -⟩ := hks _ hc
        obtain ⟨j, hj, -⟩ := hks _ hc'
        simp only at hi hj
        subst hi hj
        simp [Value.cmp?])) ?_
    refine .let_ .lam ?_
    refine .let_ (.listMap (.varRef (by yields_lookup)) (.varRef (by yields_lookup)) htlen
      fun p hp => ⟨?_, ?_⟩) ?_
    · obtain ⟨q, hq, hqe⟩ := List.mem_map.mp (List.of_mem_zip hp).1
      rw [← hqe]
      exact .cons "c" (hroots q.1 (List.of_mem_zip (Value.mem_sortByKey.mp hq)).1).1 .nil
    · obtain ⟨r, hr, hn⟩ := hts p hp
      exact .optionMatch_some (.hashmapGet (.structGet (.varRef (by yields_lookup)) hmF)
        (.structGet (.varRef (by yields_lookup)) hr) (CommentThreads.lookup?_of_node?' hmF hn))
        (.varRef (by yields_lookup))
    · exact .tupleNew (.cons (.tupleGet (.varRef (by yields_lookup)) rfl)
        (.cons (.varRef (by yields_lookup)) .nil))
  · obtain ⟨c, hc⟩ := exists_mem_zip_of_mem_right htlen ht
    obtain ⟨r, -, hn⟩ := hts _ hc
    exact ⟨r, hn⟩

/-- A sort by a comparison has a value when the comparison answers a `bool` at every pair. -/
theorem Eval.Yields.existsQ_listSortBy {td : TypeDecls} {env : Env} {e f : Expression}
    {vs : List Value} {cb : Bindings} {cg : Globals} {ps : Context} {body : Expression}
    {Q : Value → Prop}
    (he : Eval.Yields td env e (.list vs)) (hf : Eval.Yields td env f (.closure cb cg ps body))
    (hcall : ∀ a ∈ vs, ∀ b ∈ vs, ArgsHaveType td ps [a, b] ∧
      ∃ r : Bool, Eval.Yields td (Env.extend ⟨cb, cg⟩ ps [a, b]) body (.bool r))
    (hQ : ∀ vs', (∀ x, x ∈ vs' ↔ x ∈ vs) → Q (.list vs')) :
    ∃ v, Eval.Yields td env (.prim (.builtin .listSortBy) [] [e, f]) v ∧ Q v := by
  classical
  let cmp : Value → Value → Bool := fun a b =>
    if h : a ∈ vs ∧ b ∈ vs then Classical.choose (hcall a h.1 b h.2).2 else false
  refine ⟨_, Eval.Yields.listSortBy (cmp := cmp) he hf fun a ha b hb => ⟨(hcall a ha b hb).1, ?_⟩,
    hQ _ fun x => Value.mem_sortWith⟩
  have := Classical.choose_spec (hcall a ha b hb).2
  simpa [cmp, ha, hb] using this

/-- What `asAlist` answers with: one group per location, each a location beside nodes of the pool. -/
def CommentThreads.Groups (td : TypeDecls) (threads : Value) (groups : List Value) : Prop :=
  ∀ g ∈ groups, ∃ loc ts, g = .tuple [loc, .list ts] ∧ loc.HasType td (.ind "ThreadLocation") ∧
    ∀ t ∈ ts, ∃ r, CommentThreads.node? threads r = some t

/-- `asAlist` answers when the pool's roots are registered and its nodes covered by the manager. -/
theorem CommentThreads.asAlist.apply_exists {td : TypeDecls} {gs : Globals}
    {threads manager : Value}
    (hDeclares : Model.Declares td gs)
    (hThreadsWF : CommentThreads.WellFormed td threads)
    (hManagerWF : CommentManager.WellFormed td manager)
    (hCovered : CommentThreads.NodesCovered manager threads)
    (hRoots : CommentThreads.RootsRegistered threads) :
    ∃ groups, CommentThreads.asAlist.Apply td gs [threads, manager] (.list groups) ∧
      CommentThreads.Groups td threads groups := by
  have hd := hDeclares.toDeclaresTypes
  obtain ⟨rv, hrF, hrTy⟩ := Value.hasType_field hThreadsWF.hasType hd.commentThreads
    (f := "locationRoots") (t := .hashmap (.ind "ThreadLocation") (.list (.struct "CommentRef"))) rfl
  obtain ⟨kvs, rfl⟩ := Value.eq_hashmap_of_hasType hrTy
  have hkTy : ∀ p ∈ kvs, p.1.HasType td (.ind "ThreadLocation") := by
    cases hrTy with | hashmap hk _ => exact hk
  have hvTy : ∀ p ∈ kvs, p.2.HasType td (.list (.struct "CommentRef")) := by
    cases hrTy with | hashmap _ hv => exact hv
  -- each root ref resolves to a comment, with what `sortThreadLists` needs of it
  have hcomment : ∀ r ∈ KeyValues.listItems kvs, r.HasType td (.struct "CommentRef") →
      ∃ c, CommentManager.get? manager r = some c ∧ c.HasType td (.struct "Comment") ∧
        (∃ i : Int, c.field? "createdTimestamp" = some (.int i)) ∧
        ∃ r' node, c.field? "ref" = some r' ∧ CommentThreads.node? threads r' = some node := by
    intro r hr _
    obtain ⟨node, hnode⟩ := hRoots kvs hrF r hr
    obtain ⟨c, hc⟩ := hCovered r node hnode
    exact ⟨c, hc, CommentManager.hasType_get? hd hManagerWF hc,
      CommentManager.timestampIsInt hd hManagerWF hc,
      r, node, hManagerWF.refMatchesKey r c hc, hnode⟩
  -- the located root comments, one entry per binding
  obtain ⟨lrc, hlen1, hlrc⟩ := exists_zip_of_forall_exists
    (l := kvs.map fun p => Value.tuple [p.1, p.2])
    (P := fun (e out : Value) => ∃ loc refs cs, e = .tuple [loc, .list refs] ∧
      out = .tuple [loc, .list cs] ∧ loc.HasType td (.ind "ThreadLocation") ∧
      refs.length = cs.length ∧ ∀ q ∈ refs.zip cs, q.1.HasType td (.struct "CommentRef") ∧
        CommentManager.get? manager q.1 = some q.2 ∧ q.2.HasType td (.struct "Comment") ∧
        (∃ i : Int, q.2.field? "createdTimestamp" = some (.int i)) ∧
        ∃ r' node, q.2.field? "ref" = some r' ∧ CommentThreads.node? threads r' = some node)
    fun e he => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
      obtain ⟨refs, hrefs, hrefsTy⟩ := Value.eq_list_of_hasType (hvTy p hp)
      obtain ⟨cs, hclen, hcs⟩ := exists_zip_of_forall_exists (l := refs)
        (P := fun (r c : Value) => r.HasType td (.struct "CommentRef") ∧
          CommentManager.get? manager r = some c ∧ c.HasType td (.struct "Comment") ∧
          (∃ i : Int, c.field? "createdTimestamp" = some (.int i)) ∧
          ∃ r' node, c.field? "ref" = some r' ∧ CommentThreads.node? threads r' = some node)
        fun r hr => by
          have hrItem : r ∈ KeyValues.listItems kvs :=
            List.mem_flatMap.mpr ⟨p, hp, by simpa [hrefs] using hr⟩
          obtain ⟨c, h1, h2, h3, h4⟩ := hcomment r hrItem (hrefsTy r hr)
          exact ⟨c, hrefsTy r hr, h1, h2, h3, h4⟩
      exact ⟨_, p.1, refs, cs, by rw [hrefs], rfl, hkTy p hp, hclen, hcs⟩
  -- the groups `sortThreadLists` answers with, one per entry
  obtain ⟨groups, hlen2, hgroups⟩ := exists_zip_of_forall_exists (l := lrc)
    (P := fun (out g : Value) => (out.HasType td (.tuple [.ind "ThreadLocation",
          .list (.struct "Comment")]) ∧
        CommentThreads.asAlist.sortThreadLists.Apply td gs [threads, manager, out] g) ∧
      ∃ loc ts, g = .tuple [loc, .list ts] ∧ loc.HasType td (.ind "ThreadLocation") ∧
        ∀ t ∈ ts, ∃ r, CommentThreads.node? threads r = some t)
    fun out hout => by
      obtain ⟨e, he⟩ := exists_mem_zip_of_mem_right hlen1 hout
      obtain ⟨loc, refs, cs, -, rfl, hlocTy, hclen, hcs⟩ := hlrc _ he
      obtain ⟨ts, happ, hts⟩ := CommentThreads.asAlist.sortThreadLists.apply_exists (gs := gs)
        hd hThreadsWF hManagerWF.hasType hlocTy (roots := cs) fun c hc => by
          obtain ⟨r, hrc⟩ := exists_mem_zip_of_mem_right hclen hc
          obtain ⟨-, -, h2, h3, h4⟩ := hcs _ hrc
          exact ⟨h2, h3, h4⟩
      have hcsTy : (Value.list cs).HasType td (.list (.struct "Comment")) := .list fun c hc => by
        obtain ⟨r, hrc⟩ := exists_mem_zip_of_mem_right hclen hc
        exact (hcs _ hrc).2.2.1
      exact ⟨_, ⟨Value.hasType_tuple2 hlocTy hcsTy, happ⟩, loc, ts, rfl, hlocTy, hts⟩
  have hGroups : CommentThreads.Groups td threads groups := fun g hg => by
    obtain ⟨out, hout⟩ := exists_mem_zip_of_mem_right hlen2 hg
    exact (hgroups _ hout).2
  have hargs : ArgsHaveType td CommentThreads.asAlist.parameters [threads, manager] :=
    .cons "threads" hThreadsWF.hasType (.cons "manager" hManagerWF.hasType .nil)
  suffices h : ∃ v, Eval.Yields td (CommentThreads.asAlist.callEnv gs [threads, manager])
      CommentThreads.asAlist.body v ∧ ∃ l, v = .list l ∧ CommentThreads.Groups td threads l by
    obtain ⟨v, hv, l, rfl, hl⟩ := h
    exact ⟨l, .EApply _ hargs hv, hl⟩
  refine Eval.Yields.existsQ_let_ Eval.Yields.lam ?_
  refine Eval.Yields.existsQ_let_ Eval.Yields.lam ?_
  refine Eval.Yields.existsQ_let_ (.listMap (.hashmapToList (.structGet (.varRef (by yields_lookup))
    hrF)) (.varRef (by yields_lookup)) hlen1 fun q hq => ?_) ?_
  · obtain ⟨loc, refs, cs, he, hout, hlocTy, hclen, hcs⟩ := hlrc q hq
    have hrefsTy : (Value.list refs).HasType td (.list (.struct "CommentRef")) := .list fun r hr => by
      obtain ⟨c, hrc⟩ := exists_mem_zip_of_mem_left hclen hr
      exact (hcs _ hrc).1
    rw [he, hout]
    refine ⟨.cons "entry" (Value.hasType_tuple2 hlocTy hrefsTy) .nil, ?_⟩
    refine .let_ (.tupleGet (.varRef (by yields_lookup)) rfl)
      (.let_ (.tupleGet (.varRef (by yields_lookup)) rfl)
        (.let_ (.listMap (.varRef (by yields_lookup)) (.varRef (by yields_lookup)) hclen
          fun q' hq' => ⟨.cons "commentRef" (hcs q' hq').1 .nil, ?_⟩)
          (.tupleNew (.cons (.varRef (by yields_lookup)) (.cons (.varRef (by yields_lookup)) .nil)))))
    exact .optionMatch_some (.app_global (by yields_lookup using hDeclares.get) (by yields_lookup)
      (.cons (.varRef (by yields_lookup)) (.cons (.varRef (by yields_lookup)) .nil))
      (CommentManager.get.apply_of_get? hManagerWF.hasType (hcs q' hq').1 (hcs q' hq').2.1))
      (.varRef (by yields_lookup))
  refine Eval.Yields.existsQ_let_ Eval.Yields.lam ?_
  refine Eval.Yields.existsQ_let_ (.listMap (.varRef (by yields_lookup))
    (.varRef (by yields_lookup)) hlen2 fun q hq => ?_) ?_
  · obtain ⟨⟨hqTy, happ⟩, -⟩ := hgroups q hq
    exact ⟨.cons "locatedThreads" hqTy .nil,
      .app_global (by yields_lookup using hDeclares.sortThreadLists) (by yields_lookup)
        (.cons (.varRef (by yields_lookup)) (.cons (.varRef (by yields_lookup))
          (.cons (.varRef (by yields_lookup)) .nil))) happ⟩
  refine Eval.Yields.existsQ_listSortBy (.varRef (by yields_lookup)) Eval.Yields.lam
    (fun a ha b hb => ?_) fun sorted hmem => ⟨sorted, rfl, fun g hg => hGroups g ((hmem g).mp hg)⟩
  obtain ⟨la, tsa, rfl, hla, htsa⟩ := hGroups a ha
  obtain ⟨lb, tsb, rfl, hlb, htsb⟩ := hGroups b hb
  have hts : ∀ ts : List Value, (∀ t ∈ ts, ∃ r, CommentThreads.node? threads r = some t) →
      (Value.list ts).HasType td (.list (.struct "CommentThread")) := fun ts h => .list fun t ht => by
    obtain ⟨r, hr⟩ := h t ht
    exact CommentThreads.hasType_node? hd hThreadsWF hr
  obtain ⟨r, happ⟩ := ThreadLocation.compare.apply_exists (gs := gs) hd hla hlb
  exact ⟨.cons "lt1" (Value.hasType_tuple2 hla (hts tsa htsa))
      (.cons "lt2" (Value.hasType_tuple2 hlb (hts tsb htsb)) .nil), r,
    .app_global (by yields_lookup using hDeclares.compare) (by yields_lookup)
      (.cons (.tupleGet (.varRef (by yields_lookup)) rfl)
        (.cons (.tupleGet (.varRef (by yields_lookup)) rfl) .nil)) happ⟩

/-- `toThreadsOrdered` answers under `asAlist`'s hypotheses, with nodes of the pool. -/
theorem CommentThreads.toThreadsOrdered.apply_exists {td : TypeDecls} {gs : Globals}
    {threads manager : Value}
    (hDeclares : Model.Declares td gs)
    (hThreadsWF : CommentThreads.WellFormed td threads)
    (hManagerWF : CommentManager.WellFormed td manager)
    (hCovered : CommentThreads.NodesCovered manager threads)
    (hRoots : CommentThreads.RootsRegistered threads) :
    ∃ ts, CommentThreads.toThreadsOrdered.Apply td gs [threads, manager] (.list ts) ∧
      ∀ t ∈ ts, ∃ r, CommentThreads.node? threads r = some t := by
  have hd := hDeclares.toDeclaresTypes
  obtain ⟨groups, happ, hgroups⟩ :=
    CommentThreads.asAlist.apply_exists hDeclares hThreadsWF hManagerWF hCovered hRoots
  obtain ⟨tss, hlen, htss⟩ := exists_zip_of_forall_exists (l := groups)
    (P := fun (g : Value) (ts : List Value) => ∃ loc, g = .tuple [loc, .list ts] ∧
      loc.HasType td (.ind "ThreadLocation") ∧ ∀ t ∈ ts, ∃ r, CommentThreads.node? threads r = some t)
    fun g hg => by
      obtain ⟨loc, ts, rfl, hloc, hts⟩ := hgroups g hg
      exact ⟨ts, loc, rfl, hloc, hts⟩
  refine ⟨tss.flatten, .EApply _ (.cons "threads" hThreadsWF.hasType
    (.cons "manager" hManagerWF.hasType .nil)) ?_, fun t ht => ?_⟩
  · refine Eval.Yields.listFlatMap (.app_global (by yields_lookup using hDeclares.asAlist) (by yields_lookup)
      (.cons (.varRef (by yields_lookup)) (.cons (.varRef (by yields_lookup)) .nil)) happ)
      Eval.Yields.lam hlen fun p hp => ?_
    obtain ⟨loc, he, hloc, hts⟩ := htss p hp
    rw [he]
    refine ⟨.cons "locThreads" (Value.hasType_tuple2 hloc (.list fun t ht => ?_)) .nil,
      .tupleGet (.varRef (by yields_lookup)) rfl⟩
    obtain ⟨r, hr⟩ := hts t ht
    exact CommentThreads.hasType_node? hd hThreadsWF hr
  · obtain ⟨ts, hts, htm⟩ := List.mem_flatten.mp ht
    obtain ⟨g, hg⟩ := exists_mem_zip_of_mem_right hlen hts
    obtain ⟨-, -, -, h⟩ := htss _ hg
    exact h t htm

/-- A conditional has a value when the branch its condition picks does. -/
theorem Eval.Yields.exists_ite {td : TypeDecls} {env : Env} {c thn els : Expression} {b : Bool}
    (hc : Eval.Yields td env c (.bool b)) (ht : b = true → ∃ v, Eval.Yields td env thn v)
    (he : b = false → ∃ v, Eval.Yields td env els v) : ∃ v, Eval.Yields td env (.ite c thn els) v := by
  cases b with
  | false => obtain ⟨v, hv⟩ := he rfl; exact ⟨v, Eval.EIteFalse _ _ _ hc hv⟩
  | true => obtain ⟨v, hv⟩ := ht rfl; exact ⟨v, Eval.EIteTrue _ _ _ hc hv⟩

/-- A search whose predicate answers everywhere either finds nothing or finds an index in range. -/
theorem Eval.Yields.listFindIndex_cases {td : TypeDecls} {env : Env} {e f : Expression}
    {vs : List Value} {cb : Bindings} {cg : Globals} {ps : Context} {body : Expression}
    (he : Eval.Yields td env e (.list vs)) (hf : Eval.Yields td env f (.closure cb cg ps body))
    (hall : ∀ u ∈ vs, ArgsHaveType td ps [u] ∧
      ∃ b, Eval.Yields td (Env.extend ⟨cb, cg⟩ ps [u]) body (.bool b)) :
    Eval.Yields td env (.prim (.builtin .listFindIndex) [] [e, f]) (.option none) ∨
      ∃ i : Nat, i < vs.length ∧
        Eval.Yields td env (.prim (.builtin .listFindIndex) [] [e, f])
          (.option (some (.int (i : Int)))) := by
  have split : ∀ ws : List Value, (∀ u ∈ ws, u ∈ vs) →
      (∀ u ∈ ws, Eval.Yields td (Env.extend ⟨cb, cg⟩ ps [u]) body (.bool false)) ∨
      ∃ pre w post, ws = pre ++ w :: post ∧
        (∀ u ∈ pre, Eval.Yields td (Env.extend ⟨cb, cg⟩ ps [u]) body (.bool false)) ∧
        Eval.Yields td (Env.extend ⟨cb, cg⟩ ps [w]) body (.bool true) := by
    intro ws
    induction ws with
    | nil => intro _; exact .inl (by simp)
    | cons x ws ih =>
      intro hsub
      obtain ⟨b, hb⟩ := (hall x (hsub x List.mem_cons_self)).2
      cases b with
      | true => exact .inr ⟨[], x, ws, rfl, by simp, hb⟩
      | false =>
        rcases ih (fun u hu => hsub u (List.mem_cons_of_mem _ hu)) with h |
            ⟨pre, w, post, rfl, hpre, hw⟩
        · exact .inl fun u hu => by
            rcases List.mem_cons.mp hu with rfl | hu
            · exact hb
            · exact h u hu
        · refine .inr ⟨x :: pre, w, post, rfl, fun u hu => ?_, hw⟩
          rcases List.mem_cons.mp hu with rfl | hu
          · exact hb
          · exact hpre u hu
  rcases split vs (fun _ h => h) with h | ⟨pre, w, post, rfl, hpre, hw⟩
  · exact .inl (Eval.Yields.listFindIndex_notFound he hf fun u hu => ⟨(hall u hu).1, h u hu⟩)
  · exact .inr ⟨pre.length, by simp, Eval.Yields.listFindIndex_found he hf
      (fun u hu => ⟨(hall u (by simp [hu])).1, hpre u hu⟩) (hall w (by simp)).1 hw⟩

/-- A match on a search has a value when both of its cases do, the found one at any index in range. -/
theorem Eval.Yields.exists_optionMatch_findIndex {td : TypeDecls} {env : Env} {e f : Expression}
    {vs : List Value} {cb : Bindings} {cg : Globals} {ps : Context} {body : Expression}
    {nbody sbody : Expression} {x : String}
    (he : Eval.Yields td env e (.list vs)) (hf : Eval.Yields td env f (.closure cb cg ps body))
    (hall : ∀ u ∈ vs, ArgsHaveType td ps [u] ∧
      ∃ b, Eval.Yields td (Env.extend ⟨cb, cg⟩ ps [u]) body (.bool b))
    (hn : ∃ v, Eval.Yields td env nbody v)
    (hs : ∀ i : Nat, i < vs.length →
      ∃ v, Eval.Yields td ⟨(x, .int (i : Int)) :: env.bindings, env.globals⟩ sbody v) :
    ∃ v, Eval.Yields td env
      (.optionMatch (.prim (.builtin .listFindIndex) [] [e, f]) nbody x sbody) v := by
  rcases Eval.Yields.listFindIndex_cases he hf hall with hnone | ⟨i, hi, hsome⟩
  · obtain ⟨v, hv⟩ := hn
    exact ⟨v, .optionMatch_none hnone hv⟩
  · obtain ⟨v, hv⟩ := hs i hi
    exact ⟨v, .optionMatch_some hsome hv⟩

/-- `exists_optionMatch_findIndex` carrying a property of the value out. -/
theorem Eval.Yields.existsQ_optionMatch_findIndex {td : TypeDecls} {env : Env}
    {e f : Expression} {vs : List Value} {cb : Bindings} {cg : Globals} {ps : Context}
    {body : Expression} {nbody sbody : Expression} {x : String} {Q : Value → Prop}
    (he : Eval.Yields td env e (.list vs)) (hf : Eval.Yields td env f (.closure cb cg ps body))
    (hall : ∀ u ∈ vs, ArgsHaveType td ps [u] ∧
      ∃ b, Eval.Yields td (Env.extend ⟨cb, cg⟩ ps [u]) body (.bool b))
    (hn : ∃ v, Eval.Yields td env nbody v ∧ Q v)
    (hs : ∀ i : Nat, i < vs.length →
      ∃ v, Eval.Yields td ⟨(x, .int (i : Int)) :: env.bindings, env.globals⟩ sbody v ∧ Q v) :
    ∃ v, Eval.Yields td env
      (.optionMatch (.prim (.builtin .listFindIndex) [] [e, f]) nbody x sbody) v ∧ Q v := by
  rcases Eval.Yields.listFindIndex_cases he hf hall with hnone | ⟨i, hi, hsome⟩
  · obtain ⟨v, hv, hq⟩ := hn
    exact ⟨v, .optionMatch_none hnone hv, hq⟩
  · obtain ⟨v, hv, hq⟩ := hs i hi
    exact ⟨v, .optionMatch_some hsome hv, hq⟩

/-- No selection, or the root comment of a thread of the pool at the version asked for. -/
def CommentThreads.SelectsThreadIn (threads version v : Value) : Prop :=
  v = .option none ∨ ∃ w t r a, v = .option (some w) ∧ CommentThreads.node? threads r = some t ∧
    t.field? "value" = some a ∧ w.field? "version" = some version ∧
    w.field? "thread" = some t ∧ w.field? "comment" = some a

/-- Such a selection is valid for a file whose pool for `version` is `threads`. -/
theorem CommentThreads.SelectsThreadIn.selectionValid {threads version sel fs : Value}
    (hq : CommentThreads.SelectsThreadIn threads version sel)
    (hpool : (version = .ind "FileVersion" "Base" [] ∧ fs.field? "baseThreads" = some threads) ∨
      (version = .ind "FileVersion" "Current" [] ∧
        fs.field? "currentThreads" = some threads)) :
    ModifiedFileState.SelectionValid fs sel := by
  intro s v t' hs hv hpl
  rcases hq with rfl | ⟨w, th, r, a, rfl, hr, ha, hver, hth, hcom⟩
  · cases hs
  obtain rfl : w = s := by simpa using hs
  obtain rfl : v = version := Option.some.inj (hv.symm.trans hver)
  obtain rfl := ModifiedFileState.pool_unique hpool hpl
  exact ⟨th, a, r, hth, hcom, hr, .root ha⟩

/-- What `nextThread` and `previousThread` need of the threads `toThreadsOrdered` answers with and of
the selection. -/
theorem CommentThreads.thread.facts {td : TypeDecls} {threads selection : Value}
    {ts : List Value} (hd : Model.DeclaresTypes td)
    (hThreadsWF : CommentThreads.WellFormed td threads)
    (hts : ∀ t ∈ ts, ∃ r, CommentThreads.node? threads r = some t)
    (hSelection : selection.HasType td (.struct "SelectedComment")) :
    (∀ t ∈ ts, t.HasType td (.struct "CommentThread")) ∧
    (∀ t ∈ ts, ∃ x, t.field? "value" = some x ∧ x.HasType td (.struct "CommentRef")) ∧
    ∃ sv sth sref, selection.field? "version" = some sv ∧ sv.HasType td (.ind "FileVersion") ∧
      selection.field? "thread" = some sth ∧ sth.field? "value" = some sref ∧
      sref.HasType td (.struct "CommentRef") := by
  have htTy : ∀ t ∈ ts, t.HasType td (.struct "CommentThread") := fun t ht => by
    obtain ⟨r, hr⟩ := hts t ht
    exact CommentThreads.hasType_node? hd hThreadsWF hr
  refine ⟨htTy, fun t ht => Value.hasType_field (htTy t ht) hd.commentThread
    (f := "value") (t := .struct "CommentRef") rfl, ?_⟩
  obtain ⟨sv, hsvF, hsvTy⟩ := Value.hasType_field hSelection hd.selectedComment
    (f := "version") (t := .ind "FileVersion") rfl
  obtain ⟨sth, hsthF, hsthTy⟩ := Value.hasType_field hSelection hd.selectedComment
    (f := "thread") (t := .struct "CommentThread") rfl
  obtain ⟨sref, hsrefF, hsrefTy⟩ := Value.hasType_field hsthTy hd.commentThread
    (f := "value") (t := .struct "CommentRef") rfl
  exact ⟨sv, sth, sref, hsvF, hsvTy, hsthF, hsrefF, hsrefTy⟩

/-- The search `nextThread` and `previousThread` run answers at every thread. -/
theorem CommentThreads.thread.search_answers {td : TypeDecls} {ts : List Value}
    {selection sth sref : Value} {cb : Bindings} {cg : Globals} (hd : Model.DeclaresTypes td)
    (htTy : ∀ t ∈ ts, t.HasType td (.struct "CommentThread"))
    (htVal : ∀ t ∈ ts, ∃ x, t.field? "value" = some x ∧ x.HasType td (.struct "CommentRef"))
    (hsthF : selection.field? "thread" = some sth) (hsrefF : sth.field? "value" = some sref)
    (hsrefTy : sref.HasType td (.struct "CommentRef"))
    (hsel : ∀ u, (Env.extend ⟨cb, cg⟩ [("thread", .struct "CommentThread")] [u]).lookup
      "selection" = some selection) :
    ∀ u ∈ ts, ArgsHaveType td [("thread", .struct "CommentThread")] [u] ∧
      ∃ b, Eval.Yields td (Env.extend ⟨cb, cg⟩ [("thread", .struct "CommentThread")] [u])
        (.equals (.structGet (.varRef "thread") "value")
          (.structGet (.structGet (.varRef "selection") "thread") "value")) (.bool b) := by
  intro u hu
  obtain ⟨x, hx, hxTy⟩ := htVal u hu
  obtain ⟨r, hr, -⟩ := hd.keyTyCommentRef x sref hxTy hsrefTy
  exact ⟨.cons "thread" (htTy u hu) .nil, r, .equals
    (.structGet (.varRef (by yields_lookup)) hx)
    (.structGet (.structGet (.varRef (hsel u)) hsthF) hsrefF) hr⟩

/-- Two versions always compare. -/
theorem FileVersion.beq?_isSome {td : TypeDecls} {a b : Value}
    (hd : td.is.lookup "FileVersion" = some FileVersion)
    (ha : a.HasType td (.ind "FileVersion")) (hb : b.HasType td (.ind "FileVersion")) :
    ∃ r, Value.beq? a b = some r := by
  rcases FileVersion.eq_of_hasType hd ha with rfl | rfl <;>
    rcases FileVersion.eq_of_hasType hd hb with rfl | rfl <;> exact ⟨_, rfl⟩

/-- `CommentThreads.thread.current` answers `none` or a `SelectedComment`. -/
theorem CommentThreads.thread.current_yields {td : TypeDecls} {env : Env}
    {version selection : Value}
    (hfv : td.is.lookup "FileVersion" = some FileVersion)
    (hsc : td.ss.lookup "SelectedComment" = some SelectedComment)
    (hv : env.lookup "version" = some version) (hs : env.lookup "selection" = some selection)
    (hVersion : version.HasType td (.ind "FileVersion"))
    (hSelection : selection.HasType td (.option (.struct "SelectedComment"))) :
    ∃ cur, Eval.Yields td env CommentThreads.thread.current cur ∧
      (cur = .option none ∨
        ∃ s, cur = .option (some s) ∧ s.HasType td (.struct "SelectedComment")) := by
  cases hSelection with
  | optionNone => exact ⟨_, .optionMatch_none (.varRef hs) .optionNone, .inl rfl⟩
  | @optionSome s _ hsTy =>
  obtain ⟨sv, hsvF, hsvTy⟩ := Value.hasType_field hsTy hsc
    (f := "version") (t := .ind "FileVersion") rfl
  obtain ⟨b, hb⟩ := FileVersion.beq?_isSome hfv hVersion hsvTy
  have hc : Eval.Yields td ⟨("s", s) :: env.bindings, env.globals⟩
      (.equals (.varRef "version") (.structGet (.varRef "s") "version")) (.bool b) :=
    .equals (.varRef (by yields_lookup [hv])) (.structGet (.varRef (by yields_lookup)) hsvF) hb
  cases b with
  | false =>
    exact ⟨_, .optionMatch_some (.varRef hs) (Eval.EIteFalse _ _ _ hc Eval.Yields.optionNone),
      .inl rfl⟩
  | true =>
    exact ⟨_, .optionMatch_some (.varRef hs)
      (Eval.EIteTrue _ _ _ hc (Eval.Yields.optionSome (.varRef (by yields_lookup)))),
      .inr ⟨s, rfl, hsTy⟩⟩

/-- `current_yields` under the `let` that binds it, carrying a property of the answer out. -/
theorem CommentThreads.thread.existsQ_let_current {td : TypeDecls} {env : Env}
    {version selection : Value} {body : Expression} {Q : Value → Prop}
    (hfv : td.is.lookup "FileVersion" = some FileVersion)
    (hsc : td.ss.lookup "SelectedComment" = some SelectedComment)
    (hv : env.lookup "version" = some version) (hs : env.lookup "selection" = some selection)
    (hVersion : version.HasType td (.ind "FileVersion"))
    (hSelection : selection.HasType td (.option (.struct "SelectedComment")))
    (hnone : ∃ v, Eval.Yields td ⟨("current", .option none) :: env.bindings, env.globals⟩ body v ∧
      Q v)
    (hsome : ∀ s, s.HasType td (.struct "SelectedComment") →
      ∃ v, Eval.Yields td ⟨("current", .option (some s)) :: env.bindings, env.globals⟩ body v ∧
        Q v) :
    ∃ v, Eval.Yields td env (.let_ "current" CommentThreads.thread.current body) v ∧ Q v := by
  obtain ⟨cur, hcurY, hcur⟩ :=
    CommentThreads.thread.current_yields hfv hsc hv hs hVersion hSelection
  refine Eval.Yields.existsQ_let_ hcurY ?_
  rcases hcur with rfl | ⟨s, rfl, hsTy⟩
  · exact hnone
  · exact hsome s hsTy

/-- `nextThread` answers on a pool `toThreadsOrdered` answers on and a selection of the right type. -/
theorem CommentThreads.nextThread.apply_exists {td : TypeDecls} {gs : Globals}
    {threads manager version selection : Value}
    (hDeclares : Model.Declares td gs)
    (hThreadsWF : CommentThreads.WellFormed td threads)
    (hManagerWF : CommentManager.WellFormed td manager)
    (hCovered : CommentThreads.NodesCovered manager threads)
    (hRoots : CommentThreads.RootsRegistered threads)
    (hVersion : version.HasType td (.ind "FileVersion"))
    (hSelection : selection.HasType td (.option (.struct "SelectedComment"))) :
    ∃ v, CommentThreads.nextThread.Apply td gs [threads, manager, version, selection] v ∧
      CommentThreads.SelectsThreadIn threads version v := by
  have hd := hDeclares.toDeclaresTypes
  obtain ⟨ts, hordApp, hts⟩ :=
    CommentThreads.toThreadsOrdered.apply_exists hDeclares hThreadsWF hManagerWF hCovered hRoots
  have htTy : ∀ t ∈ ts, t.HasType td (.struct "CommentThread") := fun t ht =>
    let ⟨_, hr⟩ := hts t ht; CommentThreads.hasType_node? hd hThreadsWF hr
  have htVal : ∀ t ∈ ts, ∃ x, t.field? "value" = some x ∧ x.HasType td (.struct "CommentRef") :=
    fun t ht => Value.hasType_field (htTy t ht) hd.commentThread (f := "value") rfl
  have hargs : ArgsHaveType td CommentThreads.nextThread.parameters
      [threads, manager, version, selection] :=
    .cons "threads" hThreadsWF.hasType (.cons "manager" hManagerWF.hasType
      (.cons "version" hVersion (.cons "selection" hSelection .nil)))
  suffices h : ∃ v, Eval.Yields td
      (CommentThreads.nextThread.callEnv gs [threads, manager, version, selection])
      CommentThreads.nextThread.body v ∧ CommentThreads.SelectsThreadIn threads version v by
    obtain ⟨v, hv, hq⟩ := h
    exact ⟨v, .EApply _ hargs hv, hq⟩
  refine Eval.Yields.existsQ_let_ (.app_global (by yields_lookup using hDeclares.toThreadsOrdered)
    (by yields_lookup) (.cons (.varRef (by yields_lookup)) (.cons (.varRef (by yields_lookup)) .nil))
    hordApp) ?_
  refine Eval.Yields.existsQ_let_ Eval.Yields.lam ?_
  refine CommentThreads.thread.existsQ_let_current hd.fileVersion hd.selectedComment
    (by yields_lookup) (by yields_lookup) hVersion hSelection ?_ (fun s hsTy => ?_)
  · refine Eval.Yields.existsQ_optionMatch_none (.varRef (by yields_lookup)) ?_
    cases ts with
    | nil => exact ⟨_, .listMatch_nil (.varRef (by yields_lookup)) Eval.Yields.optionNone, .inl rfl⟩
    | cons first rest =>
      obtain ⟨x, hx, -⟩ := htVal first List.mem_cons_self
      obtain ⟨r, hr⟩ := hts first List.mem_cons_self
      exact ⟨_, .listMatch_cons (.varRef (by yields_lookup)) (.optionSome (.structNew
        (.cons "version" (.varRef (by yields_lookup)) (.cons "thread" (.varRef (by yields_lookup))
          (.cons "comment" (.structGet (.varRef (by yields_lookup)) hx) .nil))))),
        .inr ⟨_, _, r, x, rfl, hr, hx, by simp [Value.field?, List.lookup],
          by simp [Value.field?, List.lookup], by simp [Value.field?, List.lookup]⟩⟩
  · refine Eval.Yields.existsQ_optionMatch_some (.varRef (by yields_lookup)) ?_
    obtain ⟨-, -, sv, sth, sref, hsvF, hsvTy, hsthF, hsrefF, hsrefTy⟩ :=
      CommentThreads.thread.facts hd hThreadsWF hts hsTy
    refine Eval.Yields.existsQ_optionMatch_findIndex (vs := ts) (.varRef (by yields_lookup))
      Eval.Yields.lam (CommentThreads.thread.search_answers hd htTy htVal hsthF hsrefF hsrefTy
        fun _ => by yields_lookup) ⟨_, Eval.Yields.optionNone, .inl rfl⟩ fun i hi => ?_
    · have h0 : ¬min ((i : Int) + 1) ((ts.length : Int) - 1) < 0 := by omega
      have hlt : (min ((i : Int) + 1) ((ts.length : Int) - 1)).toNat < ts.length := by omega
      obtain ⟨x, hx, -⟩ := htVal _ (List.getElem_mem hlt)
      obtain ⟨r, hr⟩ := hts _ (List.getElem_mem hlt)
      have hix : Value.index? ts (min ((i : Int) + 1) ((ts.length : Int) - 1)) =
          some ts[(min ((i : Int) + 1) ((ts.length : Int) - 1)).toNat] := by
        simp [Value.index?, h0]
      exact ⟨_, .let_ (.min (.plus (.varRef (by yields_lookup)) .intLit)
        (.minus (.listLength (.varRef (by yields_lookup))) .intLit))
        (.let_ (.app_closure (by yields_lookup) (.cons (.varRef (by yields_lookup)) .nil)
          (.cons "idx" (.int _) .nil)
          (.optionMatch_some (.listIndex (.varRef (by yields_lookup)) (.varRef (by yields_lookup))
            hix) (.varRef (by yields_lookup))))
          (.optionSome (.structNew (.cons "version" (.varRef (by yields_lookup))
            (.cons "thread" (.varRef (by yields_lookup))
              (.cons "comment" (.structGet (.varRef (by yields_lookup)) hx) .nil)))))),
        .inr ⟨_, _, r, x, rfl, hr, hx, by simp [Value.field?, List.lookup],
          by simp [Value.field?, List.lookup], by simp [Value.field?, List.lookup]⟩⟩

/-- `previousThread`'s index: `0` at `0`, and one less past it. -/
theorem CommentThreads.previousThread.index_yields {td : TypeDecls} {env : Env} {i : Int}
    (h : env.lookup "currentIndex" = some (.int i)) :
    Eval.Yields td env (.ite (.equals (.varRef "currentIndex") (.intLit 0)) (.intLit 0)
      (.minus (.varRef "currentIndex") (.intLit 1))) (.int (if i = 0 then 0 else i - 1)) := by
  by_cases hi : i = 0
  · subst hi
    simp only [↓reduceIte]
    exact Eval.EIteTrue _ _ _ (Eval.Yields.equals (.varRef h) .intLit rfl) Eval.Yields.intLit
  · have hb : Value.beq? (.int i) (.int 0) = some false := by simp [Value.beq?, hi]
    simp only [hi, ↓reduceIte]
    exact Eval.EIteFalse _ _ _ (Eval.Yields.equals (.varRef h) .intLit hb)
      (Eval.Yields.minus (.varRef h) Eval.Yields.intLit)

/-- `previousThread` answers under `nextThread.apply_exists`'s hypotheses. -/
theorem CommentThreads.previousThread.apply_exists {td : TypeDecls} {gs : Globals}
    {threads manager version selection : Value}
    (hDeclares : Model.Declares td gs)
    (hThreadsWF : CommentThreads.WellFormed td threads)
    (hManagerWF : CommentManager.WellFormed td manager)
    (hCovered : CommentThreads.NodesCovered manager threads)
    (hRoots : CommentThreads.RootsRegistered threads)
    (hVersion : version.HasType td (.ind "FileVersion"))
    (hSelection : selection.HasType td (.option (.struct "SelectedComment"))) :
    ∃ v, CommentThreads.previousThread.Apply td gs [threads, manager, version, selection] v ∧
      CommentThreads.SelectsThreadIn threads version v := by
  have hd := hDeclares.toDeclaresTypes
  obtain ⟨ts, hordApp, hts⟩ :=
    CommentThreads.toThreadsOrdered.apply_exists hDeclares hThreadsWF hManagerWF hCovered hRoots
  have htTy : ∀ t ∈ ts, t.HasType td (.struct "CommentThread") := fun t ht =>
    let ⟨_, hr⟩ := hts t ht; CommentThreads.hasType_node? hd hThreadsWF hr
  have htVal : ∀ t ∈ ts, ∃ x, t.field? "value" = some x ∧ x.HasType td (.struct "CommentRef") :=
    fun t ht => Value.hasType_field (htTy t ht) hd.commentThread (f := "value") rfl
  have hargs : ArgsHaveType td CommentThreads.previousThread.parameters
      [threads, manager, version, selection] :=
    .cons "threads" hThreadsWF.hasType (.cons "manager" hManagerWF.hasType
      (.cons "version" hVersion (.cons "selection" hSelection .nil)))
  suffices h : ∃ v, Eval.Yields td
      (CommentThreads.previousThread.callEnv gs [threads, manager, version, selection])
      CommentThreads.previousThread.body v ∧ CommentThreads.SelectsThreadIn threads version v by
    obtain ⟨v, hv, hq⟩ := h
    exact ⟨v, .EApply _ hargs hv, hq⟩
  refine Eval.Yields.existsQ_let_ (.app_global (by yields_lookup using hDeclares.toThreadsOrdered)
    (by yields_lookup) (.cons (.varRef (by yields_lookup)) (.cons (.varRef (by yields_lookup)) .nil))
    hordApp) ?_
  refine Eval.Yields.existsQ_let_ Eval.Yields.lam ?_
  refine CommentThreads.thread.existsQ_let_current hd.fileVersion hd.selectedComment
    (by yields_lookup) (by yields_lookup) hVersion hSelection ?_ (fun s hsTy => ?_)
  · refine Eval.Yields.existsQ_optionMatch_none (.varRef (by yields_lookup)) ?_
    cases ts with
    | nil => exact ⟨_, .listMatch_nil (.varRef (by yields_lookup)) Eval.Yields.optionNone, .inl rfl⟩
    | cons first rest =>
      obtain ⟨last, init, hrev⟩ : ∃ last init, (first :: rest).reverse = last :: init := by
        cases h : (first :: rest).reverse with
        | nil => simp at h
        | cons last init => exact ⟨last, init, rfl⟩
      have hlast : last ∈ first :: rest := List.mem_reverse.mp (hrev ▸ List.mem_cons_self)
      obtain ⟨x, hx, -⟩ := htVal last hlast
      obtain ⟨r, hr⟩ := hts last hlast
      exact ⟨_, .listMatch_cons (.varRef (by yields_lookup))
        (.listMatch_cons (hrev ▸ Eval.listReverse_intro (Eval.Yields.listCons (.varRef (by yields_lookup))
            (.varRef (by yields_lookup))))
          (.optionSome (.structNew (.cons "version" (.varRef (by yields_lookup))
            (.cons "thread" (.varRef (by yields_lookup))
              (.cons "comment" (.structGet (.varRef (by yields_lookup)) hx) .nil)))))),
        .inr ⟨_, _, r, x, rfl, hr, hx, by simp [Value.field?, List.lookup],
          by simp [Value.field?, List.lookup], by simp [Value.field?, List.lookup]⟩⟩
  · refine Eval.Yields.existsQ_optionMatch_some (.varRef (by yields_lookup)) ?_
    obtain ⟨-, -, sv, sth, sref, hsvF, hsvTy, hsthF, hsrefF, hsrefTy⟩ :=
      CommentThreads.thread.facts hd hThreadsWF hts hsTy
    refine Eval.Yields.existsQ_optionMatch_findIndex (vs := ts) (.varRef (by yields_lookup))
      Eval.Yields.lam (CommentThreads.thread.search_answers hd htTy htVal hsthF hsrefF hsrefTy
        fun _ => by yields_lookup) ⟨_, Eval.Yields.optionNone, .inl rfl⟩ fun i hi => ?_
    have h0 : ¬(if (i : Int) = 0 then 0 else (i : Int) - 1) < 0 := by split <;> omega
    have hlt : (if (i : Int) = 0 then 0 else (i : Int) - 1).toNat < ts.length := by split <;> omega
    obtain ⟨x, hx, -⟩ := htVal _ (List.getElem_mem hlt)
    obtain ⟨r, hr⟩ := hts _ (List.getElem_mem hlt)
    have hix : Value.index? ts (if (i : Int) = 0 then 0 else (i : Int) - 1) =
        some ts[(if (i : Int) = 0 then 0 else (i : Int) - 1).toNat] := by
      simp only [Value.index?, h0, ite_false]
      simp
    exact ⟨_, .let_ (CommentThreads.previousThread.index_yields (by yields_lookup))
      (.let_ (.app_closure (by yields_lookup) (.cons (.varRef (by yields_lookup)) .nil)
        (.cons "idx" (.int _) .nil)
        (.optionMatch_some (.listIndex (.varRef (by yields_lookup)) (.varRef (by yields_lookup))
          hix) (.varRef (by yields_lookup))))
        (.optionSome (.structNew (.cons "version" (.varRef (by yields_lookup))
          (.cons "thread" (.varRef (by yields_lookup))
            (.cons "comment" (.structGet (.varRef (by yields_lookup)) hx) .nil)))))),
        .inr ⟨_, _, r, x, rfl, hr, hx, by simp [Value.field?, List.lookup],
          by simp [Value.field?, List.lookup], by simp [Value.field?, List.lookup]⟩⟩

/-- `selectNextThread` answers on a well-formed state and a `FileVersion`. -/
theorem selectNextThread.apply_exists {td : TypeDecls} {gs : Globals} {state version : Value}
    (hDeclares : Model.Declares td gs) (hWellTyped : Globals.WellTyped td gs)
    (hWF : State.WellFormed td state)
    (hVersion : version.HasType td (.ind "FileVersion")) :
    ∃ v, selectNextThread.Apply td gs [state, version] v ∧ State.WellFormed td v := by
  have hd := hDeclares.toDeclaresTypes
  have hstate := hWF.hasType
  have hargs : ArgsHaveType td selectNextThread.parameters [state, version] :=
    .cons "state0" hstate (.cons "version" hVersion .nil)
  obtain ⟨arv, harF, harTy⟩ := Value.hasType_field hstate hd.state
    (f := "activeReviewedFile") (t := .option (.struct "ModifiedFileRef")) rfl
  cases harTy with
  | optionNone =>
    exact ⟨_, .EApply _ hargs (Eval.Yields.optionMatch_none
      (.structGet (.varRef (by yields_lookup)) harF) (.varRef (by yields_lookup))), hWF⟩
  | @optionSome fr _ hfrTy =>
  obtain ⟨ffvs, fkvs, hfmF, hfsF, hfkeys, hfvals⟩ := State.fileManagerFields hd hstate
  obtain ⟨fs, hlk⟩ := hWF.activeFileTracked fr _ fkvs harF hfmF hfsF
  obtain ⟨k', hmem⟩ := KeyValues.mem_of_lookup? hlk
  have hfsTy := hfvals _ hmem
  obtain ⟨selv, hselF, hselTy⟩ := Value.hasType_field hfsTy hd.modifiedFileState
    (f := "selectedComment") (t := .option (.struct "SelectedComment")) rfl
  obtain ⟨t, hthrApp, hpool⟩ := ModifiedFileState.threadsFor.apply_eval (gs := gs) hd hfsTy hVersion
  have hpoolF : (fk : Value × Value) → fk = (k', fs) →
      fk.2.field? "baseThreads" = some t ∨ fk.2.field? "currentThreads" = some t := by
    rintro _ rfl
    rcases hpool with ⟨-, h⟩ | ⟨-, h⟩
    · exact .inl h
    · exact .inr h
  have htWF := hWF.files _ fkvs hfmF hfsF _ hmem t (hpoolF _ rfl)
  obtain ⟨cmv, hcmF, -⟩ := Value.hasType_field hstate hd.state
    (f := "commentManager") (t := .struct "CommentManager") rfl
  have hcmWF := hWF.commentManager _ hcmF
  obtain ⟨htCov, htRoots⟩ := hWF.filePoolsCovered _ _ fkvs hcmF hfmF hfsF _ hmem t (hpoolF _ rfl)
  obtain ⟨sel1, happ, hsel1Q⟩ := CommentThreads.nextThread.apply_exists hDeclares htWF hcmWF htCov htRoots
    hVersion hselTy
  have hsel1Ty : sel1.HasType td (.option (.struct "SelectedComment")) :=
    happ.hasType hWellTyped (hWellTyped _ _ hDeclares.nextThread)
  obtain ⟨res, hres⟩ := State.withFileSelection.apply_exists (gs := gs) hd hstate hfrTy hfsTy
    hsel1Ty
  have hlkAll : ∀ fm kvs, state.field? "fileManager" = some fm →
      fm.field? "state" = some (.hashmap kvs) → KeyValues.lookup? kvs fr = some (some fs) := by
    intro fm kvs h1 h2
    obtain rfl := Option.some.inj (hfmF.symm.trans h1)
    obtain rfl : fkvs = kvs := by simpa [Value.field?, hfsF] using h2
    exact hlk
  have hselValid : ModifiedFileState.SelectionValid fs sel1 := hsel1Q.selectionValid hpool
  exact ⟨_, .EApply _ hargs (Eval.Yields.optionMatch_some
    (.structGet (.varRef (by yields_lookup)) harF)
    (.optionMatch_some (.hashmapGet (.structGet (.structGet (.varRef (by yields_lookup)) hfmF)
        (by exact hfsF)) (.varRef (by yields_lookup)) hlk)
      (.let_ (.app_global (by yields_lookup using hDeclares.threadsFor) (by yields_lookup)
          (.cons (.varRef (by yields_lookup))
            (.cons (.varRef (by yields_lookup)) .nil)) hthrApp)
        (.let_ (.app_global (by yields_lookup using hDeclares.nextThread)
            (by yields_lookup)
            (.cons (.varRef (by yields_lookup)) (.cons (.structGet (.varRef (by yields_lookup))
              hcmF) (.cons (.varRef (by yields_lookup)) (.cons (.structGet
                (.varRef (by yields_lookup)) hselF) .nil)))) happ)
          (.app_global (by yields_lookup using hDeclares.withFileSelection) (by yields_lookup)
            (.cons (.varRef (by yields_lookup)) (.cons (.varRef (by yields_lookup))
              (.cons (.varRef (by yields_lookup))
                (.cons (.varRef (by yields_lookup)) .nil)))) hres))))),
    State.withFileSelection.wellFormed hDeclares hWellTyped hWF hlkAll hselValid hres⟩

/-- `selectPreviousThread` answers under `selectNextThread.apply_exists`'s hypotheses. -/
theorem selectPreviousThread.apply_exists {td : TypeDecls} {gs : Globals} {state version : Value}
    (hDeclares : Model.Declares td gs) (hWellTyped : Globals.WellTyped td gs)
    (hWF : State.WellFormed td state)
    (hVersion : version.HasType td (.ind "FileVersion")) :
    ∃ v, selectPreviousThread.Apply td gs [state, version] v ∧ State.WellFormed td v := by
  have hd := hDeclares.toDeclaresTypes
  have hstate := hWF.hasType
  have hargs : ArgsHaveType td selectPreviousThread.parameters [state, version] :=
    .cons "state0" hstate (.cons "version" hVersion .nil)
  obtain ⟨arv, harF, harTy⟩ := Value.hasType_field hstate hd.state
    (f := "activeReviewedFile") (t := .option (.struct "ModifiedFileRef")) rfl
  cases harTy with
  | optionNone =>
    exact ⟨_, .EApply _ hargs (Eval.Yields.optionMatch_none
      (.structGet (.varRef (by yields_lookup)) harF) (.varRef (by yields_lookup))), hWF⟩
  | @optionSome fr _ hfrTy =>
  obtain ⟨ffvs, fkvs, hfmF, hfsF, hfkeys, hfvals⟩ := State.fileManagerFields hd hstate
  obtain ⟨fs, hlk⟩ := hWF.activeFileTracked fr _ fkvs harF hfmF hfsF
  obtain ⟨k', hmem⟩ := KeyValues.mem_of_lookup? hlk
  have hfsTy := hfvals _ hmem
  obtain ⟨selv, hselF, hselTy⟩ := Value.hasType_field hfsTy hd.modifiedFileState
    (f := "selectedComment") (t := .option (.struct "SelectedComment")) rfl
  obtain ⟨t, hthrApp, hpool⟩ := ModifiedFileState.threadsFor.apply_eval (gs := gs) hd hfsTy hVersion
  have hpoolF : (fk : Value × Value) → fk = (k', fs) →
      fk.2.field? "baseThreads" = some t ∨ fk.2.field? "currentThreads" = some t := by
    rintro _ rfl
    rcases hpool with ⟨-, h⟩ | ⟨-, h⟩
    · exact .inl h
    · exact .inr h
  have htWF := hWF.files _ fkvs hfmF hfsF _ hmem t (hpoolF _ rfl)
  obtain ⟨cmv, hcmF, -⟩ := Value.hasType_field hstate hd.state
    (f := "commentManager") (t := .struct "CommentManager") rfl
  have hcmWF := hWF.commentManager _ hcmF
  obtain ⟨htCov, htRoots⟩ := hWF.filePoolsCovered _ _ fkvs hcmF hfmF hfsF _ hmem t (hpoolF _ rfl)
  obtain ⟨sel1, happ, hsel1Q⟩ := CommentThreads.previousThread.apply_exists hDeclares htWF hcmWF htCov htRoots
    hVersion hselTy
  have hsel1Ty : sel1.HasType td (.option (.struct "SelectedComment")) :=
    happ.hasType hWellTyped (hWellTyped _ _ hDeclares.previousThread)
  obtain ⟨res, hres⟩ := State.withFileSelection.apply_exists (gs := gs) hd hstate hfrTy hfsTy
    hsel1Ty
  have hlkAll : ∀ fm kvs, state.field? "fileManager" = some fm →
      fm.field? "state" = some (.hashmap kvs) → KeyValues.lookup? kvs fr = some (some fs) := by
    intro fm kvs h1 h2
    obtain rfl := Option.some.inj (hfmF.symm.trans h1)
    obtain rfl : fkvs = kvs := by simpa [Value.field?, hfsF] using h2
    exact hlk
  have hselValid : ModifiedFileState.SelectionValid fs sel1 := hsel1Q.selectionValid hpool
  exact ⟨_, .EApply _ hargs (Eval.Yields.optionMatch_some
    (.structGet (.varRef (by yields_lookup)) harF)
    (.optionMatch_some (.hashmapGet (.structGet (.structGet (.varRef (by yields_lookup)) hfmF)
        (by exact hfsF)) (.varRef (by yields_lookup)) hlk)
      (.let_ (.app_global (by yields_lookup using hDeclares.threadsFor) (by yields_lookup)
          (.cons (.varRef (by yields_lookup))
            (.cons (.varRef (by yields_lookup)) .nil)) hthrApp)
        (.let_ (.app_global (by yields_lookup using hDeclares.previousThread)
            (by yields_lookup)
            (.cons (.varRef (by yields_lookup)) (.cons (.structGet (.varRef (by yields_lookup))
              hcmF) (.cons (.varRef (by yields_lookup)) (.cons (.structGet
                (.varRef (by yields_lookup)) hselF) .nil)))) happ)
          (.app_global (by yields_lookup using hDeclares.withFileSelection) (by yields_lookup)
            (.cons (.varRef (by yields_lookup)) (.cons (.varRef (by yields_lookup))
              (.cons (.varRef (by yields_lookup))
                (.cons (.varRef (by yields_lookup)) .nil)))) hres))))),
    State.withFileSelection.wellFormed hDeclares hWellTyped hWF hlkAll hselValid hres⟩

/-- `selectPreviousComment` answers under `selectNextComment.apply_exists`'s hypotheses. -/
theorem selectPreviousComment.apply_exists {td : TypeDecls} {gs : Globals} {state : Value}
    (hDeclares : Model.Declares td gs) (hWellTyped : Globals.WellTyped td gs)
    (hWF : State.WellFormed td state) :
    ∃ v, selectPreviousComment.Apply td gs [state] v ∧ State.WellFormed td v := by
  have hd := hDeclares.toDeclaresTypes
  have hstate := hWF.hasType
  have hargs : ArgsHaveType td selectPreviousComment.parameters [state] := .cons "state0" hstate .nil
  obtain ⟨arv, harF, harTy⟩ := Value.hasType_field hstate hd.state
    (f := "activeReviewedFile") (t := .option (.struct "ModifiedFileRef")) rfl
  cases harTy with
  | optionNone =>
    exact ⟨_, .EApply _ hargs (Eval.Yields.optionMatch_none
      (.structGet (.varRef (by yields_lookup)) harF) (.varRef (by yields_lookup))), hWF⟩
  | @optionSome fr _ hfrTy =>
  obtain ⟨ffvs, fkvs, hfmF, hfsF, hfkeys, hfvals⟩ := State.fileManagerFields hd hstate
  obtain ⟨fs, hlk⟩ := hWF.activeFileTracked fr _ fkvs harF hfmF hfsF
  obtain ⟨k', hmem⟩ := KeyValues.mem_of_lookup? hlk
  have hfsTy := hfvals _ hmem
  obtain ⟨selv, hselF, hselTy⟩ := Value.hasType_field hfsTy hd.modifiedFileState
    (f := "selectedComment") (t := .option (.struct "SelectedComment")) rfl
  cases hselTy with
  | optionNone =>
    exact ⟨_, .EApply _ hargs (Eval.Yields.optionMatch_some
      (.structGet (.varRef (by yields_lookup)) harF)
      (.optionMatch_some (.hashmapGet (.structGet (.structGet (.varRef (by yields_lookup)) hfmF)
          (by exact hfsF)) (.varRef (by yields_lookup)) hlk)
        (.optionMatch_none (.structGet (.varRef (by yields_lookup)) hselF)
          (.varRef (by yields_lookup))))), hWF⟩
  | @optionSome sel _ hsTy =>
  obtain ⟨ver, hverF, hverTy⟩ := Value.hasType_field hsTy hd.selectedComment
    (f := "version") (t := .ind "FileVersion") rfl
  obtain ⟨t, hthrApp, hpool⟩ := ModifiedFileState.threadsFor.apply_eval (gs := gs) hd hfsTy hverTy
  have hpoolF : (fk : Value × Value) → fk = (k', fs) →
      fk.2.field? "baseThreads" = some t ∨ fk.2.field? "currentThreads" = some t := by
    rintro _ rfl
    rcases hpool with ⟨-, h⟩ | ⟨-, h⟩
    · exact .inl h
    · exact .inr h
  have htWF := hWF.files _ fkvs hfmF hfsF _ hmem t (hpoolF _ rfl)
  obtain ⟨cmv, hcmF, -⟩ := Value.hasType_field hstate hd.state
    (f := "commentManager") (t := .struct "CommentManager") rfl
  have hcmWF := hWF.commentManager _ hcmF
  have htCov := (hWF.filePoolsCovered _ _ fkvs hcmF hfmF hfsF _ hmem t (hpoolF _ rfl)).1
  obtain ⟨thread, ref, rootRef, hthF, hrefF, hnode, hhas⟩ :=
    hWF.selectionsValid _ fkvs hfmF hfsF _ hmem sel ver t hselF hverF hpool
  obtain ⟨-, sel1, happ⟩ := CommentThreads.previousCommentInThread.progress hDeclares hWellTyped htWF
    hcmWF htCov hsTy hthF hrefF hnode hhas
  have hsel1Ty : sel1.HasType td (.struct "SelectedComment") :=
    happ.hasType hWellTyped (hWellTyped _ _ hDeclares.previousCommentInThread)
  obtain ⟨res, hres⟩ := State.withFileSelection.apply_exists (gs := gs) hd hstate hfrTy hfsTy
    (.optionSome hsel1Ty)
  have hlkAll : ∀ fm kvs, state.field? "fileManager" = some fm →
      fm.field? "state" = some (.hashmap kvs) → KeyValues.lookup? kvs fr = some (some fs) := by
    intro fm kvs h1 h2
    obtain rfl := Option.some.inj (hfmF.symm.trans h1)
    obtain rfl : fkvs = kvs := by simpa [Value.field?, hfsF] using h2
    exact hlk
  obtain ⟨thread', ref', cs, refs, pre, w, post, r, hT, hR, hL, hlen, hrefs, -, -, -, hidx, hver1,
    hthr1, hcom1⟩ := CommentThreads.previousCommentInThread.apply_inv hDeclares happ
  obtain rfl : thread = thread' := Option.some.inj (hthF.symm.trans hT)
  have hselValid : ModifiedFileState.SelectionValid fs (.option (some sel1)) :=
    ModifiedFileState.SelectionValid.of_linearize hDeclares htWF hcmWF hnode hL hlen hrefs
      (Value.mem_of_index? hidx) (hver1.trans hverF) hthr1 hcom1 hpool
  exact ⟨_, .EApply _ hargs (Eval.Yields.optionMatch_some
    (.structGet (.varRef (by yields_lookup)) harF)
    (.optionMatch_some (.hashmapGet (.structGet (.structGet (.varRef (by yields_lookup)) hfmF)
        (by exact hfsF)) (.varRef (by yields_lookup)) hlk)
      (.optionMatch_some (.structGet (.varRef (by yields_lookup)) hselF)
        (.let_ (.app_global (by yields_lookup using hDeclares.threadsFor) (by yields_lookup)
            (.cons (.varRef (by yields_lookup))
              (.cons (.structGet (.varRef (by yields_lookup)) hverF) .nil)) hthrApp)
          (.let_ (.app_global (by yields_lookup using hDeclares.previousCommentInThread)
              (by yields_lookup)
              (.cons (.varRef (by yields_lookup)) (.cons (.structGet (.varRef (by yields_lookup))
                hcmF) (.cons (.varRef (by yields_lookup)) .nil))) happ)
            (.app_global (by yields_lookup using hDeclares.withFileSelection) (by yields_lookup)
              (.cons (.varRef (by yields_lookup)) (.cons (.varRef (by yields_lookup))
                (.cons (.varRef (by yields_lookup))
                  (.cons (.optionSome (.varRef (by yields_lookup))) .nil)))) hres)))))),
    State.withFileSelection.wellFormed hDeclares hWellTyped hWF hlkAll hselValid hres⟩

end
