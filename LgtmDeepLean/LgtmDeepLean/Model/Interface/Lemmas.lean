module

public import LgtmDeepLean.Lang.Eval
public import LgtmDeepLean.Lang.Eval.Yields
public import LgtmDeepLean.Lang.Progress
public import LgtmDeepLean.Lang.TypeCheck
public import LgtmDeepLean.Lang.Value
public import LgtmDeepLean.Model.CommentThreads.Properties
public import LgtmDeepLean.Model.Files.Lemmas
public import LgtmDeepLean.Model.Interface.Operations
public import LgtmDeepLean.Model.Program
public import LgtmDeepLean.Model.WellTyped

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

end
