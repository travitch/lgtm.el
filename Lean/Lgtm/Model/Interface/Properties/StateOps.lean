module

public import Lgtm.Model.Interface.Properties
meta import Lgtm.Lang.Guarantee

/-! # Progress and well-formedness for the state-setting operations

`State.initial`, `setActiveReviewedFile`, `beginCommentCreation` and `clearSelection`.  Each builds
a state or sets one field, so the proofs need little beyond typing plus the `State.WellFormed`
clauses about that field. -/

@[expose] public section

/-! ## `clearSelection` -/

/-- `clearSelection` answers on a well-formed state, with a well-formed state. -/
theorem clearSelection.apply_exists {td : TypeDecls} {gs : Globals} {state : Value}
    (hDeclares : Model.Declares td gs) (hWellTyped : Globals.WellTyped td gs)
    (hWF : State.WellFormed td state) :
    ∃ v, clearSelection.Apply td gs [state] v ∧ State.WellFormed td v := by
  have hd := hDeclares.toDeclaresTypes
  have hstate := hWF.hasType
  have hargs : ArgsHaveType td clearSelection.parameters [state] := .cons "state0" hstate .nil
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
  obtain ⟨res, hres⟩ := State.withFileSelection.apply_exists (gs := gs) hd hstate hfrTy hfsTy
    .optionNone
  have hlkAll : ∀ fm kvs, state.field? "fileManager" = some fm →
      fm.field? "state" = some (.hashmap kvs) → KeyValues.lookup? kvs fr = some (some fs) := by
    intro fm kvs h1 h2
    obtain rfl := Option.some.inj (hfmF.symm.trans h1)
    obtain rfl : fkvs = kvs := by simpa [Value.field?, hfsF] using h2
    exact hlk
  have hselValid : ModifiedFileState.SelectionValid fs (.option none) := by
    intro s v t hs
    cases hs
  exact ⟨_, .EApply _ hargs (Eval.Yields.optionMatch_some
    (.structGet (.varRef (by yields_lookup)) harF)
    (.optionMatch_some (.hashmapGet (.structGet (.structGet (.varRef (by yields_lookup)) hfmF)
        (by exact hfsF)) (.varRef (by yields_lookup)) hlk)
      (.app_global (by yields_lookup using hDeclares.withFileSelection) (by yields_lookup)
        (.cons (.varRef (by yields_lookup)) (.cons (.varRef (by yields_lookup))
          (.cons (.varRef (by yields_lookup)) (.cons .optionNone .nil)))) hres))),
    State.withFileSelection.wellFormed hDeclares hWellTyped hWF hlkAll hselValid hres⟩

/-- `clearSelection` never goes wrong and always answers, given a well-formed `State`. -/
@[lgtm_progress, lgtm_result]
theorem clearSelection.progress {td : TypeDecls} {gs : Globals} {state : Value}
    (hDeclares : Model.Declares td gs) (hWellTyped : Globals.WellTyped td gs)
    (hWF : State.WellFormed td state) :
    ¬Stuck td (clearSelection.callEnv gs [state]) clearSelection.body ∧
      ∃ v, clearSelection.Apply td gs [state] v := by
  obtain ⟨v, happly, -⟩ := clearSelection.apply_exists hDeclares hWellTyped hWF
  refine ⟨?_, v, happly⟩
  cases happly with
  | EApply _ _ hbody => exact Eval.not_stuck hbody

/-- If clearSelection is given a well-formed state, it produces a well-formed state. -/
@[lgtm_well_formed]
theorem clearSelection.preserves_wellFormed {td : TypeDecls} {gs : Globals}
    {state s : Value}
    (hDeclares : Model.Declares td gs)
    (hWellTyped : Globals.WellTyped td gs)
    (hWF : State.WellFormed td state)
    (h : clearSelection.Apply td gs [state] s) :
    State.WellFormed td s := by
  obtain ⟨v, happ, hv⟩ := clearSelection.apply_exists hDeclares hWellTyped hWF
  exact (FuncDecl.Apply.unique h happ) ▸ hv

/-! ## `setActiveReviewedFile` -/

/-- Rebinding `activeReviewedFile` to none or to a file the manager tracks keeps a state well
formed. -/
theorem State.WellFormed.withActiveFile {td : TypeDecls} {sfvs : FieldValues} {a : Value}
    (hd : Model.DeclaresTypes td) (hWF : State.WellFormed td (.struct "State" sfvs))
    (haTy : a.HasType td (.option (.struct "ModifiedFileRef")))
    (htracked : ∀ fr fm kvs, a = .option (some fr) →
      (Value.struct "State" sfvs).field? "fileManager" = some fm →
      fm.field? "state" = some (.hashmap kvs) → ∃ fs, KeyValues.lookup? kvs fr = some (some fs)) :
    State.WellFormed td (.struct "State" (FieldValues.update sfvs [("activeReviewedFile", a)])) := by
  have hsame : ∀ f, f ≠ "activeReviewedFile" →
      (Value.struct "State" (FieldValues.update sfvs [("activeReviewedFile", a)])).field? f =
        (Value.struct "State" sfvs).field? f := by
    intro f hf
    have hf' : (f == "activeReviewedFile") = false := by simpa using hf
    cases hl : sfvs.lookup f <;> simp [Value.field?, hl, List.lookup, hf']
  have hcm := hsame "commentManager" (by decide)
  have hfm := hsame "fileManager" (by decide)
  have hcbe := hsame "commentBeingEdited" (by decide)
  have hthr : ∀ c, State.threadsFor? (.struct "State"
      (FieldValues.update sfvs [("activeReviewedFile", a)])) c =
        State.threadsFor? (.struct "State" sfvs) c := by
    intro c
    simp only [State.threadsFor?, hcm, hfm]
  have hTy : (Value.struct "State" (FieldValues.update sfvs [("activeReviewedFile", a)])).HasType
      td (.struct "State") :=
    Value.hasType_struct_update hd.state hWF.hasType fun f t w hft hw => by
      by_cases hf : f = "activeReviewedFile"
      · subst hf
        obtain rfl : t = .option (.struct "ModifiedFileRef") := by
          simpa [State, List.lookup] using hft.symm
        obtain rfl : w = a := by simpa [List.lookup] using hw.symm
        exact haTy
      · have hf' : (f == "activeReviewedFile") = false := by simpa using hf
        simp [List.lookup, hf'] at hw
  have har : (Value.struct "State" (FieldValues.update sfvs [("activeReviewedFile", a)])).field?
      "activeReviewedFile" = some a := by
    obtain ⟨w, hw, -⟩ := Value.hasType_field hWF.hasType hd.state
      (f := "activeReviewedFile") (t := .option (.struct "ModifiedFileRef")) rfl
    have hw' : sfvs.lookup "activeReviewedFile" = some w := hw
    simp [Value.field?, hw', List.lookup]
  refine ⟨hTy, fun cm h => hWF.commentManager cm (hcm ▸ h),
    fun cm t h => hWF.topLevel cm t (hcm ▸ h), fun fm kvs h => hWF.files fm kvs (hfm ▸ h),
    fun c t pid hc ht => hWF.parentRegistered c t pid (hcbe ▸ hc) (hthr c ▸ ht),
    fun c t ref hc ht => hWF.editedFresh c t ref (hcbe ▸ hc) (hthr c ▸ ht),
    fun fr fm kvs h1 h2 => ?_,
    fun cm fm kvs h1 h2 => hWF.filePoolsCovered cm fm kvs (hcm ▸ h1) (hfm ▸ h2),
    fun fm kvs h1 => hWF.selectionsValid fm kvs (hfm ▸ h1),
    fun cm t h => hWF.topLevelRootsRegistered cm t (hcm ▸ h),
    fun fm kvs refs r h => hWF.filesTracked fm kvs refs r (hfm ▸ h)⟩
  rw [har] at h1
  exact htracked fr fm kvs (Option.some.inj h1) (hfm ▸ h2)

/-- `setActiveReviewedFile` answers on a well-formed state and an optional file, and a state it
answers `ok` with is well formed. -/
theorem setActiveReviewedFile.apply_exists {td : TypeDecls} {gs : Globals} {state fileRef : Value}
    (hDeclares : Model.Declares td gs) (hWF : State.WellFormed td state)
    (hFileRef : fileRef.HasType td (.option (.struct "ModifiedFileRef"))) :
    ∃ v, setActiveReviewedFile.Apply td gs [state, fileRef] v ∧
      ∀ s, v = .except (.ok s) → State.WellFormed td s := by
  have hd := hDeclares.toDeclaresTypes
  have hstate := hWF.hasType
  have hargs : ArgsHaveType td setActiveReviewedFile.parameters [state, fileRef] :=
    .cons "state0" hstate (.cons "fileRef" hFileRef .nil)
  obtain ⟨sfvs, rfl⟩ := Value.eq_struct_of_hasType hstate
  cases hFileRef with
  | optionNone =>
    refine ⟨_, .EApply _ hargs (Eval.Yields.optionMatch_none (.varRef (by yields_lookup))
      (.exceptOk (.structUpdate (.varRef (by yields_lookup))
        (.cons "activeReviewedFile" .optionNone .nil)))), ?_⟩
    rintro s ⟨⟩
    exact State.WellFormed.withActiveFile hd hWF .optionNone (fun _ _ _ h => by cases h)
  | @optionSome fr _ hfrTy =>
  obtain ⟨ffvs, fkvs, hfmF, hfsF, hfkeys, -⟩ := State.fileManagerFields hd hstate
  obtain ⟨o, hlk⟩ := KeyValues.lookup?_of_comparable hd.comparableModifiedFileRef hfkeys hfrTy
  cases o with
  | none =>
    refine ⟨_, .EApply _ hargs (Eval.Yields.optionMatch_some (.varRef (by yields_lookup))
      (.optionMatch_none (.hashmapGet (.structGet (.structGet (.varRef (by yields_lookup)) hfmF)
          (by exact hfsF)) (.varRef (by yields_lookup)) hlk)
        (.exceptError .stringLit))), ?_⟩
    rintro s ⟨⟩
  | some fs =>
  refine ⟨_, .EApply _ hargs (Eval.Yields.optionMatch_some (.varRef (by yields_lookup))
    (.optionMatch_some (.hashmapGet (.structGet (.structGet (.varRef (by yields_lookup)) hfmF)
        (by exact hfsF)) (.varRef (by yields_lookup)) hlk)
      (.exceptOk (.structUpdate (.varRef (by yields_lookup))
        (.cons "activeReviewedFile" (.optionSome (.varRef (by yields_lookup))) .nil))))), ?_⟩
  rintro s ⟨⟩
  refine State.WellFormed.withActiveFile hd hWF (.optionSome hfrTy) fun fr' fm kvs h h1 h2 => ?_
  obtain rfl : fr = fr' := by simpa using h
  obtain rfl := Option.some.inj (hfmF.symm.trans h1)
  obtain rfl : fkvs = kvs := by simpa [Value.field?, hfsF] using h2
  exact ⟨fs, hlk⟩

/-- `setActiveReviewedFile` never goes wrong and always answers, given a well-formed `State` and an
optional file. -/
@[lgtm_progress, lgtm_result]
theorem setActiveReviewedFile.progress {td : TypeDecls} {gs : Globals} {state fileRef : Value}
    (hDeclares : Model.Declares td gs) (hWF : State.WellFormed td state)
    (hFileRef : fileRef.HasType td (.option (.struct "ModifiedFileRef"))) :
    ¬Stuck td (setActiveReviewedFile.callEnv gs [state, fileRef]) setActiveReviewedFile.body ∧
      ∃ v, setActiveReviewedFile.Apply td gs [state, fileRef] v := by
  obtain ⟨v, happly, -⟩ := setActiveReviewedFile.apply_exists hDeclares hWF hFileRef
  refine ⟨?_, v, happly⟩
  cases happly with
  | EApply _ _ hbody => exact Eval.not_stuck hbody

/-- If setActiveReviewedFile is given a well-formed state and it succeeds, it produces a
well-formed state. -/
@[lgtm_well_formed]
theorem setActiveReviewedFile.preserves_wellFormed {td : TypeDecls} {gs : Globals}
    {state fileRef s : Value}
    (hDeclares : Model.Declares td gs)
    (hWF : State.WellFormed td state)
    (h : setActiveReviewedFile.Apply td gs [state, fileRef] (.except (.ok s))) :
    State.WellFormed td s := by
  have hFileRef : fileRef.HasType td (.option (.struct "ModifiedFileRef")) := by
    cases h with | EApply _ hargs _ =>
    cases hargs with | cons _ _ hargs =>
    cases hargs with | cons _ hfr _ => exact hfr
  obtain ⟨v, happ, hv⟩ := setActiveReviewedFile.apply_exists hDeclares hWF hFileRef
  exact hv s (FuncDecl.Apply.unique h happ).symm

/-! ## `beginCommentCreation` -/

/-- Editing a comment new to its pool, whose parent the pool holds, keeps a state well formed. -/
theorem State.WellFormed.withEdited {td : TypeDecls} {sfvs : FieldValues} {c t : Value}
    (hd : Model.DeclaresTypes td) (hWF : State.WellFormed td (.struct "State" sfvs))
    (hc : c.HasType td (.struct "Comment"))
    (hthr : State.threadsFor? (.struct "State" sfvs) c = some t)
    (hroots : CommentThreads.RootsRegistered t)
    (hparent : ∀ pid, c.field? "parent" = some (.option (some pid)) →
      ∃ ref, CommentThreads.serverRef? t pid = some ref)
    (hfresh : ∀ ref, c.field? "ref" = some ref → CommentThreads.node? t ref = none) :
    State.WellFormed td
      (.struct "State" (FieldValues.update sfvs [("commentBeingEdited", .option (some c))])) := by
  have hsame : ∀ f, f ≠ "commentBeingEdited" → (Value.struct "State"
      (FieldValues.update sfvs [("commentBeingEdited", .option (some c))])).field? f =
        (Value.struct "State" sfvs).field? f := by
    intro f hf
    have hf' : (f == "commentBeingEdited") = false := by simpa using hf
    cases hl : sfvs.lookup f <;> simp [Value.field?, hl, List.lookup, hf']
  have hcm := hsame "commentManager" (by decide)
  have hfm := hsame "fileManager" (by decide)
  have har := hsame "activeReviewedFile" (by decide)
  have hthrNew : ∀ c', State.threadsFor? (.struct "State"
      (FieldValues.update sfvs [("commentBeingEdited", .option (some c))])) c' =
        State.threadsFor? (.struct "State" sfvs) c' := by
    intro c'
    simp only [State.threadsFor?, hcm, hfm]
  have hTy : (Value.struct "State" (FieldValues.update sfvs
      [("commentBeingEdited", .option (some c))])).HasType td (.struct "State") :=
    Value.hasType_struct_update hd.state hWF.hasType fun f t w hft hw => by
      by_cases hf : f = "commentBeingEdited"
      · subst hf
        obtain rfl : t = .option (.struct "Comment") := by simpa [State, List.lookup] using hft.symm
        obtain rfl : w = .option (some c) := by simpa [List.lookup] using hw.symm
        exact .optionSome hc
      · have hf' : (f == "commentBeingEdited") = false := by simpa using hf
        simp [List.lookup, hf'] at hw
  have hcbe : (Value.struct "State" (FieldValues.update sfvs
      [("commentBeingEdited", .option (some c))])).field? "commentBeingEdited" =
        some (.option (some c)) := by
    obtain ⟨w, hw, -⟩ := Value.hasType_field hWF.hasType hd.state
      (f := "commentBeingEdited") (t := .option (.struct "Comment")) rfl
    have hw' : sfvs.lookup "commentBeingEdited" = some w := hw
    simp [Value.field?, hw', List.lookup]
  refine ⟨hTy, fun cm h => hWF.commentManager cm (hcm ▸ h),
    fun cm t h => hWF.topLevel cm t (hcm ▸ h), fun fm kvs h => hWF.files fm kvs (hfm ▸ h),
    fun c' t' pid hc' ht' hp => ?_, fun c' t' ref hc' ht' hr => ?_,
    fun fr fm kvs h1 h2 => hWF.activeFileTracked fr fm kvs (har ▸ h1) (hfm ▸ h2),
    fun cm fm kvs h1 h2 => hWF.filePoolsCovered cm fm kvs (hcm ▸ h1) (hfm ▸ h2),
    fun fm kvs h1 => hWF.selectionsValid fm kvs (hfm ▸ h1),
    fun cm t h => hWF.topLevelRootsRegistered cm t (hcm ▸ h),
    fun fm kvs refs r h => hWF.filesTracked fm kvs refs r (hfm ▸ h)⟩
  · obtain rfl : c' = c := by simpa [hcbe] using hc'.symm
    rw [hthrNew, hthr] at ht'
    obtain rfl := Option.some.inj ht'
    exact hparent pid hp
  · obtain rfl : c' = c := by simpa [hcbe] using hc'.symm
    rw [hthrNew, hthr] at ht'
    obtain rfl := Option.some.inj ht'
    refine ⟨hfresh ref hr, fun kvs hk hmem => ?_⟩
    obtain ⟨n, hn⟩ := hroots kvs hk ref hmem
    rw [hfresh ref hr] at hn
    cases hn

/-- The pool `beginCommentCreation` computes, and what it does with it. -/
def beginCommentCreation.pool : Expression :=
  match beginCommentCreation.body with
  | .let_ _ e _ => e
  | e => e

def beginCommentCreation.rest : Expression :=
  match beginCommentCreation.body with
  | .let_ _ _ r => r
  | e => e

theorem beginCommentCreation.body_eq :
    beginCommentCreation.body =
      .let_ "pool" beginCommentCreation.pool beginCommentCreation.rest := rfl

/-- Once the pool is found, `beginCommentCreation` answers, and its `ok` states are well formed. -/
theorem beginCommentCreation.rest_exists {td : TypeDecls} {gs : Globals} {sfvs : FieldValues}
    {comment t : Value}
    (hd : Model.DeclaresTypes td) (hWF : State.WellFormed td (.struct "State" sfvs))
    (hComment : comment.HasType td (.struct "Comment"))
    (htTy : t.HasType td (.struct "CommentThreads"))
    (hthr : State.threadsFor? (.struct "State" sfvs) comment = some t)
    (hroots : CommentThreads.RootsRegistered t) :
    ∃ v, Eval.Yields td ⟨("pool", .option (some t)) ::
        (beginCommentCreation.callEnv gs [.struct "State" sfvs, comment]).bindings,
        (beginCommentCreation.callEnv gs [.struct "State" sfvs, comment]).globals⟩
        beginCommentCreation.rest v ∧
      ∀ s, v = .except (.ok s) → State.WellFormed td s := by
  obtain ⟨cref, hcrefF, hcrefTy⟩ := Value.hasType_field hComment hd.comment
    (f := "ref") (t := .struct "CommentRef") rfl
  obtain ⟨nm, hnmF, hnmTy⟩ := Value.hasType_field htTy hd.commentThreads
    (f := "commentTreeNodes") (t := .hashmap (.struct "CommentRef") (.struct "CommentThread")) rfl
  obtain ⟨nkvs, rfl⟩ := Value.eq_hashmap_of_hasType hnmTy
  have hnkeys : ∀ p ∈ nkvs, p.1.HasType td (.struct "CommentRef") := by
    cases hnmTy with
    | hashmap hk _ => exact hk
  obtain ⟨on, hon⟩ := KeyValues.lookup?_of_comparable hd.comparableCommentRef hnkeys hcrefTy
  refine Eval.Yields.existsQ_optionMatch_some (.varRef (by yields_lookup)) ?_
  cases on with
  | some node =>
    exact ⟨_, Eval.Yields.optionMatch_some (.hashmapGet (.structGet (.varRef (by yields_lookup)) hnmF)
      (.structGet (.varRef (by yields_lookup)) hcrefF) hon) (.exceptError .stringLit),
      by rintro s ⟨⟩⟩
  | none =>
  have hnode : CommentThreads.node? t cref = none := by
    simp [CommentThreads.node?, Value.lookupField?, hnmF, hon]
  have hfresh : ∀ ref, comment.field? "ref" = some ref → CommentThreads.node? t ref = none := by
    intro ref hr
    obtain rfl := Option.some.inj (hcrefF.symm.trans hr)
    exact hnode
  refine Eval.Yields.existsQ_optionMatch_none (.hashmapGet (.structGet (.varRef (by yields_lookup))
    hnmF) (.structGet (.varRef (by yields_lookup)) hcrefF) hon) ?_
  obtain ⟨par, hparF, hparTy⟩ := Value.hasType_field hComment hd.comment
    (f := "parent") (t := .option (.struct "ServerId")) rfl
  cases hparTy with
  | optionNone =>
    refine ⟨_, Eval.Yields.optionMatch_none (.structGet (.varRef (by yields_lookup)) hparF)
      (.exceptOk (.structUpdate (.varRef (by yields_lookup))
        (.cons "commentBeingEdited" (.optionSome (.varRef (by yields_lookup))) .nil))), ?_⟩
    rintro s ⟨⟩
    exact State.WellFormed.withEdited hd hWF hComment hthr hroots
      (fun pid hp => by rw [hparF] at hp; cases hp) hfresh
  | @optionSome pid _ hpidTy =>
  obtain ⟨sm, hsmF, hsmTy⟩ := Value.hasType_field htTy hd.commentThreads
    (f := "serverCommentIds") (t := .hashmap (.struct "ServerId") (.struct "CommentRef")) rfl
  obtain ⟨skvs, rfl⟩ := Value.eq_hashmap_of_hasType hsmTy
  have hskeys : ∀ p ∈ skvs, p.1.HasType td (.struct "ServerId") := by
    cases hsmTy with
    | hashmap hk _ => exact hk
  obtain ⟨os, hos⟩ := KeyValues.lookup?_of_comparable hd.rigidServerId.1 hskeys hpidTy
  cases os with
  | none =>
    exact ⟨_, Eval.Yields.optionMatch_some (.structGet (.varRef (by yields_lookup)) hparF)
      (.optionMatch_none (.hashmapGet (.structGet (.varRef (by yields_lookup)) hsmF)
        (.varRef (by yields_lookup)) hos) (.exceptError .stringLit)), by rintro s ⟨⟩⟩
  | some pref =>
  refine ⟨_, Eval.Yields.optionMatch_some (.structGet (.varRef (by yields_lookup)) hparF)
    (.optionMatch_some (.hashmapGet (.structGet (.varRef (by yields_lookup)) hsmF)
      (.varRef (by yields_lookup)) hos)
      (.exceptOk (.structUpdate (.varRef (by yields_lookup))
        (.cons "commentBeingEdited" (.optionSome (.varRef (by yields_lookup))) .nil)))), ?_⟩
  rintro s ⟨⟩
  refine State.WellFormed.withEdited hd hWF hComment hthr hroots (fun pid' hp => ?_) hfresh
  obtain rfl : pid = pid' := by simpa [hparF] using hp
  exact ⟨pref, by simp [CommentThreads.serverRef?, Value.lookupField?, hsmF, hos]⟩

/-- `beginCommentCreation` answers on a well-formed state and a comment, and a state it answers
`ok` with is well formed. -/
theorem beginCommentCreation.apply_exists {td : TypeDecls} {gs : Globals} {state comment : Value}
    (hDeclares : Model.Declares td gs) (hWF : State.WellFormed td state)
    (hComment : comment.HasType td (.struct "Comment")) :
    ∃ v, beginCommentCreation.Apply td gs [state, comment] v ∧
      ∀ s, v = .except (.ok s) → State.WellFormed td s := by
  have hd := hDeclares.toDeclaresTypes
  have hstate := hWF.hasType
  have hargs : ArgsHaveType td beginCommentCreation.parameters [state, comment] :=
    .cons "state0" hstate (.cons "comment" hComment .nil)
  obtain ⟨sfvs, rfl⟩ := Value.eq_struct_of_hasType hstate
  obtain ⟨loc, hlocF, hlocTy⟩ := Comment.hasType_location hd hComment
  rcases CommentLocation.eq_of_hasType hd.commentLocation hlocTy with rfl | ⟨floc, rfl, hflTy⟩
  · obtain ⟨cmv, hcmF, hcmTy⟩ := Value.hasType_field hstate hd.state
      (f := "commentManager") (t := .struct "CommentManager") rfl
    obtain ⟨tl, htlF, htlTy⟩ := Value.hasType_field hcmTy hd.commentManager
      (f := "topLevelThreads") (t := .struct "CommentThreads") rfl
    have hthr : State.threadsFor? (.struct "State" sfvs) comment = some tl := by
      simp [State.threadsFor?, hlocF, hcmF, htlF]
    obtain ⟨v, hv, hQ⟩ := beginCommentCreation.rest_exists (gs := gs) hd hWF hComment htlTy hthr
      (hWF.topLevelRootsRegistered _ _ hcmF htlF)
    refine ⟨v, .EApply _ hargs ?_, hQ⟩
    rw [beginCommentCreation.body_eq]
    exact Eval.Yields.let_ (.indMatch (.structGet (.varRef (by yields_lookup)) hlocF) rfl
      (.optionSome (.structGet (.structGet (.varRef (by yields_lookup)) hcmF) htlF))) hv
  · obtain ⟨x, hxF, hxTy⟩ := Value.hasType_field hflTy hd.commentFileLocation
      (f := "fileRef") (t := .struct "ModifiedFileRef") rfl
    obtain ⟨ver, hverF, hverTy⟩ := Value.hasType_field hflTy hd.commentFileLocation
      (f := "version") (t := .ind "FileVersion") rfl
    obtain ⟨ffvs, fkvs, hfmF, hfsF, hfkeys, hfvals⟩ := State.fileManagerFields hd hstate
    obtain ⟨o, hlk⟩ := KeyValues.lookup?_of_comparable hd.comparableModifiedFileRef hfkeys hxTy
    cases o with
    | none =>
      refine ⟨.except (.error (.string "The comment's file is not part of the review")),
        .EApply _ hargs ?_, ?_⟩
      · rw [beginCommentCreation.body_eq]
        exact Eval.Yields.let_ (.indMatch (.structGet (.varRef (by yields_lookup)) hlocF) rfl
          (.optionMatch_none (.hashmapGet (.structGet (.structGet (.varRef (by yields_lookup)) hfmF)
              (by exact hfsF)) (.structGet (.varRef (by yields_lookup)) hxF) hlk) .optionNone))
          (.optionMatch_none (.varRef (by yields_lookup))
            (.exceptError (v := .string "The comment's file is not part of the review") .stringLit))
      · rintro s ⟨⟩
    | some fs =>
    obtain ⟨k', hmem⟩ := KeyValues.mem_of_lookup? hlk
    have hfsTy := hfvals _ hmem
    obtain ⟨t, hthrApp, hpool⟩ := ModifiedFileState.threadsFor.apply_eval (gs := gs) hd hfsTy hverTy
    have hpoolF : fs.field? "baseThreads" = some t ∨ fs.field? "currentThreads" = some t := by
      rcases hpool with ⟨-, h⟩ | ⟨-, h⟩
      · exact .inl h
      · exact .inr h
    have htTy : t.HasType td (.struct "CommentThreads") :=
      (hWF.files _ fkvs hfmF hfsF _ hmem t hpoolF).hasType
    obtain ⟨cmv, hcmF, -⟩ := Value.hasType_field hstate hd.state
      (f := "commentManager") (t := .struct "CommentManager") rfl
    have hroots := (hWF.filePoolsCovered _ _ fkvs hcmF hfmF hfsF _ hmem t hpoolF).2
    have hfsF' : (Value.struct "ModifiedFileManager" ffvs).field? "state" =
        some (.hashmap fkvs) := hfsF
    have hthr : State.threadsFor? (.struct "State" sfvs) comment = some t := by
      rcases hpool with ⟨rfl, hp⟩ | ⟨rfl, hp⟩ <;>
        simp [State.threadsFor?, hlocF, hfmF, hxF, hfsF', hlk, hverF, hp]
    obtain ⟨v, hv, hQ⟩ := beginCommentCreation.rest_exists (gs := gs) hd hWF hComment htTy hthr hroots
    refine ⟨v, .EApply _ hargs ?_, hQ⟩
    rw [beginCommentCreation.body_eq]
    exact Eval.Yields.let_ (.indMatch (.structGet (.varRef (by yields_lookup)) hlocF) rfl
      (.optionMatch_some (.hashmapGet (.structGet (.structGet (.varRef (by yields_lookup)) hfmF)
          (by exact hfsF)) (.structGet (.varRef (by yields_lookup)) hxF) hlk)
        (.optionSome (.app_global (by yields_lookup using hDeclares.threadsFor) (by yields_lookup)
          (.cons (.varRef (by yields_lookup)) (.cons (.structGet (.varRef (by yields_lookup)) hverF)
            .nil)) hthrApp)))) hv

/-- `beginCommentCreation` never goes wrong and always answers, given a well-formed `State` and a
`Comment`. -/
@[lgtm_progress, lgtm_result]
theorem beginCommentCreation.progress {td : TypeDecls} {gs : Globals} {state comment : Value}
    (hDeclares : Model.Declares td gs) (hWF : State.WellFormed td state)
    (hComment : comment.HasType td (.struct "Comment")) :
    ¬Stuck td (beginCommentCreation.callEnv gs [state, comment]) beginCommentCreation.body ∧
      ∃ v, beginCommentCreation.Apply td gs [state, comment] v := by
  obtain ⟨v, happly, -⟩ := beginCommentCreation.apply_exists hDeclares hWF hComment
  refine ⟨?_, v, happly⟩
  cases happly with
  | EApply _ _ hbody => exact Eval.not_stuck hbody

/-- If beginCommentCreation is given a well-formed state and it succeeds, it produces a
well-formed state. -/
@[lgtm_well_formed]
theorem beginCommentCreation.preserves_wellFormed {td : TypeDecls} {gs : Globals}
    {state comment s : Value}
    (hDeclares : Model.Declares td gs)
    (hWF : State.WellFormed td state)
    (h : beginCommentCreation.Apply td gs [state, comment] (.except (.ok s))) :
    State.WellFormed td s := by
  have hComment : comment.HasType td (.struct "Comment") := by
    cases h with | EApply _ hargs _ =>
    cases hargs with | cons _ _ hargs =>
    cases hargs with | cons _ hc _ => exact hc
  obtain ⟨v, happ, hv⟩ := beginCommentCreation.apply_exists hDeclares hWF hComment
  exact hv s (FuncDecl.Apply.unique h happ).symm

/-! ## `State.initial` -/

/-- The file state `State.initial` starts a file in. -/
def ModifiedFileState.initialValue (ref name : Value) : Value :=
  .struct "ModifiedFileState" [("ref", ref), ("fileRef", .struct "FileRef" [("path", name)]),
    ("selectedComment", .option none), ("baseThreads", threadsValue [] [] []),
    ("currentThreads", threadsValue [] [] [])]

theorem ModifiedFileState.initialValue_hasType {td : TypeDecls} {ref name : Value}
    (hd : Model.DeclaresTypes td) (hRef : ref.HasType td (.struct "ModifiedFileRef"))
    (hName : name.HasType td .string) :
    (ModifiedFileState.initialValue ref name).HasType td (.struct "ModifiedFileState") := by
  have hempty := threadsValue_hasType (nodes := []) (sids := []) (roots := []) hd
    (.hashmap (by simp) (by simp)) (.hashmap (by simp) (by simp)) (.hashmap (by simp) (by simp))
  have hfr : (Value.struct "FileRef" [("path", name)]).HasType td (.struct "FileRef") :=
    Value.hasType_struct_of_fields hd.fileRef rfl fun p hp => by
      obtain rfl : p = (("path", name), ("path", Ty.string)) := by simpa [FileRef] using hp
      exact hName
  refine Value.hasType_struct_of_fields hd.modifiedFileState rfl fun p hp => ?_
  rcases (by simpa [ModifiedFileState] using hp :
      p = (("ref", ref), ("ref", Ty.struct "ModifiedFileRef"))
        ∨ p = (("fileRef", Value.struct "FileRef" [("path", name)]), ("fileRef", Ty.struct "FileRef"))
        ∨ p = (("selectedComment", Value.option none),
            ("selectedComment", Ty.option (.struct "SelectedComment")))
        ∨ p = (("baseThreads", threadsValue [] [] []), ("baseThreads", Ty.struct "CommentThreads"))
        ∨ p = (("currentThreads", threadsValue [] [] []),
            ("currentThreads", Ty.struct "CommentThreads"))) with
    rfl | rfl | rfl | rfl | rfl
  · exact hRef
  · exact hfr
  · exact .optionNone
  · exact hempty
  · exact hempty

theorem ModifiedFileState.initialValue_reset {ref name : Value} :
    ModifiedFileState.Reset (ModifiedFileState.initialValue ref name) := by
  simp [ModifiedFileState.Reset, ModifiedFileState.initialValue, Value.field?, List.lookup]

/-- What the fold in `State.initial` builds: typed files bound to typed, reset file states. -/
def State.initial.Acc (td : TypeDecls) (acc : Value) : Prop :=
  ∃ kvs, acc = .hashmap kvs ∧ ∀ p ∈ kvs, p.1.HasType td (.struct "ModifiedFileRef") ∧
    p.2.HasType td (.struct "ModifiedFileState") ∧ ModifiedFileState.Reset p.2

/-- The fold building `State.initial`'s file map, and the state built around it. -/
def State.initial.fileStates : Expression :=
  match State.initial.body with
  | .let_ _ e _ => e
  | e => e

def State.initial.result : Expression :=
  match State.initial.body with
  | .let_ _ _ r => r
  | e => e

theorem State.initial.body_eq :
    State.initial.body = .let_ "fileStates" State.initial.fileStates State.initial.result := rfl

/-- `State.initial` answers on a `Configuration` and a list of files, with a well-formed state. -/
theorem State.initial.apply_exists {td : TypeDecls} {gs : Globals} {configuration files : Value}
    (hDeclares : Model.Declares td gs) (hWellTyped : Globals.WellTyped td gs)
    (hConfiguration : configuration.HasType td (.struct "Configuration"))
    (hFiles : files.HasType td (.list (.struct "ModifiedFileRef"))) :
    ∃ v, State.initial.Apply td gs [configuration, files] v ∧ State.WellFormed td v := by
  have hd := hDeclares.toDeclaresTypes
  have hargs : ArgsHaveType td State.initial.parameters [configuration, files] :=
    .cons "configuration" hConfiguration (.cons "modifiedFiles" hFiles .nil)
  obtain ⟨vs, rfl, hvs⟩ := Value.eq_list_of_hasType hFiles
  have he := CommentThreads.empty.apply_eval (td := td) (gs := gs)
  -- the fold also binds every file it has visited
  obtain ⟨acc, hfold, ⟨kvs, rfl, hkvs⟩, -, htrk⟩ : ∃ acc, Eval.Yields td
      (State.initial.callEnv gs [configuration, .list vs]) State.initial.fileStates acc ∧
        State.initial.Acc td acc ∧ (∀ y ∈ vs, y.HasType td (.struct "ModifiedFileRef")) ∧
        ∀ kvs, acc = .hashmap kvs → ∀ y ∈ vs, ∃ fs, KeyValues.lookup? kvs y = some (some fs) :=
    Eval.Yields.exists_listFoldl
    (P := fun d acc => State.initial.Acc td acc ∧
      (∀ y ∈ d, y.HasType td (.struct "ModifiedFileRef")) ∧
      ∀ kvs, acc = .hashmap kvs → ∀ y ∈ d, ∃ fs, KeyValues.lookup? kvs y = some (some fs))
    (.varRef (by yields_lookup)) .hashmapEmpty .lam ⟨⟨[], rfl, by simp⟩, by simp, by simp⟩
    (fun d acc x hx hP => by
      obtain ⟨⟨kvs, rfl, hP⟩, hdTy, hT⟩ := hP
      have hxTy := hvs x hx
      obtain ⟨kvs', herase⟩ := KeyValues.erase?_of_comparable hd.comparableModifiedFileRef
        (fun p hp => (hP p hp).1) hxTy
      obtain ⟨name, hnameF, hnameTy⟩ := Value.hasType_field hxTy hd.modifiedFileRef
        (f := "currentFileName") (t := .string) rfl
      refine ⟨.cons "acc" (.hashmap (fun p hp => (hP p hp).1) (fun p hp => (hP p hp).2.1))
        (.cons "f" hxTy .nil), _, Eval.Yields.hashmapPut (.varRef (by yields_lookup))
          (.varRef (by yields_lookup))
          (.structNew (.cons "ref" (.varRef (by yields_lookup))
            (.cons "fileRef" (.structNew (.cons "path" (.structGet (.varRef (by yields_lookup))
              hnameF) .nil))
              (.cons "selectedComment" .optionNone
                (.cons "baseThreads" (.app_global (by yields_lookup using hDeclares.empty)
                    (by yields_lookup) .nil he)
                  (.cons "currentThreads" (.app_global (by yields_lookup using hDeclares.empty)
                    (by yields_lookup) .nil he) .nil)))))) herase, ?_⟩
      refine ⟨⟨_, rfl, fun p hp => ?_⟩, fun y hy => ?_, fun kvs2 hk y hy => ?_⟩
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨hxTy, ModifiedFileState.initialValue_hasType hd hxTy hnameTy,
            ModifiedFileState.initialValue_reset⟩
        · exact hP p (KeyValues.mem_of_erase? herase hp)
      · rcases List.mem_append.mp hy with hy | hy
        · exact hdTy y hy
        · obtain rfl := List.mem_singleton.mp hy
          exact hxTy
      · obtain rfl := Value.hashmap.inj hk
        rcases List.mem_append.mp hy with hy | hy
        · obtain ⟨w, hw⟩ := hT kvs rfl y hy
          exact KeyValues.lookup?_put_of_lookup? hd.comparableModifiedFileRef
            (fun p hp => (hP p hp).1) (hdTy y hy) hxTy herase hw
        · obtain rfl := List.mem_singleton.mp hy
          obtain ⟨b, hb⟩ := hd.comparableModifiedFileRef y y hxTy hxTy
          cases b
          · exact absurd rfl (Value.ne_of_beq? hb)
          · exact ⟨_, KeyValues.lookup?_cons_self hb⟩)
  have happ : State.initial.Apply td gs [configuration, .list vs] (.struct "State"
      [("configuration", configuration), ("activeReviewedFile", .option none),
        ("commentBeingEdited", .option none),
        ("commentManager", .struct "CommentManager" [("comments", .hashmap []),
          ("topLevelThreads", threadsValue [] [] []), ("selectedComment", .option none)]),
        ("fileManager", .struct "ModifiedFileManager" [("state", .hashmap kvs),
          ("modifiedFiles", .list vs)])]) :=
    .EApply _ hargs (State.initial.body_eq ▸ Eval.Yields.let_ hfold
      (.structNew (.cons "configuration" (.varRef (by yields_lookup))
        (.cons "activeReviewedFile" .optionNone
          (.cons "commentBeingEdited" .optionNone
            (.cons "commentManager" (.structNew (.cons "comments" .hashmapEmpty
                (.cons "topLevelThreads" (.app_global (by yields_lookup using hDeclares.empty)
                    (by yields_lookup) .nil he)
                  (.cons "selectedComment" .optionNone .nil))))
              (.cons "fileManager" (.structNew (.cons "state" (.varRef (by yields_lookup))
                (.cons "modifiedFiles" (.varRef (by yields_lookup)) .nil))) .nil)))))))
  have hsTy := Globals.apply_hasType hWellTyped hDeclares.initial happ
  obtain ⟨cmv, hcmF, hcmTy⟩ := Value.hasType_field hsTy hd.state
    (f := "commentManager") (t := .struct "CommentManager") rfl
  obtain rfl : cmv = .struct "CommentManager" [("comments", .hashmap []),
      ("topLevelThreads", threadsValue [] [] []), ("selectedComment", .option none)] := by
    simpa [Value.field?, List.lookup] using hcmF.symm
  have hfmEq : ∀ fm kvs2, (Value.struct "State"
      [("configuration", configuration), ("activeReviewedFile", .option none),
        ("commentBeingEdited", .option none),
        ("commentManager", .struct "CommentManager" [("comments", .hashmap []),
          ("topLevelThreads", threadsValue [] [] []), ("selectedComment", .option none)]),
        ("fileManager", .struct "ModifiedFileManager" [("state", .hashmap kvs),
          ("modifiedFiles", .list vs)])]).field? "fileManager" = some fm →
      fm.field? "state" = some (.hashmap kvs2) → kvs2 = kvs := by
    intro fm kvs2 h1 h2
    simp only [Value.field?, List.lookup] at h1
    obtain rfl := Option.some.inj h1.symm
    simpa [Value.field?, List.lookup] using h2.symm
  refine ⟨_, happ, hsTy, fun cm h => ?_, fun cm t h1 h2 => ?_, fun fm kvs2 h1 h2 p hp t ht => ?_,
    fun c t pid hc => ?_, fun c t ref hc => ?_, fun ar fm kvs2 ha => ?_,
    fun cm fm kvs2 hcm h1 h2 p hp t ht => ?_, fun fm kvs2 h1 h2 p hp sel v t hsel _ _ => ?_,
    fun cm t h1 h2 => ?_, fun fm kvs2 refs r h1 h2 h3 hr => ?_⟩
  · obtain rfl := Option.some.inj (hcmF.symm.trans h)
    refine ⟨hcmTy, fun ref c hget => ?_⟩
    simp [CommentManager.get?, Value.lookupField?, Value.field?, List.lookup,
      KeyValues.lookup?] at hget
  · obtain rfl := Option.some.inj (hcmF.symm.trans h1)
    obtain rfl : t = threadsValue [] [] [] := by simpa [Value.field?, List.lookup] using h2.symm
    exact CommentThreads.wellFormed_empty hd
  · obtain rfl := hfmEq fm kvs2 h1 h2
    exact (((hkvs p hp).2.2.good (cm := .bool false) hd).2 t ht).1
  · simp [Value.field?, List.lookup] at hc
  · simp [Value.field?, List.lookup] at hc
  · simp [Value.field?, List.lookup] at ha
  · obtain rfl := hfmEq fm kvs2 h1 h2
    exact (((hkvs p hp).2.2.good hd).2 t ht).2
  · obtain rfl := hfmEq fm kvs2 h1 h2
    rw [(hkvs p hp).2.2.1] at hsel
    cases hsel
  · obtain rfl := Option.some.inj (hcmF.symm.trans h1)
    obtain rfl : t = threadsValue [] [] [] := by simpa [Value.field?, List.lookup] using h2.symm
    exact CommentThreads.rootsRegistered_empty
  · obtain rfl := hfmEq fm kvs2 h1 h2
    simp only [Value.field?, List.lookup] at h1
    obtain rfl := Option.some.inj h1.symm
    obtain rfl : vs = refs := by simpa [Value.field?, List.lookup] using h3
    exact htrk _ rfl r hr

/-- `State.initial` never goes wrong and always answers, given a `Configuration` and a list of
files. -/
@[lgtm_progress, lgtm_result]
theorem State.initial.progress {td : TypeDecls} {gs : Globals} {configuration files : Value}
    (hDeclares : Model.Declares td gs) (hWellTyped : Globals.WellTyped td gs)
    (hConfiguration : configuration.HasType td (.struct "Configuration"))
    (hFiles : files.HasType td (.list (.struct "ModifiedFileRef"))) :
    ¬Stuck td (State.initial.callEnv gs [configuration, files]) State.initial.body ∧
      ∃ v, State.initial.Apply td gs [configuration, files] v := by
  obtain ⟨v, happly, -⟩ := State.initial.apply_exists hDeclares hWellTyped hConfiguration hFiles
  refine ⟨?_, v, happly⟩
  cases happly with
  | EApply _ _ hbody => exact Eval.not_stuck hbody

/-- The state State.initial produces is well formed. -/
@[lgtm_well_formed]
theorem State.initial.wellFormed {td : TypeDecls} {gs : Globals} {configuration files s : Value}
    (hDeclares : Model.Declares td gs)
    (hWellTyped : Globals.WellTyped td gs)
    (h : State.initial.Apply td gs [configuration, files] s) :
    State.WellFormed td s := by
  have hTys : configuration.HasType td (.struct "Configuration") ∧
      files.HasType td (.list (.struct "ModifiedFileRef")) := by
    cases h with | EApply _ hargs _ =>
    cases hargs with | cons _ hc hargs =>
    cases hargs with | cons _ hf _ => exact ⟨hc, hf⟩
  obtain ⟨v, happ, hv⟩ := State.initial.apply_exists hDeclares hWellTyped hTys.1 hTys.2
  exact (FuncDecl.Apply.unique h happ) ▸ hv

end
