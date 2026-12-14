module

public import Lgtm.Lang.Eval
public import Lgtm.Lang.Eval.Yields
public import Lgtm.Lang.Progress
public import Lgtm.Lang.TypeCheck
public import Lgtm.Lang.Value
public import Lgtm.Model.CommentThreads.Properties
public import Lgtm.Model.Interface.Lemmas
public import Lgtm.Model.Interface.Operations
public import Lgtm.Model.Program
public import Lgtm.Model.WellTyped
meta import Lgtm.Lang.Guarantee

/-! # Progress and typing for `cancelCommentCreation`

The body is a struct update and an `ok`, so progress needs only that the argument is a `State`. -/

@[expose] public section

/-- `cancelCommentCreation` never goes wrong and always answers, given a `State`. -/
@[lgtm_progress, lgtm_result]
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

/-- If cancelCommentCreation is given a well-formed state and it succeeds, it produces a well-formed
state. -/
@[lgtm_well_formed]
theorem cancelCommentCreation.preserves_wellFormed {td : TypeDecls} {gs : Globals}
    {state s : Value}
    (hDeclares : Model.Declares td gs)
    (hWellTyped : Globals.WellTyped td gs)
    (hWF : State.WellFormed td state)
    (h : cancelCommentCreation.Apply td gs [state] (.except (.ok s))) :
    State.WellFormed td s := by
  have hd := hDeclares.toDeclaresTypes
  have hsTy : s.HasType td (.struct "State") := by
    obtain ⟨_, _, hv, he⟩ := Value.hasType_except_ok_iff.mp
      (cancelCommentCreation.apply_hasType hWellTyped hd.state h)
    cases he
    exact hv
  have hsame : ∀ f, f ≠ "commentBeingEdited" → s.field? f = state.field? f :=
    fun _ hf => cancelCommentCreation.preserves_other_fields h hf
  have hcm := hsame "commentManager" (by decide)
  have hfm := hsame "fileManager" (by decide)
  have har := hsame "activeReviewedFile" (by decide)
  obtain ⟨s', hs', hcbe⟩ := cancelCommentCreation.clears_commentBeingEdited hd.state h
  obtain rfl : s = s' := by simpa using hs'
  refine ⟨hsTy, fun cm h => hWF.commentManager cm (hcm ▸ h),
    fun cm t h => hWF.topLevel cm t (hcm ▸ h), fun fm kvs h => hWF.files fm kvs (hfm ▸ h),
    fun c t pid hc => (by rw [hcbe] at hc; cases hc), fun c t ref hc => (by rw [hcbe] at hc; cases hc),
    fun fr fm kvs h1 h2 => hWF.activeFileTracked fr fm kvs (har ▸ h1) (hfm ▸ h2),
    fun cm fm kvs h1 h2 => hWF.filePoolsCovered cm fm kvs (hcm ▸ h1) (hfm ▸ h2),
    fun fm kvs h1 => hWF.selectionsValid fm kvs (hfm ▸ h1),
    fun cm t h => hWF.topLevelRootsRegistered cm t (hcm ▸ h),
    fun fm kvs refs r h => hWF.filesTracked fm kvs refs r (hfm ▸ h)⟩

/-! # Progress and typing for `completeCommentWithContent`

Progress is relative to the configuration's server closure not going wrong (`Value.CallNotStuck`),
and needs the pools `CommentThreads.addComment` reads to be well formed. -/

/-- The configuration's `createReviewCommentFunction` never goes wrong on a file manager and a
`Comment`. -/
def State.CreateCommentNotStuck (td : TypeDecls) (state : Value) : Prop :=
  ∀ cfg f, state.field? "configuration" = some cfg → cfg.field? "createReviewCommentFunction" = some f →
    ∀ fm c, fm.HasType td (.struct "ModifiedFileManager") → c.HasType td (.struct "Comment") →
      Value.CallNotStuck td f [fm, c]

/-- `completeCommentWithContent` never goes wrong on a `State` and a `string`, given well-formed
thread pools and a server call that does not go wrong.  It may still diverge with the server call;
`apply_exists` assumes it does not. -/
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
    (f := "createReviewCommentFunction")
    (t := .fn [.struct "ModifiedFileManager", .struct "Comment"] (.option (.struct "ServerId"))) rfl
  obtain ⟨fm, hfmF, hfmTy⟩ := Value.hasType_field hstate hd.state
    (f := "fileManager") (t := .struct "ModifiedFileManager") rfl
  obtain ⟨cb, cg, ps, fbody, rfl⟩ : fv.IsClosure := by
    cases fv with
    | closure => exact ⟨_, _, _, _, rfl⟩
    | _ => cases hfTy
  obtain ⟨cctx, r, henv, hinfer, hty⟩ := Value.hasType_closure_iff.mp hfTy
  obtain ⟨hps, rfl⟩ := Ty.fn.inj hty
  obtain ⟨⟨y, ty⟩, ⟨x, tx⟩, rfl⟩ : ∃ a b, ps = [a, b] := by
    rcases ps with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> simp at hps ⊢
  obtain ⟨rfl, rfl⟩ : ty = .struct "ModifiedFileManager" ∧ tx = .struct "Comment" := by
    simpa using hps.symm
  -- the server call answers with an optional `ServerId`, whenever it answers
  have hres : ∀ env v, Eval td env (Expression.varRef "comment1")
        (.struct "Comment" (FieldValues.update cfvs0 [("content", .string s)])) →
      Eval td env ((((Expression.varRef "state0").structGet "configuration").structGet
        "createReviewCommentFunction").app
          [(Expression.varRef "state0").structGet "fileManager", Expression.varRef "comment1"]) v →
      Eval td env (((Expression.varRef "state0").structGet "configuration").structGet
        "createReviewCommentFunction")
          (.closure cb cg [(y, .struct "ModifiedFileManager"), (x, .struct "Comment")] fbody) →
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
    rintro a (rfl | rfl)
    · exact Eval.not_stuck (Eval.Yields.structGet (.varRef (by yields_lookup)) hfmF)
    · exact Stuck.not_varRef (by yields_lookup)
  · intro vs hlen hvs
    obtain rfl := Eval.Yields.eq_of_args hvs hlen
      (.cons (.structGet (.varRef (by yields_lookup)) hfmF) (.cons (.varRef (by yields_lookup)) .nil))
    exact .cons y hfmTy (.cons x hc1 .nil)
  · intro vs hlen hvs
    obtain rfl := Eval.Yields.eq_of_args hvs hlen
      (.cons (.structGet (.varRef (by yields_lookup)) hfmF) (.cons (.varRef (by yields_lookup)) .nil))
    exact hCreate _ _ hcfgF hfF _ _ hfmTy hc1 _ _ _ _ rfl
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

/-- The configuration's `createReviewCommentFunction` always answers on a file manager and a
`Comment`. -/
def State.CreateCommentReturns (td : TypeDecls) (state : Value) : Prop :=
  ∀ cfg f, state.field? "configuration" = some cfg → cfg.field? "createReviewCommentFunction" = some f →
    ∀ fm c, fm.HasType td (.struct "ModifiedFileManager") → c.HasType td (.struct "Comment") →
      Value.CallYields td f [fm, c]

/-- `completeCommentWithContent` always answers on a `State` and a `string`, given well-formed thread
pools (including the parent of the comment being edited being registered where it is added) and a
`createReviewCommentFunction` that always answers. -/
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
    (f := "createReviewCommentFunction")
    (t := .fn [.struct "ModifiedFileManager", .struct "Comment"] (.option (.struct "ServerId"))) rfl
  obtain ⟨fm, hfmF, hfmTy⟩ := Value.hasType_field hstate hd.state
    (f := "fileManager") (t := .struct "ModifiedFileManager") rfl
  obtain ⟨cb, cg, ps, fbody, rfl⟩ : fv.IsClosure := by
    cases fv with
    | closure => exact ⟨_, _, _, _, rfl⟩
    | _ => cases hfTy
  obtain ⟨cctx, r, henv, hinfer, hty⟩ := Value.hasType_closure_iff.mp hfTy
  obtain ⟨hps, rfl⟩ := Ty.fn.inj hty
  obtain ⟨⟨y, ty⟩, ⟨x, tx⟩, rfl⟩ : ∃ a b, ps = [a, b] := by
    rcases ps with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩ <;> simp at hps ⊢
  obtain ⟨rfl, rfl⟩ : ty = .struct "ModifiedFileManager" ∧ tx = .struct "Comment" := by
    simpa using hps.symm
  obtain ⟨o, hcall⟩ := hReturns _ _ hcfgF hfF _ _ hfmTy hc1 _ _ _ _ rfl
  have hoTy : o.HasType td (.option (.struct "ServerId")) :=
    Eval.hasType hcall (Env.hasType_extend (.cons y hfmTy (.cons x hc1 .nil)) henv)
      (by simpa using hinfer)
  cases hoTy with
  | optionNone =>
    exact ⟨_, Eval.Yields.optionMatch_none
      (.app (.structGet (.structGet (.varRef (by yields_lookup)) hcfgF) hfF)
        (.cons (.structGet (.varRef (by yields_lookup)) hfmF) (.cons (.varRef (by yields_lookup)) .nil))
      (.cons y hfmTy (.cons x hc1 .nil)) hcall)
      (.exceptError .stringLit)⟩
  | @optionSome w _ hwTy =>
  refine Eval.Yields.exists_optionMatch_some
    (.app (.structGet (.structGet (.varRef (by yields_lookup)) hcfgF) hfF)
      (.cons (.structGet (.varRef (by yields_lookup)) hfmF) (.cons (.varRef (by yields_lookup)) .nil))
      (.cons y hfmTy (.cons x hc1 .nil)) hcall) ?_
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
a `createReviewCommentFunction` that always answers. -/
@[lgtm_progress, lgtm_result]
theorem completeCommentWithContent.progress {td : TypeDecls} {gs : Globals} {state content : Value}
    (hDeclares : Model.Declares td gs)
    (hWF : State.WellFormed td state)
    (hcontent : content.HasType td .string)
    (hReturns : State.CreateCommentReturns td state) :
    ¬Stuck td (completeCommentWithContent.callEnv gs [state, content])
        completeCommentWithContent.body ∧
      ∃ v, completeCommentWithContent.Apply td gs [state, content] v :=
  ⟨completeCommentWithContent.not_stuck hDeclares hWF hcontent
      fun cfg f hcfg hf fm c hfm hc => (hReturns cfg f hcfg hf fm c hfm hc).callNotStuck,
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
    obtain ⟨hstate, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, _, _, _, _, _, _, _, _, _, _, _,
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
@[lgtm_well_formed]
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
  -- with nothing being edited, the clauses about the comment being edited hold of any state
  have hOf : ∀ s', s'.HasType td (.struct "State") →
      s'.field? "commentBeingEdited" = some (.option none) →
      (∀ cm, s'.field? "commentManager" = some cm → CommentManager.WellFormed td cm) →
      (∀ cm t, s'.field? "commentManager" = some cm →
        cm.field? "topLevelThreads" = some t → CommentThreads.WellFormed td t) →
      (∀ fm kvs, s'.field? "fileManager" = some fm → fm.field? "state" = some (.hashmap kvs) →
        ∀ p ∈ kvs, ∀ t, p.2.field? "baseThreads" = some t ∨ p.2.field? "currentThreads" = some t →
          CommentThreads.WellFormed td t) →
      (∀ ar fm kvs, s'.field? "activeReviewedFile" = some (.option (some ar)) →
        s'.field? "fileManager" = some fm → fm.field? "state" = some (.hashmap kvs) →
        ∃ fs, KeyValues.lookup? kvs ar = some (some fs)) →
      State.FilePoolsCovered s' → State.SelectionsValid s' →
      (∀ cm t, s'.field? "commentManager" = some cm →
        cm.field? "topLevelThreads" = some t → CommentThreads.RootsRegistered t) →
      (∀ fm kvs refs r, s'.field? "fileManager" = some fm →
        fm.field? "state" = some (.hashmap kvs) → fm.field? "modifiedFiles" = some (.list refs) →
        r ∈ refs → ∃ fs, KeyValues.lookup? kvs r = some (some fs)) →
      State.WellFormed td s' := by
    intro s' hTy hcbe hcm htl hfiles hact hcov hsel hroots htracked
    refine ⟨hTy, hcm, htl, hfiles, fun c t pid hc => ?_, fun c t ref hc => ?_, hact, hcov, hsel,
      hroots, htracked⟩ <;>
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
      (fun cm t hcm ht => ?_) (fun fm kvs hfm => ?_) (fun ar fm kvs ha hfm => ?_)
      (fun cm fm kvs hcm hfm hkvs p hp t ht => ?_)
      (fun fm kvs hfm => hWF.selectionsValid fm kvs (by simpa [Value.field?, List.lookup] using hfm))
      (fun cm t hcm ht => ?_)
      (fun fm kvs refs r hfm => hWF.filesTracked fm kvs refs r
        (by simpa [Value.field?, List.lookup] using hfm))
    rotate_right 2
    · -- the file pools are untouched, and the manager only grew
      simp only [Value.field?, FieldValues.lookup_update, hcmL, List.lookup] at hcm
      obtain rfl := Option.some.inj hcm.symm
      obtain ⟨hcov, hroots⟩ := hWF.filePoolsCovered _ fm kvs hcmF
        (by simpa [Value.field?, List.lookup] using hfm) hkvs p hp t ht
      exact ⟨CommentThreads.NodesCovered.put hd (hWF.commentManager _ hcmF) hcF hrefTy herase hcov,
        hroots⟩
    · -- the new top-level roots are the comment's, which has a node, or old ones
      simp only [Value.field?, FieldValues.lookup_update, hcmL, List.lookup] at hcm
      obtain rfl := Option.some.inj hcm.symm
      simp [Value.field?, List.lookup, htlF] at ht
      subst ht
      have hext := CommentThreads.addComment.extends hDeclares (hWF.topLevel _ tl hcmF htlF) hc2Ty
        hb2 (hParentFor tl hthr) hrefF hadd
      have hroots0 := hWF.topLevelRootsRegistered _ tl hcmF htlF
      intro rkvs hk r hr
      rcases hext.2.2.2 rkvs hk r hr with rfl | ⟨kvs0, hk0, hr0⟩
      · exact hext.1
      · obtain ⟨n0, hn0⟩ := hroots0 kvs0 hk0 r hr0
        exact hext.2.1 r n0 hn0
    · simp only [Value.field?, FieldValues.lookup_update, hcmL, List.lookup] at hcm
      obtain rfl := Option.some.inj hcm.symm
      exact CommentManager.WellFormed.put hd (hWF.commentManager _ hcmF) hcF hrefTy hrefF herase hwTy
    · simp only [Value.field?, FieldValues.lookup_update, hcmL, List.lookup] at hcm
      obtain rfl := Option.some.inj hcm.symm
      simp [Value.field?, List.lookup, htlF] at ht
      subst ht
      exact htl'WF
    · exact hWF.files fm kvs (by simpa [Value.field?, List.lookup] using hfm)
    · exact hWF.activeFileTracked ar fm kvs (by simpa [Value.field?, List.lookup] using ha)
        (by simpa [Value.field?, List.lookup] using hfm)
  · obtain ⟨rfl, rfl⟩ : s = s' ∧ c = c2 := by simpa using hr
    have hsTy : s.HasType td (.struct "State") :=
      Globals.apply_hasType hWellTyped hDeclares.finalizeFileScoped happ
    obtain ⟨hstate, hc2Ty, hfsTy, hfrTy, sfvs, cmfvs, kvsC, ref, kvs', ffvs, fkvs, fkvs', mfvs, pool, t0, t1,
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
      (fun cm t hcm ht => ?_) (fun fm kvs hfm hkvs => ?_) (fun ar fm kvs ha hfm hkvs => ?_)
      (fun cm fm kvs hcm hfm hkvs p hp t ht => ?_)
      (fun fm kvs hfm hkvs p hp sel v t hselF hv hpl => ?_)
      (fun cm t hcm ht => ?_) (fun fm kvs refs r hfm hkvs hmf hrm => ?_)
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
        have hfield : ∀ f, f ≠ "selectedComment" → (Value.struct "ModifiedFileState"
            (FieldValues.update mfvs [(pool, t1), ("selectedComment", .option none)])).field? f =
              some t →
            (f = pool ∧ t = t1) ∨ (Value.struct "ModifiedFileState" mfvs).field? f = some t := by
          intro f hsc hf
          by_cases hfp : f = pool
          · subst hfp
            simp [Value.field?, hpool] at hf
            exact .inl ⟨rfl, hf.symm⟩
          · have hfp' : (f == pool) = false := by simpa using hfp
            have hsc' : (f == "selectedComment") = false := by simpa using hsc
            refine .inr ?_
            simpa [Value.field?, List.lookup, hfp', hsc'] using hf
        rcases ht with ht | ht <;> rcases hfield _ (by decide) ht with ⟨-, rfl⟩ | ht'
        · exact ht1WF
        · exact hWF.files _ fkvs hfmF hfsF _ hmem t (.inl ht')
        · exact ht1WF
        · exact hWF.files _ fkvs hfmF hfsF _ hmem t (.inr ht')
      · exact hWF.files _ fkvs hfmF hfsF p (KeyValues.mem_of_erase? hferase hp) t ht
    · -- the put into the file map keeps the active file's binding
      have ha0 : (Value.struct "State" sfvs).field? "activeReviewedFile" =
          some (.option (some ar)) := by simpa [Value.field?, List.lookup] using ha
      simp only [Value.field?, FieldValues.lookup_update, hfmL, List.lookup] at hfm
      obtain rfl := Option.some.inj hfm.symm
      simp [Value.field?, List.lookup, hfsL] at hkvs
      subst hkvs
      obtain ⟨w, hw⟩ := hWF.activeFileTracked ar _ fkvs ha0 hfmF hfsF
      obtain ⟨ffvs2, fkvs2, hfmF2, hfsF2, hfkeys, -⟩ := State.fileManagerFields hd hstate
      obtain rfl : ffvs2 = ffvs := by simpa [hfmF] using hfmF2.symm
      obtain rfl : fkvs2 = fkvs := by simpa [hfsL] using hfsF2.symm
      obtain ⟨av, haF, haTy⟩ := Value.hasType_field hstate hd.state
        (f := "activeReviewedFile") (t := .option (.struct "ModifiedFileRef")) rfl
      obtain rfl := Option.some.inj (haF.symm.trans ha0)
      obtain ⟨_, harTy, he⟩ := Value.hasType_option_some_iff.mp haTy
      cases he
      exact KeyValues.lookup?_put_of_lookup? hd.comparableModifiedFileRef hfkeys harTy hfrTy
        hferase hw
    · -- the new pool's nodes are the comment's or old ones, and so are its roots
      simp only [Value.field?, FieldValues.lookup_update, hcmL, List.lookup] at hcm
      obtain rfl := Option.some.inj hcm.symm
      simp only [Value.field?, FieldValues.lookup_update, hfmL, List.lookup] at hfm
      obtain rfl := Option.some.inj hfm.symm
      simp [Value.field?, List.lookup, hfsL] at hkvs
      subst hkvs
      have hmWF := hWF.commentManager _ hcmF
      have hOldCov := hWF.filePoolsCovered _ _ fkvs hcmF hfmF hfsF
      rcases List.mem_cons.mp hp with rfl | hp
      · have hext := CommentThreads.addComment.extends hDeclares ht0WF hc2Ty hb2
          (hParentFor t0 hthr) hrefF hadd
        obtain ⟨hcov0, hroots0⟩ := hOldCov _ hmem t0 hpoolF
        have hgetNew : ∃ c', CommentManager.get? (.struct "CommentManager"
            (FieldValues.update cmfvs [("comments", .hashmap ((ref, c) :: kvs'))])) ref =
              some c' := by
          obtain ⟨b, hb, hbiff⟩ := hd.keyTyCommentRef ref ref hrefTy hrefTy
          obtain rfl : b = true := hbiff.mpr rfl
          exact ⟨c, by simp [CommentManager.get?, Value.lookupField?, Value.field?, hcF,
            List.lookup, KeyValues.lookup?, hb]⟩
        have ht1 : CommentThreads.NodesCovered (.struct "CommentManager"
            (FieldValues.update cmfvs [("comments", .hashmap ((ref, c) :: kvs'))])) t1 ∧
            CommentThreads.RootsRegistered t1 := by
          refine ⟨fun r n hn => ?_, fun rkvs hk r hr => ?_⟩
          · rcases hext.2.2.1 r n hn with rfl | ⟨n0, hn0⟩
            · exact hgetNew
            · exact CommentThreads.NodesCovered.put hd hmWF hcF hrefTy herase hcov0 r n0 hn0
          · rcases hext.2.2.2 rkvs hk r hr with rfl | ⟨kvs0, hk0, hr0⟩
            · exact hext.1
            · obtain ⟨n0, hn0⟩ := hroots0 kvs0 hk0 r hr0
              exact hext.2.1 r n0 hn0
        have hfield : ∀ f, f ≠ "selectedComment" → (Value.struct "ModifiedFileState"
            (FieldValues.update mfvs [(pool, t1), ("selectedComment", .option none)])).field? f =
              some t →
            (f = pool ∧ t = t1) ∨ (Value.struct "ModifiedFileState" mfvs).field? f = some t := by
          intro f hsc hf
          by_cases hfp : f = pool
          · subst hfp
            simp [Value.field?, hpool] at hf
            exact .inl ⟨rfl, hf.symm⟩
          · have hfp' : (f == pool) = false := by simpa using hfp
            have hsc' : (f == "selectedComment") = false := by simpa using hsc
            refine .inr ?_
            simpa [Value.field?, List.lookup, hfp', hsc'] using hf
        rcases ht with ht | ht <;> rcases hfield _ (by decide) ht with ⟨-, rfl⟩ | ht'
        · exact ht1
        · obtain ⟨hc, hr⟩ := hOldCov _ hmem t (.inl ht')
          exact ⟨CommentThreads.NodesCovered.put hd hmWF hcF hrefTy herase hc, hr⟩
        · exact ht1
        · obtain ⟨hc, hr⟩ := hOldCov _ hmem t (.inr ht')
          exact ⟨CommentThreads.NodesCovered.put hd hmWF hcF hrefTy herase hc, hr⟩
      · obtain ⟨hc, hr⟩ := hOldCov p (KeyValues.mem_of_erase? hferase hp) t ht
        exact ⟨CommentThreads.NodesCovered.put hd hmWF hcF hrefTy herase hc, hr⟩
    · -- the file the comment went into has no selection; the others are untouched
      simp only [Value.field?, FieldValues.lookup_update, hfmL, List.lookup] at hfm
      obtain rfl := Option.some.inj hfm.symm
      simp [Value.field?, List.lookup, hfsL] at hkvs
      subst hkvs
      rcases List.mem_cons.mp hp with rfl | hp
      · rcases hver with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
          simp [Value.field?, List.lookup] at hselF
      · exact hWF.selectionsValid _ fkvs hfmF hfsF p (KeyValues.mem_of_erase? hferase hp) sel v t
          hselF hv hpl
    · simp only [Value.field?, FieldValues.lookup_update, hcmL, List.lookup] at hcm
      obtain rfl := Option.some.inj hcm.symm
      exact hWF.topLevelRootsRegistered _ t hcmF (by simpa [Value.field?, List.lookup] using ht)
    · -- the put into the file map keeps every modified file's binding
      simp only [Value.field?, FieldValues.lookup_update, hfmL, List.lookup] at hfm
      obtain rfl := Option.some.inj hfm.symm
      simp [Value.field?, List.lookup, hfsL] at hkvs
      subst hkvs
      have hmf0 : (Value.struct "ModifiedFileManager" ffvs).field? "modifiedFiles" =
          some (.list refs) := by
        simpa [Value.field?, FieldValues.lookup_update, List.lookup] using hmf
      obtain ⟨w, hw⟩ := hWF.filesTracked _ fkvs refs r hfmF hfsF hmf0 hrm
      obtain ⟨ffvs2, fkvs2, hfmF2, hfsF2, hfkeys, -⟩ := State.fileManagerFields hd hstate
      obtain rfl : ffvs2 = ffvs := by simpa [hfmF] using hfmF2.symm
      obtain rfl : fkvs2 = fkvs := by simpa [hfsL] using hfsF2.symm
      have hrTy := State.modifiedFiles_hasType hd hstate hfmF hmf0 r hrm
      exact KeyValues.lookup?_put_of_lookup? hd.comparableModifiedFileRef hfkeys hrTy hfrTy
        hferase hw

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
    obtain ⟨_, _, _, _, sfvs, cmfvs, kvs, ref, kvs', _, _, _, _, _, _, _, rfl, hcmF, hcF, _,
      hrefTy, _, _, _, _, _, _, _, _, rfl⟩ :=
      completeCommentWithContent.finalizeFileScoped.apply_inv hDeclares happ
    exact ⟨hcontent, hget sfvs cmfvs ref kvs' [] _ hrefTy hcmF (by simp [List.lookup])
      (by simp [hcF])⟩

/-! # Progress and typing for `addRemoteComments`

Progress is relative to the configuration's fetch closure answering
(`State.GetRemoteConversationsReturns`); otherwise it needs only a `State`.  A batch passing the
body's checks never reaches the `unreachable`s in `applyBaseThreads` and `applyCurrentThreads`.
`Globals.WellTyped` types the predicate passed to `allEntries`. -/

/-- `addRemoteComments` checks against the model's tables. -/
theorem addRemoteComments.wellTyped :
    addRemoteComments.WellTyped modelProgram.typeDecls modelProgram.globals :=
  modelProgram.wellTyped "addRemoteComments" _ rfl

/-- Whatever `addRemoteComments` returns under the model's tables is an
`except string (struct State)`. -/
theorem addRemoteComments.apply_hasType_modelProgram {args : List Value} {v : Value}
    (h : addRemoteComments.Apply modelProgram.typeDecls modelProgram.globals args v) :
    v.HasType modelProgram.typeDecls (.except .string (.struct "State")) :=
  h.hasType modelProgram.wellTyped addRemoteComments.wellTyped

/-- `addRemoteComments` never goes wrong and always answers, given a `State` and a
`getRemoteConversationsFunction` that always answers. -/
@[lgtm_progress, lgtm_result]
theorem addRemoteComments.progress {td : TypeDecls} {gs : Globals} {state : Value}
    (hDeclares : Model.Declares td gs) (hWellTyped : Globals.WellTyped td gs)
    (hstate : state.HasType td (.struct "State"))
    (hReturns : State.GetRemoteConversationsReturns td state) :
    ¬Stuck td (addRemoteComments.callEnv gs [state]) addRemoteComments.body ∧
      ∃ v, addRemoteComments.Apply td gs [state] v := by
  obtain ⟨v, happly⟩ := addRemoteComments.apply_exists hDeclares hWellTyped hstate hReturns
  refine ⟨?_, v, happly⟩
  cases happly with
  | EApply _ _ hbody => exact Eval.not_stuck hbody

/-- The same under the model's own tables, where the table hypotheses are discharged. -/
theorem addRemoteComments.progress_modelProgram {state : Value}
    (hstate : state.HasType modelProgram.typeDecls (.struct "State"))
    (hReturns : State.GetRemoteConversationsReturns modelProgram.typeDecls state) :
    ¬Stuck modelProgram.typeDecls (addRemoteComments.callEnv modelProgram.globals [state])
        addRemoteComments.body ∧
      ∃ v, addRemoteComments.Apply modelProgram.typeDecls modelProgram.globals [state] v :=
  addRemoteComments.progress Model.declares_modelProgram modelProgram.wellTyped hstate hReturns

/-- If addRemoteComments is given a well-formed state and it succeeds, it produces a well-formed
state. -/
@[lgtm_well_formed]
theorem addRemoteComments.preserves_wellFormed {td : TypeDecls} {gs : Globals}
    {state s : Value}
    (hDeclares : Model.Declares td gs)
    (hWellTyped : Globals.WellTyped td gs)
    (hWF : State.WellFormed td state)
    (h : addRemoteComments.Apply td gs [state] (.except (.ok s))) :
    State.WellFormed td s := by
  have hd := hDeclares.toDeclaresTypes
  cases h with | EApply _ hargs hb =>
  cases hargs with | cons _ hstate _ =>
  obtain ⟨o, hcall, -⟩ := Eval.let_inv hb
  have hoTy := addRemoteComments.call_hasType hd hstate hcall
  obtain ⟨v, hv, hQ⟩ := addRemoteComments.exists_of_call hDeclares hWellTyped hstate hcall hoTy
  exact hQ hWF s (Eval.unique hv hb)

/-! # Progress and typing for the selection operations

The thread operations call `toThreadsOrdered`, which needs `filePoolsCovered`
[ref:file_pools_covered].  The comment operations linearize the selected thread, which also needs
`selectionsValid`.  `activeFileTracked` rules out the `unreachable` on a missing active file. -/

/-- `selectNextThread` checks against the model's tables. -/
theorem selectNextThread.wellTyped :
    selectNextThread.WellTyped modelProgram.typeDecls modelProgram.globals :=
  modelProgram.wellTyped "selectNextThread" _ rfl

/-- Whatever `selectNextThread` returns under the model's tables is a `State`. -/
theorem selectNextThread.apply_hasType_modelProgram {args : List Value} {v : Value}
    (h : selectNextThread.Apply modelProgram.typeDecls modelProgram.globals args v) :
    v.HasType modelProgram.typeDecls (.struct "State") :=
  h.hasType modelProgram.wellTyped selectNextThread.wellTyped

/-- `selectNextThread` never goes wrong and always answers, given a well-formed `State` and a
`FileVersion`. -/
@[lgtm_progress, lgtm_result]
theorem selectNextThread.progress {td : TypeDecls} {gs : Globals} {state version : Value}
    (hDeclares : Model.Declares td gs) (hWellTyped : Globals.WellTyped td gs)
    (hWF : State.WellFormed td state)
    (hVersion : version.HasType td (.ind "FileVersion")) :
    ¬Stuck td (selectNextThread.callEnv gs [state, version]) selectNextThread.body ∧
      ∃ v, selectNextThread.Apply td gs [state, version] v := by
  obtain ⟨v, happly, -⟩ :=
    selectNextThread.apply_exists hDeclares hWellTyped hWF hVersion
  refine ⟨?_, v, happly⟩
  cases happly with
  | EApply _ _ hbody => exact Eval.not_stuck hbody

/-- If selectNextThread is given a well-formed state, it produces a well-formed state. -/
@[lgtm_well_formed]
theorem selectNextThread.preserves_wellFormed {td : TypeDecls} {gs : Globals}
    {state version s : Value}
    (hDeclares : Model.Declares td gs)
    (hWellTyped : Globals.WellTyped td gs)
    (hWF : State.WellFormed td state)
    (h : selectNextThread.Apply td gs [state, version] s) :
    State.WellFormed td s := by
  have hVersion : version.HasType td (.ind "FileVersion") := by
    cases h with | EApply _ hargs _ =>
    cases hargs with | cons _ _ hargs =>
    cases hargs with | cons _ hver _ => exact hver
  obtain ⟨v, happ, hv⟩ := selectNextThread.apply_exists hDeclares hWellTyped hWF hVersion
  exact (FuncDecl.Apply.unique h happ) ▸ hv

/-- `selectPreviousThread` checks against the model's tables. -/
theorem selectPreviousThread.wellTyped :
    selectPreviousThread.WellTyped modelProgram.typeDecls modelProgram.globals :=
  modelProgram.wellTyped "selectPreviousThread" _ rfl

/-- Whatever `selectPreviousThread` returns under the model's tables is a `State`. -/
theorem selectPreviousThread.apply_hasType_modelProgram {args : List Value} {v : Value}
    (h : selectPreviousThread.Apply modelProgram.typeDecls modelProgram.globals args v) :
    v.HasType modelProgram.typeDecls (.struct "State") :=
  h.hasType modelProgram.wellTyped selectPreviousThread.wellTyped

/-- `selectPreviousThread` never goes wrong and always answers, under
`selectNextThread.progress`'s hypotheses. -/
@[lgtm_progress, lgtm_result]
theorem selectPreviousThread.progress {td : TypeDecls} {gs : Globals} {state version : Value}
    (hDeclares : Model.Declares td gs) (hWellTyped : Globals.WellTyped td gs)
    (hWF : State.WellFormed td state)
    (hVersion : version.HasType td (.ind "FileVersion")) :
    ¬Stuck td (selectPreviousThread.callEnv gs [state, version]) selectPreviousThread.body ∧
      ∃ v, selectPreviousThread.Apply td gs [state, version] v := by
  obtain ⟨v, happly, -⟩ :=
    selectPreviousThread.apply_exists hDeclares hWellTyped hWF hVersion
  refine ⟨?_, v, happly⟩
  cases happly with
  | EApply _ _ hbody => exact Eval.not_stuck hbody

/-- If selectPreviousThread is given a well-formed state, it produces a well-formed state. -/
@[lgtm_well_formed]
theorem selectPreviousThread.preserves_wellFormed {td : TypeDecls} {gs : Globals}
    {state version s : Value}
    (hDeclares : Model.Declares td gs)
    (hWellTyped : Globals.WellTyped td gs)
    (hWF : State.WellFormed td state)
    (h : selectPreviousThread.Apply td gs [state, version] s) :
    State.WellFormed td s := by
  have hVersion : version.HasType td (.ind "FileVersion") := by
    cases h with | EApply _ hargs _ =>
    cases hargs with | cons _ _ hargs =>
    cases hargs with | cons _ hver _ => exact hver
  obtain ⟨v, happ, hv⟩ := selectPreviousThread.apply_exists hDeclares hWellTyped hWF hVersion
  exact (FuncDecl.Apply.unique h happ) ▸ hv

/-- `selectNextComment` checks against the model's tables. -/
theorem selectNextComment.wellTyped :
    selectNextComment.WellTyped modelProgram.typeDecls modelProgram.globals :=
  modelProgram.wellTyped "selectNextComment" _ rfl

/-- Whatever `selectNextComment` returns under the model's tables is a `State`. -/
theorem selectNextComment.apply_hasType_modelProgram {args : List Value} {v : Value}
    (h : selectNextComment.Apply modelProgram.typeDecls modelProgram.globals args v) :
    v.HasType modelProgram.typeDecls (.struct "State") :=
  h.hasType modelProgram.wellTyped selectNextComment.wellTyped

/-- `selectNextComment` never goes wrong and always answers, given a well-formed `State`. -/
@[lgtm_progress, lgtm_result]
theorem selectNextComment.progress {td : TypeDecls} {gs : Globals} {state : Value}
    (hDeclares : Model.Declares td gs) (hWellTyped : Globals.WellTyped td gs)
    (hWF : State.WellFormed td state) :
    ¬Stuck td (selectNextComment.callEnv gs [state]) selectNextComment.body ∧
      ∃ v, selectNextComment.Apply td gs [state] v := by
  obtain ⟨v, happly, -⟩ := selectNextComment.apply_exists hDeclares hWellTyped hWF
  refine ⟨?_, v, happly⟩
  cases happly with
  | EApply _ _ hbody => exact Eval.not_stuck hbody

/-- If selectNextComment is given a well-formed state, it produces a well-formed state. -/
@[lgtm_well_formed]
theorem selectNextComment.preserves_wellFormed {td : TypeDecls} {gs : Globals}
    {state s : Value}
    (hDeclares : Model.Declares td gs)
    (hWellTyped : Globals.WellTyped td gs)
    (hWF : State.WellFormed td state)
    (h : selectNextComment.Apply td gs [state] s) :
    State.WellFormed td s := by
  obtain ⟨v, happ, hv⟩ := selectNextComment.apply_exists hDeclares hWellTyped hWF
  exact (FuncDecl.Apply.unique h happ) ▸ hv

/-- `selectPreviousComment` checks against the model's tables. -/
theorem selectPreviousComment.wellTyped :
    selectPreviousComment.WellTyped modelProgram.typeDecls modelProgram.globals :=
  modelProgram.wellTyped "selectPreviousComment" _ rfl

/-- Whatever `selectPreviousComment` returns under the model's tables is a `State`. -/
theorem selectPreviousComment.apply_hasType_modelProgram {args : List Value} {v : Value}
    (h : selectPreviousComment.Apply modelProgram.typeDecls modelProgram.globals args v) :
    v.HasType modelProgram.typeDecls (.struct "State") :=
  h.hasType modelProgram.wellTyped selectPreviousComment.wellTyped

/-- `selectPreviousComment` never goes wrong and always answers, under
`selectNextComment.progress`'s hypotheses. -/
@[lgtm_progress, lgtm_result]
theorem selectPreviousComment.progress {td : TypeDecls} {gs : Globals} {state : Value}
    (hDeclares : Model.Declares td gs) (hWellTyped : Globals.WellTyped td gs)
    (hWF : State.WellFormed td state) :
    ¬Stuck td (selectPreviousComment.callEnv gs [state]) selectPreviousComment.body ∧
      ∃ v, selectPreviousComment.Apply td gs [state] v := by
  obtain ⟨v, happly, -⟩ := selectPreviousComment.apply_exists hDeclares hWellTyped hWF
  refine ⟨?_, v, happly⟩
  cases happly with
  | EApply _ _ hbody => exact Eval.not_stuck hbody

/-- If selectPreviousComment is given a well-formed state, it produces a well-formed state. -/
@[lgtm_well_formed]
theorem selectPreviousComment.preserves_wellFormed {td : TypeDecls} {gs : Globals}
    {state s : Value}
    (hDeclares : Model.Declares td gs)
    (hWellTyped : Globals.WellTyped td gs)
    (hWF : State.WellFormed td state)
    (h : selectPreviousComment.Apply td gs [state] s) :
    State.WellFormed td s := by
  obtain ⟨v, happ, hv⟩ := selectPreviousComment.apply_exists hDeclares hWellTyped hWF
  exact (FuncDecl.Apply.unique h happ) ▸ hv

/-- `topLevelThreads` never goes wrong and always answers, given a well-formed manager whose
top-level pool is well formed, covered by the manager and has every root registered. -/
@[lgtm_progress, lgtm_result]
theorem topLevelThreads.progress {td : TypeDecls} {gs : Globals} {manager threads : Value}
    (hDeclares : Model.Declares td gs)
    (hManagerWF : CommentManager.WellFormed td manager)
    (hField : manager.field? "topLevelThreads" = some threads)
    (hThreadsWF : CommentThreads.WellFormed td threads)
    (hCovered : CommentThreads.NodesCovered manager threads)
    (hRoots : CommentThreads.RootsRegistered threads) :
    ¬Stuck td (topLevelThreads.callEnv gs [manager]) topLevelThreads.body ∧
      ∃ v, topLevelThreads.Apply td gs [manager] v := by
  obtain ⟨ts, happ, -⟩ :=
    CommentThreads.toThreadsOrdered.apply_exists hDeclares hThreadsWF hManagerWF hCovered hRoots
  have happly : topLevelThreads.Apply td gs [manager] (.list ts) :=
    .EApply _ (.cons "manager" hManagerWF.hasType .nil)
      (Eval.Yields.app_global (by yields_lookup using hDeclares.toThreadsOrdered) (by yields_lookup)
        (.cons (.structGet (.varRef (by yields_lookup)) hField)
          (.cons (.varRef (by yields_lookup)) .nil)) happ)
  refine ⟨?_, _, happly⟩
  cases happly with
  | EApply _ _ hbody => exact Eval.not_stuck hbody

/-- `modifiedFileCommentCount` never goes wrong and always answers on a well-formed STATE, for
any FILE-REF among its modified files. -/
@[lgtm_progress, lgtm_result]
theorem ModifiedFileManager.modifiedFileCommentCount.progress {td : TypeDecls} {gs : Globals}
    {state fileRef fm : Value} {refs : List Value}
    (hDeclares : Model.Declares td gs)
    (hWF : State.WellFormed td state)
    (hfm : state.field? "fileManager" = some fm)
    (hmf : fm.field? "modifiedFiles" = some (.list refs))
    (hmem : fileRef ∈ refs) :
    ¬Stuck td (ModifiedFileManager.modifiedFileCommentCount.callEnv gs [state, fileRef])
        ModifiedFileManager.modifiedFileCommentCount.body ∧
      ∃ v, ModifiedFileManager.modifiedFileCommentCount.Apply td gs [state, fileRef] v := by
  have hd := hDeclares.toDeclaresTypes
  obtain ⟨ffvs, kvs, hfmF, hState, -, hvs⟩ := State.fileManagerFields hd hWF.hasType
  obtain rfl := Option.some.inj (hfmF.symm.trans hfm)
  have hFileRef := State.modifiedFiles_hasType hd hWF.hasType hfmF hmf fileRef hmem
  obtain ⟨fs, hTracked⟩ := hWF.filesTracked _ kvs refs fileRef hfmF hState hmf hmem
  obtain ⟨k', hmem'⟩ := KeyValues.mem_of_lookup? hTracked
  have hfs := hvs _ hmem'
  obtain ⟨b, hb, hbt⟩ := Value.hasType_field hfs hd.modifiedFileState (f := "baseThreads")
    (t := .struct "CommentThreads") rfl
  obtain ⟨c, hc, hct⟩ := Value.hasType_field hfs hd.modifiedFileState (f := "currentThreads")
    (t := .struct "CommentThreads") rfl
  obtain ⟨nb, hnb⟩ := CommentThreads.commentCount.apply_exists (gs := gs) hd hbt
  obtain ⟨nc, hnc⟩ := CommentThreads.commentCount.apply_exists (gs := gs) hd hct
  have happly : ModifiedFileManager.modifiedFileCommentCount.Apply td gs [state, fileRef]
      (.int (nb + nc)) :=
    .EApply _ (.cons "state" hWF.hasType (.cons "fileRef" hFileRef .nil))
      (Eval.Yields.let_ (.optionMatch_some (.hashmapGet
          (.structGet (.structGet (.varRef (by yields_lookup)) hfmF) hState)
          (.varRef (by yields_lookup)) hTracked) (.varRef (by yields_lookup)))
        (.plus
          (Eval.Yields.app_global (by yields_lookup using hDeclares.commentCount) (by yields_lookup)
            (.cons (.structGet (.varRef (by yields_lookup)) hb) .nil) hnb)
          (Eval.Yields.app_global (by yields_lookup using hDeclares.commentCount) (by yields_lookup)
            (.cons (.structGet (.varRef (by yields_lookup)) hc) .nil) hnc)))
  refine ⟨?_, _, happly⟩
  cases happly with
  | EApply _ _ hbody => exact Eval.not_stuck hbody

end
