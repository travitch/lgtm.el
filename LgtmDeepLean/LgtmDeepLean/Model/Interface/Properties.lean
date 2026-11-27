module

public import LgtmDeepLean.Lang.Eval
public import LgtmDeepLean.Lang.Progress
public import LgtmDeepLean.Lang.TypeCheck
public import LgtmDeepLean.Lang.Value
public import LgtmDeepLean.Model.Interface.Operations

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

end
