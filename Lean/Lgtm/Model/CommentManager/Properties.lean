module

public import Lgtm.Lang.Eval
public import Lgtm.Lang.Eval.Builtins
public import Lgtm.Lang.Value
public import Lgtm.Model.Basic.WellFormed
public import Lgtm.Model.CommentManager.Operations

/-! # Reading a comment out of the manager

Relates the `CommentManager.get` declaration to `CommentManager.get?`, which the invariants use. -/

@[expose] public section

theorem CommentManager.get.eq_get? {td : TypeDecls} {gs : Globals} {manager ref c : Value}
    (h : CommentManager.get.Apply td gs [manager, ref] (.option (some c))) :
    CommentManager.get? manager ref = some c := by
  obtain ⟨-, -, hbody⟩ := h
  obtain ⟨kvs, vk, hm, hk, hlookup⟩ := Eval.hashmapGet_inv hbody
  obtain ⟨_n, _fvs, hs, hf⟩ := Eval.structGet_inv hm
  have hlm := Eval.varRef_inv hs
  have hlk := Eval.varRef_inv hk
  simp [lgtm_env, CommentManager.get] at hlm hlk
  subst hlm
  subst hlk
  simp [CommentManager.get?, Value.lookupField?, Value.field?, hf, hlookup]

/-- Converse of `CommentManager.get.eq_get?`.  Building the call needs the arguments' types, so
unlike the inversion lemma this takes typing hypotheses. -/
theorem CommentManager.get.apply_of_get? {td : TypeDecls} {gs : Globals} {manager ref c : Value}
    (hmanager : manager.HasType td (.struct "CommentManager"))
    (href : ref.HasType td (.struct "CommentRef"))
    (h : CommentManager.get? manager ref = some c) :
    CommentManager.get.Apply td gs [manager, ref] (.option (some c)) := by
  obtain ⟨fvs, rfl⟩ := Value.eq_struct_of_hasType hmanager
  obtain ⟨kvs, hkvs, hlookup⟩ : ∃ kvs, fvs.lookup "comments" = some (.hashmap kvs) ∧
      KeyValues.lookup? kvs ref = some (some c) := by
    simp only [CommentManager.get?, Value.lookupField?, Value.field?] at h
    cases hfc : fvs.lookup "comments" with
    | none => simp [hfc] at h
    | some w =>
      cases w with
      | hashmap kvs => exact ⟨kvs, by simp, by simpa [hfc, Option.join_eq_some_iff] using h⟩
      | _ => simp [hfc] at h
  refine .EApply _ (.cons "manager" hmanager (.cons "ref" href .nil)) ?_
  have hm : Eval td ((CommentManager.get).callEnv gs [.struct "CommentManager" fvs, ref])
      (.varRef "manager") (.struct "CommentManager" fvs) :=
    Eval.EVarRef _ (by simp [lgtm_env, CommentManager.get])
  have hk : Eval td ((CommentManager.get).callEnv gs [.struct "CommentManager" fvs, ref])
      (.varRef "ref") ref :=
    Eval.EVarRef _ (by simp [lgtm_env, CommentManager.get])
  exact Eval.hashmapGet_intro (Eval.EStructGet _ _ hm hkvs) hk hlookup

end
