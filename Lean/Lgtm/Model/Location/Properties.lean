module

public import Lgtm.Model.Location.Operations
meta import Lgtm.Model.Location.Operations

@[expose] public section

def CommentLocation.topLevelValue : Value := .ind "CommentLocation" "TopLevel" []

def ThreadLocation.topLevelValue : Value := .ind "ThreadLocation" "TopLevel" []

/-- `asThreadLocation` called on `TopLevel` returns `TopLevel`, under any tables. -/
theorem CommentLocation.asThreadLocation.topLevel {td : TypeDecls} {gs : Globals} {tl : Value}
    (h : CommentLocation.asThreadLocation.Apply td gs [CommentLocation.topLevelValue] tl) :
    tl = ThreadLocation.topLevelValue := by
  obtain ⟨-, -, hbody⟩ := h
  cases hbody with
  | EIndMatch _ _ hs halt hb =>
    cases hs with
    | EVarRef _ hls =>
      simp [lgtm_env, CommentLocation.asThreadLocation, CommentLocation.topLevelValue] at hls
      obtain ⟨rfl, rfl, rfl⟩ := hls
      simp [List.lookup] at halt
      obtain ⟨rfl, rfl⟩ := halt
      cases hb with
      | EIndNew _ _ _ hlen _ =>
          simp [ThreadLocation.topLevelValue, List.eq_nil_of_length_eq_zero hlen.symm]

theorem ThreadLocation.isTopLevel.topLevel {td : TypeDecls} {gs : Globals} {res : Value}
    (h : ThreadLocation.isTopLevel.Apply td gs [ThreadLocation.topLevelValue] res) :
    res = .bool true := by
  obtain ⟨-, -, hbody⟩ := h
  cases hbody with
  | EIndMatch _ _ hs halt hb =>
    cases hs with
    | EVarRef _ hls =>
      simp [lgtm_env, ThreadLocation.isTopLevel, ThreadLocation.topLevelValue] at hls
      obtain ⟨rfl, rfl, rfl⟩ := hls
      simp [List.lookup] at halt
      obtain ⟨rfl, rfl⟩ := halt
      cases hb with
      | EBoolLit _ => rfl

theorem CommentLocation.topLevel_asThreadLocation_isTopLevel {td : TypeDecls} {gs : Globals}
    {tl res : Value}
    (htl : CommentLocation.asThreadLocation.Apply td gs [CommentLocation.topLevelValue] tl)
    (hres : ThreadLocation.isTopLevel.Apply td gs [tl] res) : res = .bool true :=
  ThreadLocation.isTopLevel.topLevel (CommentLocation.asThreadLocation.topLevel htl ▸ hres)

def locationTypes : TypeDecls :=
  { ss := Structs.ofDecls [CommentFileLocation]
    is := Inductives.ofDecls [ThreadLocation, CommentLocation] }

#guard (CommentLocation.asThreadLocation.check locationTypes []).isOk
#guard (ThreadLocation.isTopLevel.check locationTypes []).isOk

/-- `TopLevel` is well typed at either inductive in `locationTypes`. -/
theorem hasType_topLevel {name : String} {d : InductiveDecl}
    (hd : locationTypes.is.lookup name = some d) (hc : d.constructors.lookup "TopLevel" = some []) :
    Value.HasType locationTypes (.ind name "TopLevel" []) (.ind name) :=
  .ind hd hc rfl (by simp)

theorem eval_asThreadLocation_topLevel :
    CommentLocation.asThreadLocation.Apply locationTypes [] [CommentLocation.topLevelValue]
      ThreadLocation.topLevelValue :=
  .EApply _ (.cons "loc" (hasType_topLevel rfl rfl) .nil)
    (.EIndMatch _ _ (.EVarRef "loc" rfl) rfl (.EIndNew (vs := []) _ _ _ rfl (by simp)))

theorem eval_isTopLevel_topLevel :
    ThreadLocation.isTopLevel.Apply locationTypes [] [ThreadLocation.topLevelValue] (.bool true) :=
  .EApply _ (.cons "l" (hasType_topLevel rfl rfl) .nil)
    (.EIndMatch _ _ (.EVarRef "l" rfl) rfl (.EBoolLit true))

/-- Converting `TopLevel` yields a thread location on which `isTopLevel` returns `true`. -/
theorem exists_topLevel_asThreadLocation_isTopLevel :
    ∃ tl, CommentLocation.asThreadLocation.Apply locationTypes [] [CommentLocation.topLevelValue] tl
      ∧ ThreadLocation.isTopLevel.Apply locationTypes [] [tl] (.bool true) :=
  ⟨_, eval_asThreadLocation_topLevel, eval_isTopLevel_topLevel⟩

end
