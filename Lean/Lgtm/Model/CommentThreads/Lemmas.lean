module

public import Lgtm.Lang.Eval.Yields
public import Lgtm.Lang.Progress
meta import Lgtm.Lang.Syntax
public import Lgtm.Lang.Value
public import Lgtm.Model.Basic.WellFormed
public import Lgtm.Model.CommentManager.Properties
public import Lgtm.Model.CommentThreads.Helpers
public import Lgtm.Model.CommentThreads.Operations
public import Lgtm.Model.CommentThreads.Properties.Assemble
public import Lgtm.Model.CommentThreads.Properties.Nodup
public import Lgtm.Model.CommentThreads.Properties.Sorted
public import Lgtm.Model.Program

/-! # Support lemmas for the `CommentThreads` navigation properties

The shared bodies of `nextCommentInThread`/`previousCommentInThread` and `nextThread`/`previousThread`,
the existence and inversion lemmas for calls to them, and the list facts those need.  The
correctness statements they serve are in `Model.CommentThreads.Properties`. -/

@[expose] public section


/-- The body `nextCommentInThread` and `previousCommentInThread` share, with the index they read the
answer at left open: one computes `Comparable.min(i + 1, List.length(…) - 1)` there and the other
`Comparable.max(0, i - 1)`, and nothing else about the two differs.

What holds this to them is that `CommentThreads.commentInThread.apply_exists` is applied to each at
`rfl`, so a change to either body that is not a change to that index stops compiling at the call
rather than leaving the shared proof proving something about a body nothing declares.

The index read is written out rather than spelled `linearizedCommentRefs[nextIndex]`: those brackets
are read by the type of what they index, and a fragment elaborates in no context, so nothing here
would say the read is of a list rather than of a hashmap. -/
def CommentThreads.commentInThread.body (nextIndex : Expression) : Expression :=
  [lgtm| let selectedThread := selection.thread;
    let linearizedComments := CommentThread.linearize(threads, manager, selectedThread);
    let linearizedCommentRefs := List.map(linearizedComments, fun (c : struct Comment) => c.ref);
    let currentlySelectedRef := selection.comment;
    let matchesSelectedRef := fun (ref : struct CommentRef) => ref == currentlySelectedRef;
    let currentlySelectedIndex := match List.findIndex(linearizedCommentRefs, matchesSelectedRef) with
      | none => (unreachable "The selected comment must exist in the linearized thread" : int)
      | some(idx) => idx;
    let nextIndex := ~(nextIndex);
    let nextCommentRef :=
      match ~(Expression.prim (.builtin .listIndex) []
          [.varRef "linearizedCommentRefs", .varRef "nextIndex"]) with
      | none => (unreachable "The next comment index must exist in the linearized comment list" : struct CommentRef)
      | some(r) => r;
    new SelectedComment { version = selection.version, thread = selection.thread, comment = nextCommentRef }]

/-- The second conjunct for either declaration: a call has a value, which is where the
`unreachable`s are paid for.

`Eval` has no rule for the form, so building a derivation *is* showing no branch that reaches one
is taken.  The search finds an index because the selected ref occurs among the refs of the
linearized thread — `CommentThread.linearize_hasAllThreadComments` at `ref`, with
`hManagerWF.refMatchesKey` to turn the comment the manager holds back into the ref the mapping read
off it — and `exists_first_of_mem` is what turns that into the split
`Eval.Yields.listFindIndex_found` needs.

`CommentRef.beq?_eq_some` is what the `==` costs, at each of: it has an answer at all, it is
`false` at every ref before the selected one, and it is `true` at the selected one.

`hparams` and `hbody` are how a declaration is named; both are `rfl` at a call, and `hbody` is what
stops this being applied to a body it is not the proof of.

The second `unreachable` is the caller's, and it is the only thing that is.  `hIndex` says what the
index the body computes evaluates to at the environment the `let`s before it built, and `hInRange`
says that position is one the list has — of a *found* index `i`, which is all either caller gets to
know about it.  Neither mentions how `i` was found, so neither can be discharged by anything but
arithmetic, which is what makes the split here the whole of the difference between the two. -/
theorem CommentThreads.commentInThread.apply_exists {td : TypeDecls} {gs : Globals}
    {d : FuncDecl} {nextIndex : Expression} {idxOf : List Value → Int → Int}
    {threads manager selection thread ref rootRef : Value}
    (hparams : d.parameters = [("threads", Ty.struct "CommentThreads"),
      ("manager", .struct "CommentManager"), ("selection", .struct "SelectedComment")])
    (hbody : d.body = CommentThreads.commentInThread.body nextIndex)
    (hWellTyped : Globals.WellTyped td gs)
    (hDeclares : Model.Declares td gs)
    (hThreadsWF : CommentThreads.WellFormed td threads)
    (hManagerWF : CommentManager.WellFormed td manager)
    (hCovered : CommentThreads.NodesCovered manager threads)
    (hSelection : selection.HasType td (.struct "SelectedComment"))
    (hThread : selection.field? "thread" = some thread)
    (hRef : selection.field? "comment" = some ref)
    (hNode : CommentThreads.node? threads rootRef = some thread)
    (hHasRef : CommentThread.HasRef threads thread ref)
    (hIndex : ∀ (refs : List Value) (i : Int) (env : Env), 0 ≤ i → i < (refs.length : Int) →
      env.lookup "linearizedCommentRefs" = some (.list refs) →
      env.lookup "currentlySelectedIndex" = some (.int i) →
      Eval.Yields td env nextIndex (.int (idxOf refs i)))
    (hInRange : ∀ (refs : List Value) (i : Int), 0 ≤ i → i < (refs.length : Int) →
      ∃ w, Value.index? refs (idxOf refs i) = some w) :
    ∃ v, d.Apply td gs [threads, manager, selection] v := by
  obtain ⟨ver, hverField, -⟩ := Value.hasType_field hSelection hDeclares.selectedComment
    (f := "version") (t := .ind "FileVersion") rfl
  have hrefTy : ref.HasType td (.struct "CommentRef") := by
    obtain ⟨w, hw, hwTy⟩ := Value.hasType_field hSelection hDeclares.selectedComment
      (f := "comment") (t := .struct "CommentRef") rfl
    obtain rfl : w = ref := Option.some.inj (hw.symm.trans hRef)
    exact hwTy
  -- The linearized thread, and the comments it holds.
  obtain ⟨cs, happly⟩ :=
    CommentThread.linearize.apply_exists hDeclares hThreadsWF hManagerWF hCovered hNode
  have hcsTy : ∀ w ∈ cs, w.HasType td (.struct "Comment") := by
    cases happly.hasType hWellTyped (hWellTyped _ _ hDeclares.linearize) with
    | list h => exact h
  -- One ref per comment: the list the mapping produces, built from one witness per element.
  obtain ⟨refs, hrlen, hrall⟩ := exists_zip_of_forall_exists (l := cs)
    (P := fun (c r : Value) => c.field? "ref" = some r)
    fun c hc => by
      obtain ⟨rv, hrv, -⟩ := Value.hasType_field (hcsTy c hc) hDeclares.comment
        (f := "ref") (t := .struct "CommentRef") rfl
      exact ⟨rv, hrv⟩
  have hrefsTy : ∀ w ∈ refs, w.HasType td (.struct "CommentRef") := by
    intro w hw
    obtain ⟨c, hp⟩ := exists_mem_zip_of_mem_right hrlen hw
    obtain ⟨rv, hrv, hrvTy⟩ := Value.hasType_field (hcsTy c (List.of_mem_zip hp).1)
      hDeclares.comment (f := "ref") (t := .struct "CommentRef") rfl
    obtain rfl : rv = w := Option.some.inj (hrv.symm.trans (hrall (c, w) hp))
    exact hrvTy
  -- The selected ref is one of them, which is what rules out the first `unreachable`.
  obtain ⟨c₀, hget₀, hmem₀⟩ :=
    CommentThread.linearize_hasAllThreadComments hDeclares happly ref hHasRef
  have hrefMem : ref ∈ refs := by
    obtain ⟨r₀, hp₀⟩ := exists_mem_zip_of_mem_left hrlen hmem₀
    obtain rfl : r₀ = ref := Option.some.inj
      ((hrall (c₀, r₀) hp₀).symm.trans (hManagerWF.refMatchesKey ref c₀ hget₀))
    exact (List.of_mem_zip hp₀).2
  obtain ⟨pre, wsel, post, hsplit, hpre, hwsel⟩ :=
    exists_first_of_mem (fun y => y = ref) hrefMem rfl
  rw [hwsel] at hsplit
  have hlen : refs.length = pre.length + 1 + post.length := by
    rw [hsplit, List.length_append, List.length_cons]
    omega
  -- The index read, at whichever position the body computes: the second `unreachable`.
  obtain ⟨rfinal, hrfinal⟩ := hInRange refs pre.length (by omega) (by omega)
  -- The selection the call answers with: the one it was given, at the ref the index found.
  have hargs : ArgsHaveType td d.parameters [threads, manager, selection] := by
    rw [hparams]
    exact .cons "threads" hThreadsWF.hasType
      (.cons "manager" hManagerWF.hasType (.cons "selection" hSelection .nil))
  refine ⟨.struct "SelectedComment" [("version", ver), ("thread", thread), ("comment", rfinal)],
    .EApply _ hargs ?_⟩
  simp only [hbody, FuncDecl.callEnv, hparams]
  -- `selectedThread`, and the list `linearize` returns for it.
  refine Eval.Yields.let_ (.structGet (.varRef (by yields_lookup)) hThread) ?_
  refine .let_ (.app_global (by yields_lookup using hDeclares.linearize) (by yields_lookup)
    (.cons (.varRef (by yields_lookup)) (.cons (.varRef (by yields_lookup))
      (.cons (.varRef (by yields_lookup)) .nil)))
    (by yields_lookup using happly)) ?_
  -- One ref per comment, read off the comment the mapping was handed.
  refine .let_ (.listMap (.varRef (by yields_lookup)) .lam hrlen ?calls) ?_
  case calls =>
    intro p hp
    have hcTy := hcsTy p.1 (List.of_mem_zip hp).1
    exact ⟨.cons "c" hcTy .nil, .structGet (.varRef (by yields_lookup)) (hrall p hp)⟩
  -- `currentlySelectedRef` and the closure that compares a ref against it.
  refine .let_ (.structGet (.varRef (by yields_lookup)) hRef) ?_
  refine .let_ .lam ?_
  -- `currentlySelectedIndex`: the search finds the selected ref, which is the first `unreachable`.
  refine .let_ (.optionMatch_some
    (.listFindIndex_found (pre := pre) (w := ref) (post := post)
      (.varRef (by rw [← hsplit]; yields_lookup)) (.varRef rfl) ?pre
      (.cons "ref" hrefTy .nil) ?sel)
    (.varRef (by yields_lookup))) ?_
  case pre =>
    intro u hu
    have huTy := hrefsTy u (by rw [hsplit]; simp [hu])
    obtain ⟨b, hb, hiff⟩ := CommentRef.beq?_eq_some hDeclares.commentRef huTy hrefTy
    obtain rfl : b = false := by
      cases b with
      | false => rfl
      | true => exact absurd (hiff.mp rfl) (hpre u hu)
    exact ⟨.cons "ref" huTy .nil,
      .equals (.varRef (by yields_lookup)) (.varRef (by yields_lookup)) hb⟩
  case sel =>
    obtain ⟨b, hb, hiff⟩ := CommentRef.beq?_eq_some hDeclares.commentRef hrefTy hrefTy
    obtain rfl : b = true := hiff.mpr rfl
    exact .equals (.varRef (by yields_lookup)) (.varRef (by yields_lookup)) hb
  -- `nextIndex`, which is the caller's, and the read at it.
  refine .let_ (hIndex refs pre.length _ (by omega) (by omega)
    (by yields_lookup) (by yields_lookup)) ?_
  refine .let_ (.optionMatch_some
    (.listIndex (.varRef (by yields_lookup)) (.varRef (by yields_lookup)) hrfinal)
    (.varRef (by yields_lookup))) ?_
  exact .structNew (.cons "version" (.structGet (.varRef (by yields_lookup)) hverField)
    (.cons "thread" (.structGet (.varRef (by yields_lookup)) hThread)
      (.cons "comment" (.varRef (by yields_lookup)) .nil)))

/-- `nextCommentInThread`'s own share of the construction: the index is
`min (i + 1) (length - 1)`, and it is in range because a found index is in range and the list it was
found in is therefore non-empty — the one step of this proof that is arithmetic rather than
invariant. -/
theorem CommentThreads.nextCommentInThread.apply_exists {td : TypeDecls} {gs : Globals}
    {threads manager selection thread ref rootRef : Value}
    (hWellTyped : Globals.WellTyped td gs)
    (hDeclares : Model.Declares td gs)
    (hThreadsWF : CommentThreads.WellFormed td threads)
    (hManagerWF : CommentManager.WellFormed td manager)
    (hCovered : CommentThreads.NodesCovered manager threads)
    (hSelection : selection.HasType td (.struct "SelectedComment"))
    (hThread : selection.field? "thread" = some thread)
    (hRef : selection.field? "comment" = some ref)
    (hNode : CommentThreads.node? threads rootRef = some thread)
    (hHasRef : CommentThread.HasRef threads thread ref) :
    ∃ v, CommentThreads.nextCommentInThread.Apply td gs [threads, manager, selection] v :=
  CommentThreads.commentInThread.apply_exists
    (idxOf := fun refs i => min (i + 1) ((refs.length : Int) - 1)) rfl rfl hWellTyped hDeclares
    hThreadsWF hManagerWF hCovered hSelection hThread hRef hNode hHasRef
    (fun _ _ _ _ _ hrefs hidx =>
      .min (.plus (.varRef hidx) .intLit) (.minus (.listLength (.varRef hrefs)) .intLit))
    fun refs i _ _ => by
      have h0 : ¬min (i + 1) ((refs.length : Int) - 1) < 0 := by omega
      have hidx : (min (i + 1) ((refs.length : Int) - 1)).toNat < refs.length := by omega
      exact ⟨refs[(min (i + 1) ((refs.length : Int) - 1)).toNat], by simp [Value.index?, h0]⟩

/-- `previousCommentInThread`'s own share: the index is `max 0 (i - 1)`, and it is in range because
a found index is and this one is no larger.

Unlike `nextCommentInThread`'s it needs nothing of the list's length, which is why `hIndex` here
does not read `linearizedCommentRefs` — the only asymmetry between the two. -/
theorem CommentThreads.previousCommentInThread.apply_exists {td : TypeDecls} {gs : Globals}
    {threads manager selection thread ref rootRef : Value}
    (hWellTyped : Globals.WellTyped td gs)
    (hDeclares : Model.Declares td gs)
    (hThreadsWF : CommentThreads.WellFormed td threads)
    (hManagerWF : CommentManager.WellFormed td manager)
    (hCovered : CommentThreads.NodesCovered manager threads)
    (hSelection : selection.HasType td (.struct "SelectedComment"))
    (hThread : selection.field? "thread" = some thread)
    (hRef : selection.field? "comment" = some ref)
    (hNode : CommentThreads.node? threads rootRef = some thread)
    (hHasRef : CommentThread.HasRef threads thread ref) :
    ∃ v, CommentThreads.previousCommentInThread.Apply td gs [threads, manager, selection] v :=
  CommentThreads.commentInThread.apply_exists (idxOf := fun _ i => max 0 (i - 1)) rfl rfl
    hWellTyped hDeclares hThreadsWF hManagerWF hCovered hSelection hThread hRef hNode hHasRef
    (fun _ _ _ _ _ _ hidx => .max .intLit (.minus (.varRef hidx) .intLit))
    fun refs i _ _ => by
      have h0 : ¬max 0 (i - 1) < 0 := by omega
      have hidx : (max 0 (i - 1)).toNat < refs.length := by omega
      exact ⟨refs[(max 0 (i - 1)).toNat], by simp [Value.index?, h0]⟩

/-- A call to either declaration taken apart: the answer keeps the selection's version and thread and
selects the ref at `idxOf refs i`, where `refs` are the refs of the linearized thread and `i` is the
position of the first of them the `==` accepted.

`hIndex` is the caller's share, the inversion of the index expression the two bodies differ in. -/
theorem CommentThreads.commentInThread.apply_inv {td : TypeDecls} {gs : Globals}
    {d : FuncDecl} {nextIndex : Expression} {idxOf : List Value → Int → Int}
    {threads manager selection v : Value}
    (hparams : d.parameters = [("threads", Ty.struct "CommentThreads"),
      ("manager", .struct "CommentManager"), ("selection", .struct "SelectedComment")])
    (hbody : d.body = CommentThreads.commentInThread.body nextIndex)
    (hDeclares : Model.Declares td gs)
    (hIndex : ∀ (refs : List Value) (i : Int) (env : Env) (w : Value),
      env.lookup "linearizedCommentRefs" = some (.list refs) →
      env.lookup "currentlySelectedIndex" = some (.int i) →
      Eval td env nextIndex w → w = .int (idxOf refs i))
    (h : d.Apply td gs [threads, manager, selection] v) :
    ∃ thread ref cs refs pre w post r,
      selection.field? "thread" = some thread ∧ selection.field? "comment" = some ref ∧
      CommentThread.linearize.Apply td gs [threads, manager, thread] (.list cs) ∧
      cs.length = refs.length ∧ (∀ p ∈ cs.zip refs, p.1.field? "ref" = some p.2) ∧
      refs = pre ++ w :: post ∧ (∀ u ∈ pre, u ≠ ref) ∧ Value.beq? w ref = some true ∧
      Value.index? refs (idxOf refs pre.length) = some r ∧
      v.field? "version" = selection.field? "version" ∧ v.field? "thread" = some thread ∧
      v.field? "comment" = some r := by
  cases h with
  | EApply _ hargs hev =>
  rw [hbody] at hev
  simp only [FuncDecl.callEnv, hparams, CommentThreads.commentInThread.body] at hev
  -- `selectedThread`
  obtain ⟨thread, hst, hev⟩ := Eval.let_inv hev
  obtain ⟨sn, sfvs, hsel, hthr⟩ := Eval.structGet_inv hst
  have hselEq := Eval.varRef_inv hsel
  simp [lgtm_env] at hselEq
  subst hselEq
  -- `linearizedComments`
  obtain ⟨csv, hlin, hev⟩ := Eval.let_inv hev
  obtain ⟨vs, hvlen, hvev, hlinApply⟩ := FuncDecl.apply_of_eval_app
    (by simpa [lgtm_env] using hDeclares.linearize) (by simp [lgtm_env]) hlin
  obtain rfl : vs = [threads, manager, thread] := Eval.Yields.eq_of_args hvev hvlen
    (.cons (.varRef (by simp [lgtm_env])) (.cons (.varRef (by simp [lgtm_env]))
      (.cons (.varRef (by simp [lgtm_env])) .nil)))
  -- `linearizedCommentRefs`
  obtain ⟨refsv, hmap, hev⟩ := Eval.let_inv hev
  obtain ⟨cs, refs, mcb, mcg, mps, mbody, hcsRef, hmlam, hlen, hmapev, rfl⟩ :=
    Eval.listMap_inv hmap
  have hcsEq := Eval.varRef_inv hcsRef
  simp [lgtm_env] at hcsEq
  subst hcsEq
  obtain ⟨rfl, rfl, rfl, rfl⟩ : _ ∧ _ ∧ _ ∧ _ := by
    simpa [lgtm_env, Value.closure.injEq] using Eval.lam_inv hmlam
  have hrefs : ∀ p ∈ cs.zip refs, p.1.field? "ref" = some p.2 := by
    intro p hp
    obtain ⟨cn, cfvs, hc, hcf⟩ := Eval.structGet_inv (hmapev p hp)
    have hcEq := Eval.varRef_inv hc
    simp [lgtm_env, Env.extend] at hcEq
    rw [hcEq]
    exact hcf
  -- `currentlySelectedRef` and `matchesSelectedRef`
  obtain ⟨ref, hcr, hev⟩ := Eval.let_inv hev
  obtain ⟨sn', sfvs', hsel', href⟩ := Eval.structGet_inv hcr
  have hselEq' := Eval.varRef_inv hsel'
  simp [lgtm_env] at hselEq'
  obtain ⟨rfl, rfl⟩ := hselEq'
  obtain ⟨mclo, hmlam', hev⟩ := Eval.let_inv hev
  obtain rfl := Eval.lam_inv hmlam'
  -- `currentlySelectedIndex`: the search found the first ref the `==` accepted
  obtain ⟨iV, hidx, hev⟩ := Eval.let_inv hev
  obtain ⟨iw, hfind, hidxv⟩ := Eval.optionMatch_unreachable_inv hidx
  have hiEq := Eval.varRef_inv hidxv
  simp [lgtm_env] at hiEq
  subst hiEq
  obtain ⟨vs2, fcb, fcg, fps, fbody, hl2, hf2, hcases⟩ := Eval.listFindIndex_inv hfind
  have hl2Eq := Eval.varRef_inv hl2
  simp [lgtm_env] at hl2Eq
  subst hl2Eq
  have hf2Eq := Eval.varRef_inv hf2
  simp [lgtm_env, Env.closure, Value.closure.injEq] at hf2Eq
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hf2Eq
  obtain ⟨pre, w, post, hsplit, hpre, hw, hv⟩ :=
    hcases.resolve_right (by rintro ⟨-, hv⟩; simp at hv)
  obtain rfl : iw = .int (pre.length : Int) := by simpa using hv
  have hne : ∀ u ∈ pre, u ≠ ref := by
    intro u hu
    cases hpre u hu with
    | EEquals _ _ h1 h2 hb =>
      have e1 := Eval.varRef_inv h1
      have e2 := Eval.varRef_inv h2
      simp [lgtm_env, Env.extend] at e1 e2
      subst e1 e2
      exact Value.ne_of_beq? hb
  have hwref : Value.beq? w ref = some true := by
    cases hw with
    | EEquals _ _ h1 h2 hb =>
      have e1 := Eval.varRef_inv h1
      have e2 := Eval.varRef_inv h2
      simp [lgtm_env, Env.extend] at e1 e2
      subst e1 e2
      exact hb
  -- `nextIndex`, which is the caller's, and the read at it
  obtain ⟨nI, hnI, hev⟩ := Eval.let_inv hev
  obtain rfl := hIndex refs pre.length _ nI (by simp [lgtm_env]) (by simp [lgtm_env]) hnI
  obtain ⟨rV, hrm, hev⟩ := Eval.let_inv hev
  obtain ⟨r, hli, hrv⟩ := Eval.optionMatch_unreachable_inv hrm
  have hrEq := Eval.varRef_inv hrv
  simp [lgtm_env] at hrEq
  subst hrEq
  obtain ⟨vs3, n, hl3, hn3, hidxEq⟩ := Eval.listIndex_inv hli
  have hl3Eq := Eval.varRef_inv hl3
  have hn3Eq := Eval.varRef_inv hn3
  simp [lgtm_env] at hl3Eq hn3Eq
  subst hl3Eq hn3Eq
  -- the selection the call answers with
  cases hev with
  | @EStructNew fvs _ _ _ hnames hfields =>
  rcases fvs with _ | ⟨⟨f₁, a₁⟩, _ | ⟨⟨f₂, a₂⟩, _ | ⟨⟨f₃, a₃⟩, _ | ⟨_, _⟩⟩⟩⟩ <;>
    simp at hnames
  obtain ⟨rfl, rfl, rfl⟩ := hnames
  have hver := hfields (("version", (Expression.varRef "selection").structGet "version"),
    ("version", a₁)) (by simp)
  have hthr' := hfields (("thread", (Expression.varRef "selection").structGet "thread"),
    ("thread", a₂)) (by simp)
  have hcom := hfields (("comment", Expression.varRef "nextCommentRef"), ("comment", a₃)) (by simp)
  simp only at hver hthr' hcom
  obtain ⟨_, _, hs₁, hf₁⟩ := Eval.structGet_inv hver
  obtain ⟨_, _, hs₂, hf₂⟩ := Eval.structGet_inv hthr'
  have hs₁Eq := Eval.varRef_inv hs₁
  have hs₂Eq := Eval.varRef_inv hs₂
  have hcomEq := Eval.varRef_inv hcom
  simp [lgtm_env] at hs₁Eq hs₂Eq hcomEq
  obtain ⟨rfl, rfl⟩ := hs₁Eq
  obtain ⟨rfl, rfl⟩ := hs₂Eq
  subst hcomEq
  obtain rfl : a₂ = thread := Option.some.inj (hf₂.symm.trans hthr)
  refine ⟨a₂, ref, cs, refs, pre, w, post, r, hthr, href, hlinApply, hlen, hrefs, hsplit, hne,
    hwref, by simpa using hidxEq.symm, ?_, ?_, ?_⟩ <;>
    simp [Value.field?, List.lookup_cons, hf₁]

/-- `CommentThreads.commentInThread.apply_inv` at `previousCommentInThread`'s index. -/
theorem CommentThreads.previousCommentInThread.apply_inv {td : TypeDecls} {gs : Globals}
    {threads manager selection v : Value}
    (hDeclares : Model.Declares td gs)
    (h : CommentThreads.previousCommentInThread.Apply td gs [threads, manager, selection] v) :
    ∃ thread ref cs refs pre w post r,
      selection.field? "thread" = some thread ∧ selection.field? "comment" = some ref ∧
      CommentThread.linearize.Apply td gs [threads, manager, thread] (.list cs) ∧
      cs.length = refs.length ∧ (∀ p ∈ cs.zip refs, p.1.field? "ref" = some p.2) ∧
      refs = pre ++ w :: post ∧ (∀ u ∈ pre, u ≠ ref) ∧ Value.beq? w ref = some true ∧
      Value.index? refs (max 0 ((pre.length : Int) - 1)) = some r ∧
      v.field? "version" = selection.field? "version" ∧ v.field? "thread" = some thread ∧
      v.field? "comment" = some r :=
  CommentThreads.commentInThread.apply_inv (idxOf := fun _ i => max 0 (i - 1)) rfl rfl hDeclares
    (fun _ i _ _ _ hidx hev => by
      obtain ⟨_, _, h₁, h₂, rfl⟩ := Eval.max_inv hev
      obtain ⟨a, b, ha, hb, e₂⟩ := Eval.minus_inv h₂
      have e₁ := Eval.intLit_inv h₁
      have ea := Eval.varRef_inv ha
      have eb := Eval.intLit_inv hb
      rw [hidx] at ea
      simp only [Value.int.injEq, Option.some.injEq] at e₁ e₂ ea eb
      subst e₁ e₂ ea eb
      rfl)
    h

/-- A declaration answers a call with one value. -/
theorem FuncDecl.Apply.unique {d : FuncDecl} {td : TypeDecls} {gs : Globals}
    {args : List Value} {v w : Value} (h₁ : d.Apply td gs args v) (h₂ : d.Apply td gs args w) :
    v = w := by
  cases h₁ with
  | EApply _ _ hb₁ => cases h₂ with
    | EApply _ _ hb₂ => exact Eval.unique hb₁ hb₂

/-- `A ++ x :: B = C ++ x :: D` splits at the same place when `x` occurs in neither prefix. -/
theorem List.eq_of_append_cons_of_not_mem {α : Type} {A B C D : List α} {x : α}
    (h : A ++ x :: B = C ++ x :: D) (hA : x ∉ A) (hC : x ∉ C) : A = C := by
  induction A generalizing C with
  | nil =>
    cases C with
    | nil => rfl
    | cons y C =>
      obtain ⟨rfl, -⟩ := List.cons.inj h
      exact absurd List.mem_cons_self hC
  | cons a A ih =>
    cases C with
    | nil =>
      obtain ⟨rfl, -⟩ := List.cons.inj h
      exact absurd List.mem_cons_self hA
    | cons y C =>
      obtain ⟨rfl, h'⟩ := List.cons.inj h
      rw [ih h' (fun hm => hA (List.mem_cons_of_mem _ hm))
        (fun hm => hC (List.mem_cons_of_mem _ hm))]

/-- `CommentThreads.commentInThread.apply_inv` at `nextCommentInThread`'s index. -/
theorem CommentThreads.nextCommentInThread.apply_inv {td : TypeDecls} {gs : Globals}
    {threads manager selection v : Value}
    (hDeclares : Model.Declares td gs)
    (h : CommentThreads.nextCommentInThread.Apply td gs [threads, manager, selection] v) :
    ∃ thread ref cs refs pre w post r,
      selection.field? "thread" = some thread ∧ selection.field? "comment" = some ref ∧
      CommentThread.linearize.Apply td gs [threads, manager, thread] (.list cs) ∧
      cs.length = refs.length ∧ (∀ p ∈ cs.zip refs, p.1.field? "ref" = some p.2) ∧
      refs = pre ++ w :: post ∧ (∀ u ∈ pre, u ≠ ref) ∧ Value.beq? w ref = some true ∧
      Value.index? refs (min ((pre.length : Int) + 1) ((refs.length : Int) - 1)) = some r ∧
      v.field? "version" = selection.field? "version" ∧ v.field? "thread" = some thread ∧
      v.field? "comment" = some r :=
  CommentThreads.commentInThread.apply_inv
    (idxOf := fun refs i => min (i + 1) ((refs.length : Int) - 1)) rfl rfl hDeclares
    (fun refs i _ _ hrefs hidx hev => by
      obtain ⟨a, b, ha, hb, rfl⟩ := Eval.min_inv hev
      obtain ⟨a₁, a₂, ha₁, ha₂, ea⟩ := Eval.plus_inv ha
      obtain ⟨b₁, b₂, hb₁, hb₂, eb⟩ := Eval.minus_inv hb
      obtain ⟨vs, hvs, eb₁⟩ := Eval.listLength_inv hb₁
      have e₁ := Eval.varRef_inv ha₁
      have e₂ := Eval.intLit_inv ha₂
      have e₃ := Eval.varRef_inv hvs
      have e₄ := Eval.intLit_inv hb₂
      rw [hidx] at e₁
      rw [hrefs] at e₃
      simp only [Value.int.injEq, Value.list.injEq, Option.some.injEq] at ea eb eb₁ e₁ e₂ e₃ e₄
      subst ea eb eb₁ e₁ e₂ e₃ e₄
      rfl)
    h

/-- `nextCommentInThread.apply_inv` under the well-formedness hypotheses: the search found the
selected ref itself, which occurs once in the linearized thread. -/
theorem CommentThreads.nextCommentInThread.apply_inv_nodup {td : TypeDecls}
    {gs : Globals} {threads manager selection thread rootRef ref v : Value}
    (hDeclares : Model.Declares td gs)
    (hThreadsWF : CommentThreads.WellFormed td threads)
    (hManagerWF : CommentManager.WellFormed td manager)
    (hNode : CommentThreads.node? threads rootRef = some thread)
    (hThread : selection.field? "thread" = some thread)
    (hRef : selection.field? "comment" = some ref)
    (h : CommentThreads.nextCommentInThread.Apply td gs [threads, manager, selection] v) :
    ∃ cs refs pre post r,
      CommentThread.linearize.Apply td gs [threads, manager, thread] (.list cs) ∧
      cs.length = refs.length ∧ (∀ p ∈ cs.zip refs, p.1.field? "ref" = some p.2) ∧
      refs.Nodup ∧ refs = pre ++ ref :: post ∧ ref ∉ pre ∧
      Value.index? refs (min ((pre.length : Int) + 1) ((refs.length : Int) - 1)) = some r ∧
      v.field? "version" = selection.field? "version" ∧ v.field? "thread" = some thread ∧
      v.field? "comment" = some r := by
  obtain ⟨thread', ref', cs, refs, pre, w, post, r, hT, hR, hL, hlen, hrefs, hsplit, hne, hw,
    hidx, hver, hthr, hcom⟩ := CommentThreads.nextCommentInThread.apply_inv hDeclares h
  obtain rfl : thread = thread' := Option.some.inj (hThread.symm.trans hT)
  obtain rfl : ref = ref' := Option.some.inj (hRef.symm.trans hR)
  -- The ref the search accepted is the selected one: it is a `CommentRef`, which is rigid.
  have hwTy : w.HasType td (.struct "CommentRef") := by
    have hwMem : w ∈ refs := by rw [hsplit]; simp
    obtain ⟨c, hp⟩ := exists_mem_zip_of_mem_right hlen hwMem
    obtain ⟨-, hsound⟩ := CommentThread.linearize_nodup_sound hDeclares hThreadsWF hManagerWF
      thread rootRef cs hNode hL
    obtain ⟨r₀, -, hget⟩ := hsound c (List.of_mem_zip hp).1
    obtain ⟨rv, hrv, hrvTy⟩ := Value.hasType_field
      (CommentManager.hasType_get? hDeclares.toDeclaresTypes hManagerWF hget) hDeclares.comment
      (f := "ref") (t := .struct "CommentRef") rfl
    obtain rfl : rv = w := Option.some.inj (hrv.symm.trans (hrefs _ hp))
    exact hrvTy
  obtain rfl : ref = w := (CommentRef.eq_of_beq? hDeclares.toDeclaresTypes w ref hwTy hw).symm
  exact ⟨cs, refs, pre, post, r, hL, hlen, hrefs,
    CommentThread.linearize_refsNodup hDeclares hThreadsWF hManagerWF hNode hL hlen hrefs,
    hsplit, fun hm => hne ref hm rfl, hidx, hver, hthr, hcom⟩

/-- A `FileVersion` compares equal to itself: both constructors carry nothing. -/
theorem FileVersion.beq?_self {td : TypeDecls} {v : Value}
    (hd : td.is.lookup "FileVersion" = some FileVersion)
    (hv : v.HasType td (.ind "FileVersion")) : Value.beq? v v = some true := by
  cases hv with
  | @ind _ d c ts vs hd' hc hlen htys =>
    obtain rfl : d = FileVersion := Option.some.inj (hd'.symm.trans hd)
    have hts : ts = [] := by
      by_cases h1 : c = "Base"
      · subst h1
        simpa [FileVersion, List.lookup_cons] using hc.symm
      · by_cases h2 : c = "Current"
        · subst h2
          simpa [FileVersion, List.lookup_cons] using hc.symm
        · exfalso
          have e1 : (c == "Base") = false := by simpa using h1
          have e2 : (c == "Current") = false := by simpa using h2
          simp [FileVersion, List.lookup, e1, e2] at hc
    subst hts
    obtain rfl : vs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    simp [Value.beq?, Value.beqList?]

/-- Two splits of one list at a first element satisfying `P` are the same split. -/
theorem List.eq_of_append_cons_first {α : Type} {P : α → Prop} {A B C D : List α}
    {x y : α} (h : A ++ x :: B = C ++ y :: D) (hx : P x) (hy : P y)
    (hA : ∀ u ∈ A, ¬P u) (hC : ∀ u ∈ C, ¬P u) : A = C ∧ x = y ∧ B = D := by
  induction A generalizing C with
  | nil =>
    cases C with
    | nil => simpa using h
    | cons z C => exact absurd (by simpa using (List.cons.inj h).1 ▸ hx) (hC z List.mem_cons_self)
  | cons z A ih =>
    cases C with
    | nil => exact absurd (by simpa using (List.cons.inj h).1 ▸ hy) (hA z List.mem_cons_self)
    | cons w C =>
      obtain ⟨rfl, h'⟩ := List.cons.inj h
      obtain ⟨rfl, rfl, rfl⟩ := ih h' (fun u hu => hA u (List.mem_cons_of_mem _ hu))
        (fun u hu => hC u (List.mem_cons_of_mem _ hu))
      exact ⟨rfl, rfl, rfl⟩

/-- The selection `nextThread` and `previousThread` move on from: the one they are given, if it is in
the version asked for. -/
def CommentThreads.thread.current : Expression :=
  .optionMatch (.varRef "selection") (.optionNone (.struct "SelectedComment")) "s"
    (.ite (.equals (.varRef "version") (.structGet (.varRef "s") "version"))
      (.optionSome (.varRef "s")) (.optionNone (.struct "SelectedComment")))

/-- The body `nextThread` and `previousThread` share, with the index they read the answer at, the
names they bind it and the thread at it to, and the branch for another version left open.
`CommentThreads.thread.apply_inv` is applied to each at `rfl`, which is what holds this to them. -/
def CommentThreads.thread.body (idxName thrName : String)
    (nextIndex otherVersion : Expression) : Expression :=
  .let_ "orderedThreads"
    (.app (.varRef "CommentThreads.toThreadsOrdered") [.varRef "threads", .varRef "manager"])
    (.let_ "expectThreadAt"
      (.lam [("idx", .int)]
        (.optionMatch (.prim (.builtin .listIndex) [] [.varRef "orderedThreads", .varRef "idx"])
          (.unreachable (.struct "CommentThread") "Thread indexing is required to be total") "thread"
          (.varRef "thread")))
      (.let_ "current" CommentThreads.thread.current
        (.optionMatch (.varRef "current") otherVersion "selection"
          (.optionMatch
            (.prim (.builtin .listFindIndex) [] [.varRef "orderedThreads",
              .lam [("thread", .struct "CommentThread")]
                (.equals (.structGet (.varRef "thread") "value")
                  (.structGet (.structGet (.varRef "selection") "thread") "value"))])
            (.optionNone (.struct "SelectedComment")) "currentIndex"
            (.let_ idxName nextIndex
              (.let_ thrName (.app (.varRef "expectThreadAt") [.varRef idxName])
                (.optionSome (.structNew "SelectedComment"
                  [("version", .varRef "version"), ("thread", .varRef thrName),
                    ("comment", .structGet (.varRef thrName) "value")]))))))))

/-- What the search's `==` compared at a thread `u`: its root against the selected thread's. -/
def CommentThreads.thread.Compared (selection u : Value) (b : Bool) : Prop :=
  ∃ x s y, u.field? "value" = some x ∧ selection.field? "thread" = some s ∧
    s.field? "value" = some y ∧ Value.beq? x y = some b

/-- The search's `==` taken apart at one thread. -/
theorem CommentThreads.thread.compared_of_eval {td : TypeDecls} {env : Env}
    {selection u : Value} {b : Bool}
    (hsel : env.lookup "selection" = some selection) (hthread : env.lookup "thread" = some u)
    (h : Eval td env (.equals (.structGet (.varRef "thread") "value")
      (.structGet (.structGet (.varRef "selection") "thread") "value")) (.bool b)) :
    CommentThreads.thread.Compared selection u b := by
  cases h with
  | EEquals _ _ h1 h2 hb =>
    obtain ⟨_, _, hu, hx⟩ := Eval.structGet_inv h1
    obtain ⟨_, _, hs, hy⟩ := Eval.structGet_inv h2
    obtain ⟨_, _, hsv, hsf⟩ := Eval.structGet_inv hs
    obtain rfl : u = _ := Option.some.inj (hthread.symm.trans (Eval.varRef_inv hu))
    obtain rfl : selection = _ := Option.some.inj (hsel.symm.trans (Eval.varRef_inv hsv))
    exact ⟨_, _, _, hx, hsf, hy, hb⟩

/-- A call to either declaration at the selection's own version taken apart: the threads
`toThreadsOrdered` returned, and either the search found the first thread whose root the `==`
accepted and the answer selects the thread at `idxOf ts i`, or it found none and the answer is empty.

`hIndex` is the caller's share, the inversion of the index expression the two bodies differ in. -/
theorem CommentThreads.thread.apply_inv {td : TypeDecls} {gs : Globals} {d : FuncDecl}
    {idxName thrName : String} {nextIndex otherVersion : Expression}
    {idxOf : List Value → Int → Int} {threads manager version selection v : Value}
    (hparams : d.parameters = [("threads", Ty.struct "CommentThreads"),
      ("manager", .struct "CommentManager"), ("version", .ind "FileVersion"),
      ("selection", .option (.struct "SelectedComment"))])
    (hbody : d.body = CommentThreads.thread.body idxName thrName nextIndex otherVersion)
    (hidx₁ : idxName ≠ "expectThreadAt") (hidx₂ : idxName ≠ "version")
    (hthr : thrName ≠ "version")
    (hDeclares : Model.Declares td gs)
    (hIndex : ∀ (ts : List Value) (i : Int) (env : Env) (w : Value),
      env.lookup "orderedThreads" = some (.list ts) →
      env.lookup "currentIndex" = some (.int i) →
      Eval td env nextIndex w → w = .int (idxOf ts i))
    (hVersion : selection.field? "version" = some version)
    (hVersionEq : Value.beq? version version = some true)
    (h : d.Apply td gs [threads, manager, version, .option (some selection)] v) :
    ∃ ts, CommentThreads.toThreadsOrdered.Apply td gs [threads, manager] (.list ts) ∧
      ((∃ pre w post t a w', ts = pre ++ w :: post ∧
          (∀ u ∈ pre, CommentThreads.thread.Compared selection u false) ∧
          CommentThreads.thread.Compared selection w true ∧
          Value.index? ts (idxOf ts pre.length) = some t ∧ t.field? "value" = some a ∧
          v = .option (some w') ∧ w'.field? "version" = some version ∧
          w'.field? "thread" = some t ∧ w'.field? "comment" = some a) ∨
        ((∀ u ∈ ts, CommentThreads.thread.Compared selection u false) ∧ v = .option none)) := by
  cases h with
  | EApply _ hargs hev =>
  rw [hbody] at hev
  simp only [FuncDecl.callEnv, hparams, CommentThreads.thread.body] at hev
  -- `orderedThreads`
  obtain ⟨tsv, hord, hev⟩ := Eval.let_inv hev
  obtain ⟨vs, hvlen, hvev, hordApply⟩ := FuncDecl.apply_of_eval_app
    (by simpa [lgtm_env] using hDeclares.toThreadsOrdered) (by simp [lgtm_env]) hord
  obtain rfl : vs = [threads, manager] := Eval.Yields.eq_of_args hvev hvlen
    (.cons (.varRef (by simp [lgtm_env])) (.cons (.varRef (by simp [lgtm_env])) .nil))
  -- `expectThreadAt`
  obtain ⟨clo, hlam, hev⟩ := Eval.let_inv hev
  obtain rfl := Eval.lam_inv hlam
  -- `current`: the selection, the version comparison taking the first branch
  obtain ⟨cur, hcur, hev⟩ := Eval.let_inv hev
  obtain rfl : cur = .option (some selection) := by
    cases hcur with
    | EOptionMatchNone _ _ _ _ hscrut _ =>
      have e := Eval.varRef_inv hscrut
      simp [lgtm_env] at e
    | EOptionMatchSome _ _ _ _ hscrut hcur =>
    have e := Eval.varRef_inv hscrut
    simp [lgtm_env] at e
    subst e
    cases hcur with
    | EIteFalse _ _ _ hc _ =>
      exfalso
      cases hc with
      | EEquals _ _ h1 h2 hb =>
        have e1 := Eval.varRef_inv h1
        obtain ⟨_, _, hs, hf⟩ := Eval.structGet_inv h2
        have e2 := Eval.varRef_inv hs
        simp [lgtm_env] at e1 e2
        subst e1 e2
        obtain rfl : _ = version :=
          Option.some.inj (hf.symm.trans (by simpa [Value.field?] using hVersion))
        simp [hVersionEq] at hb
    | EIteTrue _ _ _ _ hthn =>
    cases hthn with
    | ESome _ hs =>
    have e := Eval.varRef_inv hs
    simp [lgtm_env] at e
    rw [e]
  -- the match on it takes the second branch, rebinding `selection`
  cases hev with
  | EOptionMatchNone _ _ _ _ hscrut _ =>
    have e := Eval.varRef_inv hscrut
    simp [lgtm_env] at e
  | EOptionMatchSome _ _ _ _ hscrut hev =>
  have e := Eval.varRef_inv hscrut
  simp [lgtm_env] at e
  subst e
  cases hev with
  | EOptionMatchNone _ _ _ _ hscrut hnone =>
    -- no thread's root matched
    cases hnone
    obtain ⟨vs2, fcb, fcg, fps, fbody, hl2, hf2, hcases⟩ := Eval.listFindIndex_inv hscrut
    have hl2Eq := Eval.varRef_inv hl2
    simp [lgtm_env] at hl2Eq
    subst hl2Eq
    have hf2Eq := Eval.lam_inv hf2
    simp [Env.closure, Value.closure.injEq] at hf2Eq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hf2Eq
    obtain ⟨hall, -⟩ := hcases.resolve_left (by rintro ⟨_, _, _, -, -, -, hv⟩; simp at hv)
    refine ⟨vs2, by simpa using hordApply, .inr ⟨fun u hu => ?_, rfl⟩⟩
    exact CommentThreads.thread.compared_of_eval (by simp [lgtm_env, Env.extend])
      (by simp [lgtm_env, Env.extend]) (hall u hu)
  | EOptionMatchSome _ _ _ _ hscrut hev =>
    obtain ⟨vs2, fcb, fcg, fps, fbody, hl2, hf2, hcases⟩ := Eval.listFindIndex_inv hscrut
    have hl2Eq := Eval.varRef_inv hl2
    simp [lgtm_env] at hl2Eq
    subst hl2Eq
    have hf2Eq := Eval.lam_inv hf2
    simp [Env.closure, Value.closure.injEq] at hf2Eq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hf2Eq
    obtain ⟨pre, w, post, hsplit, hpre, hw, hv⟩ :=
      hcases.resolve_right (by rintro ⟨-, hv⟩; simp at hv)
    obtain rfl : _ = Value.int (pre.length : Int) := by simpa using hv
    -- `idxName`: the caller's index
    obtain ⟨nI, hnI, hev⟩ := Eval.let_inv hev
    obtain rfl := hIndex vs2 pre.length _ nI (by simp [lgtm_env]) (by simp [lgtm_env]) hnI
    -- `thrName`: the thread `expectThreadAt` reads at it
    obtain ⟨t, happ, hev⟩ := Eval.let_inv hev
    cases happ with
    | EApp _ _ hf hlen hargs' _ hcall =>
    have hfEq := Eval.varRef_inv hf
    simp [lgtm_env, Ne.symm hidx₁, Value.closure.injEq] at hfEq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hfEq
    obtain ⟨a₀, rfl⟩ : ∃ a₀, _ = [a₀] := List.length_eq_one_iff.mp (by simpa using hlen.symm)
    obtain rfl : .int (idxOf vs2 pre.length) = a₀ := by
      simpa [lgtm_env] using Eval.varRef_inv (hargs' (.varRef idxName, a₀) (by simp))
    obtain ⟨t', hli, hthv⟩ := Eval.optionMatch_unreachable_inv hcall
    obtain ⟨vs3, n, hl3, hn3, hidxEq⟩ := Eval.listIndex_inv hli
    have hl3Eq := Eval.varRef_inv hl3
    have hn3Eq := Eval.varRef_inv hn3
    have hthvEq := Eval.varRef_inv hthv
    simp [lgtm_env, Env.extend] at hl3Eq hn3Eq hthvEq
    subst hl3Eq hn3Eq hthvEq
    -- the selection the call answers with
    cases hev with
    | ESome _ hnew =>
    cases hnew with
    | @EStructNew fvs _ _ _ hnames hfields =>
    rcases fvs with _ | ⟨⟨f₁, a₁⟩, _ | ⟨⟨f₂, a₂⟩, _ | ⟨⟨f₃, a₃⟩, _ | ⟨_, _⟩⟩⟩⟩ <;>
      simp at hnames
    obtain ⟨rfl, rfl, rfl⟩ := hnames
    have hver := hfields (("version", .varRef "version"), ("version", a₁)) (by simp)
    have hthr' := hfields (("thread", .varRef thrName), ("thread", a₂)) (by simp)
    have hcom := hfields (("comment", .structGet (.varRef thrName) "value"), ("comment", a₃))
      (by simp)
    simp only at hver hthr' hcom
    obtain ⟨_, _, hs₃, hf₃⟩ := Eval.structGet_inv hcom
    have hverEq := Eval.varRef_inv hver
    have hthrEq := Eval.varRef_inv hthr'
    have hs₃Eq := Eval.varRef_inv hs₃
    simp [lgtm_env, Ne.symm hthr, Ne.symm hidx₂] at hverEq hthrEq hs₃Eq
    subst hverEq hthrEq
    refine ⟨vs2, by simpa using hordApply, .inl ⟨pre, w, post, _, a₃, _, hsplit, fun u hu => ?_,
      ?_, by simpa using hidxEq.symm, by rw [hs₃Eq]; exact hf₃, rfl, by simp [Value.field?],
      by simp [Value.field?, List.lookup], by simp [Value.field?, List.lookup]⟩⟩
    · exact CommentThreads.thread.compared_of_eval (by simp [lgtm_env, Env.extend])
        (by simp [lgtm_env, Env.extend]) (hpre u hu)
    · exact CommentThreads.thread.compared_of_eval (by simp [lgtm_env, Env.extend])
        (by simp [lgtm_env, Env.extend]) hw

/-- `CommentThreads.thread.apply_inv` at `nextThread`'s index, `min (i + 1) (length - 1)`. -/
theorem CommentThreads.nextThread.apply_inv {td : TypeDecls} {gs : Globals}
    {threads manager version selection v : Value}
    (hDeclares : Model.Declares td gs)
    (hVersionTy : version.HasType td (.ind "FileVersion"))
    (hVersion : selection.field? "version" = some version)
    (h : CommentThreads.nextThread.Apply td gs [threads, manager, version, .option (some selection)] v) :
    ∃ ts, CommentThreads.toThreadsOrdered.Apply td gs [threads, manager] (.list ts) ∧
      ((∃ pre w post t a w', ts = pre ++ w :: post ∧
          (∀ u ∈ pre, CommentThreads.thread.Compared selection u false) ∧
          CommentThreads.thread.Compared selection w true ∧
          Value.index? ts (min ((pre.length : Int) + 1) ((ts.length : Int) - 1)) = some t ∧
          t.field? "value" = some a ∧
          v = .option (some w') ∧ w'.field? "version" = some version ∧
          w'.field? "thread" = some t ∧ w'.field? "comment" = some a) ∨
        ((∀ u ∈ ts, CommentThreads.thread.Compared selection u false) ∧ v = .option none)) :=
  CommentThreads.thread.apply_inv (idxOf := fun ts i => min (i + 1) ((ts.length : Int) - 1))
    rfl rfl (by decide) (by decide) (by decide) hDeclares
    (fun ts i _ _ hts hidx hev => by
      obtain ⟨a, b, ha, hb, rfl⟩ := Eval.min_inv hev
      obtain ⟨a₁, a₂, ha₁, ha₂, ea⟩ := Eval.plus_inv ha
      obtain ⟨b₁, b₂, hb₁, hb₂, eb⟩ := Eval.minus_inv hb
      obtain ⟨vs, hvs, eb₁⟩ := Eval.listLength_inv hb₁
      have e₁ := Eval.varRef_inv ha₁
      have e₂ := Eval.intLit_inv ha₂
      have e₃ := Eval.varRef_inv hvs
      have e₄ := Eval.intLit_inv hb₂
      rw [hidx] at e₁
      rw [hts] at e₃
      simp only [Value.int.injEq, Value.list.injEq, Option.some.injEq] at ea eb eb₁ e₁ e₂ e₃ e₄
      subst ea eb eb₁ e₁ e₂ e₃ e₄
      rfl)
    hVersion (FileVersion.beq?_self hDeclares.fileVersion hVersionTy) h

/-- `CommentThreads.thread.apply_inv` at `previousThread`'s index, `0` at `0` and `i - 1` past it. -/
theorem CommentThreads.previousThread.apply_inv {td : TypeDecls} {gs : Globals}
    {threads manager version selection v : Value}
    (hDeclares : Model.Declares td gs)
    (hVersionTy : version.HasType td (.ind "FileVersion"))
    (hVersion : selection.field? "version" = some version)
    (h : CommentThreads.previousThread.Apply td gs [threads, manager, version, .option (some selection)] v) :
    ∃ ts, CommentThreads.toThreadsOrdered.Apply td gs [threads, manager] (.list ts) ∧
      ((∃ pre w post t a w', ts = pre ++ w :: post ∧
          (∀ u ∈ pre, CommentThreads.thread.Compared selection u false) ∧
          CommentThreads.thread.Compared selection w true ∧
          Value.index? ts (if (pre.length : Int) = 0 then 0 else (pre.length : Int) - 1) =
            some t ∧
          t.field? "value" = some a ∧
          v = .option (some w') ∧ w'.field? "version" = some version ∧
          w'.field? "thread" = some t ∧ w'.field? "comment" = some a) ∨
        ((∀ u ∈ ts, CommentThreads.thread.Compared selection u false) ∧ v = .option none)) :=
  CommentThreads.thread.apply_inv (idxOf := fun _ i => if i = 0 then 0 else i - 1)
    rfl rfl (by decide) (by decide) (by decide) hDeclares
    (fun ts i _ _ hts hidx hev => by
      cases hev with
      | EIteTrue _ _ _ hc hthn =>
        cases hc with
        | EEquals _ _ h1 h2 hb =>
          have e₁ := Eval.varRef_inv h1
          rw [hidx] at e₁
          obtain rfl := Option.some.inj e₁
          obtain rfl := Eval.intLit_inv h2
          obtain rfl := Eval.intLit_inv hthn
          obtain rfl : i = 0 := by simpa [Value.beq?] using hb
          simp
      | EIteFalse _ _ _ hc hels =>
        cases hc with
        | EEquals _ _ h1 h2 hb =>
          have e₁ := Eval.varRef_inv h1
          rw [hidx] at e₁
          obtain rfl := Option.some.inj e₁
          obtain rfl := Eval.intLit_inv h2
          have hi : i ≠ 0 := by simpa [Value.beq?] using hb
          obtain ⟨a₁, a₂, ha₁, ha₂, rfl⟩ := Eval.minus_inv hels
          have e₂ := Eval.varRef_inv ha₁
          rw [hidx] at e₂
          obtain rfl : i = a₁ := by simpa using e₂
          obtain rfl : a₂ = 1 := by simpa using Eval.intLit_inv ha₂
          simp [hi])
    hVersion (FileVersion.beq?_self hDeclares.fileVersion hVersionTy) h

/-- A thread the search compared reads its root against the selected thread's. -/
theorem CommentThreads.thread.Compared.root {selection sel ref u : Value} {b : Bool}
    (h : CommentThreads.thread.Compared selection u b)
    (hThread : selection.field? "thread" = some sel) (hRoot : sel.field? "value" = some ref) :
    ∃ x, u.field? "value" = some x ∧ Value.beq? x ref = some b := by
  obtain ⟨x, s, y, hx, hs, hy, hb⟩ := h
  obtain rfl : s = sel := Option.some.inj (hs.symm.trans hThread)
  obtain rfl : y = ref := Option.some.inj (hy.symm.trans hRoot)
  exact ⟨x, hx, hb⟩

/-- So a thread whose root is the selected one is not one the `==` rejected. -/
theorem CommentThreads.thread.Compared.not_false {selection sel ref u : Value}
    (h : CommentThreads.thread.Compared selection u false)
    (hThread : selection.field? "thread" = some sel) (hRoot : sel.field? "value" = some ref)
    (hu : u.field? "value" = some ref) : False := by
  obtain ⟨x, hx, hb⟩ := h.root hThread hRoot
  obtain rfl : x = ref := Option.some.inj (hx.symm.trans hu)
  exact Value.ne_of_beq? hb rfl

/-- And a thread the `==` accepted has the selected root, once its root is a `CommentRef`. -/
theorem CommentThreads.thread.Compared.eq_true {td : TypeDecls}
    {selection sel ref u r : Value} (hd : Model.DeclaresTypes td)
    (h : CommentThreads.thread.Compared selection u true)
    (hThread : selection.field? "thread" = some sel) (hRoot : sel.field? "value" = some ref)
    (hr : u.field? "value" = some r) (hrTy : r.HasType td (.struct "CommentRef")) :
    u.field? "value" = some ref := by
  obtain ⟨x, hx, hb⟩ := h.root hThread hRoot
  obtain rfl : x = r := Option.some.inj (hx.symm.trans hr)
  rw [hx, CommentRef.eq_of_beq? hd x ref hrTy hb]

/-! ## `CommentBatch.isWellFormed` -/


theorem Eval.boolAnd_true_inv {td : TypeDecls} {env : Env} {l r : Expression}
    (h : Eval td env (.boolAnd l r) (.bool true)) :
    Eval td env l (.bool true) ∧ Eval td env r (.bool true) := by
  cases h with
  | EBoolAndTrue _ _ hl hr => exact ⟨hl, hr⟩

/-- A field read off a variable is that field of the value the variable is bound to. -/
theorem Eval.field?_of_structGet_varRef {td : TypeDecls} {env : Env} {x : String} {f : FieldName}
    {u v : Value} (hx : env.lookup x = some u) (h : Eval td env (.structGet (.varRef x) f) v) :
    u.field? f = some v := by
  obtain ⟨name, fvs, he, hf⟩ := Eval.structGet_inv h
  have := Eval.varRef_inv he
  rw [hx] at this
  cases this
  simpa [Value.field?] using hf

/-- A key type whose values always compare, and compare `true` only with themselves. -/
def Value.RigidKey (td : TypeDecls) (kt : Ty) : Prop :=
  Value.Comparable td kt ∧ ∀ a b, a.HasType td kt → Value.beq? a b = some true → a = b

theorem Model.DeclaresTypes.rigidServerId {td : TypeDecls} (hd : Model.DeclaresTypes td) :
    Value.RigidKey td (.struct "ServerId") :=
  ⟨Value.comparable_struct hd.serverId (by decide) (by simp [ServerId, Value.comparable_string]),
    ServerId.eq_of_beq? hd⟩

theorem Model.DeclaresTypes.rigidCommentRef {td : TypeDecls} (hd : Model.DeclaresTypes td) :
    Value.RigidKey td (.struct "CommentRef") :=
  ⟨Value.comparable_struct hd.commentRef (by decide)
      (by simp [CommentRef, Value.comparable_string]),
    CommentRef.eq_of_beq? hd⟩

theorem Value.RigidKey.beq?_self {td : TypeDecls} {kt : Ty} (hK : Value.RigidKey td kt) {a : Value}
    (ha : a.HasType td kt) : Value.beq? a a = some true := by
  obtain ⟨x, hx⟩ := hK.1 a a ha ha
  cases x
  · exact absurd rfl (Value.ne_of_beq? hx)
  · exact hx

theorem Value.RigidKey.beq?_ne {td : TypeDecls} {kt : Ty} (hK : Value.RigidKey td kt) {a b : Value}
    (ha : a.HasType td kt) (hb : b.HasType td kt) (hne : a ≠ b) : Value.beq? a b = some false := by
  obtain ⟨x, hx⟩ := hK.1 a b ha hb
  cases x
  · exact hx
  · exact absurd (hK.2 a b ha hx) hne

/-- A lookup right after a put of the same key. -/
theorem KeyValues.lookup?_cons_self {kvs : KeyValues} {k v : Value}
    (hk : Value.beq? k k = some true) : KeyValues.lookup? ((k, v) :: kvs) k = some (some v) := by
  simp [KeyValues.lookup?, hk]

/-- A lookup after a put of a different key is the lookup before it. -/
theorem Value.RigidKey.lookup?_put_ne {td : TypeDecls} {kt : Ty} (hK : Value.RigidKey td kt)
    {kvs kvs' : KeyValues} {k k' v : Value} (hkeys : ∀ p ∈ kvs, p.1.HasType td kt)
    (hk : k.HasType td kt) (hk' : k'.HasType td kt) (hne : k ≠ k')
    (her : KeyValues.erase? kvs k = some kvs') :
    KeyValues.lookup? ((k, v) :: kvs') k' = KeyValues.lookup? kvs k' := by
  have hkk' := hK.beq?_ne hk hk' hne
  simp only [KeyValues.lookup?, hkk']
  induction kvs generalizing kvs' with
  | nil =>
    obtain rfl : kvs' = [] := by simpa [KeyValues.erase?] using her.symm
    rfl
  | cons q kvs ih =>
    obtain ⟨a, w⟩ := q
    have ha := hkeys (a, w) List.mem_cons_self
    have hkeys' : ∀ p ∈ kvs, p.1.HasType td kt := fun p hp => hkeys p (List.mem_cons_of_mem _ hp)
    obtain ⟨b, hb⟩ := hK.1 a k ha hk
    obtain ⟨r, hr⟩ := KeyValues.erase?_of_comparable hK.1 hkeys' hk
    have ih' := ih hkeys' hr
    rw [KeyValues.erase?, hb, hr] at her
    cases b with
    | true =>
      obtain rfl := hK.2 a k ha hb
      obtain rfl : kvs' = r := by simpa using her.symm
      simp [KeyValues.lookup?, hkk', ih']
    | false =>
      obtain rfl : kvs' = (a, w) :: r := by simpa using her.symm
      simp only [KeyValues.lookup?, ih']

/-- A lookup that found a value found it under a key comparing `true` with the one asked for. -/
theorem KeyValues.mem_of_lookup?_key {kvs : KeyValues} {k v : Value}
    (h : KeyValues.lookup? kvs k = some (some v)) :
    ∃ k', (k', v) ∈ kvs ∧ Value.beq? k' k = some true := by
  induction kvs with
  | nil => simp [KeyValues.lookup?] at h
  | cons q kvs ih =>
    obtain ⟨k', v'⟩ := q
    rw [KeyValues.lookup?] at h
    split at h
    · rename_i hb
      obtain rfl : v' = v := by simpa using h
      exact ⟨k', List.mem_cons_self .., hb⟩
    · obtain ⟨k'', hk'', hb⟩ := ih h
      exact ⟨k'', List.mem_cons_of_mem _ hk'', hb⟩
    · simp at h

/-- A property every step preserves holds of where the fold ends up, with the elements folded so far
in view. -/
theorem List.foldSteps_induct_prefix {α β : Type} {P : List β → α → Prop} :
    ∀ {a : α} {vs : List β} {accs : List α} {d : List β}, vs.length = accs.length → P d a →
      (∀ p ∈ List.foldSteps a vs accs, ∀ d, P d p.1.1 → P (d ++ [p.1.2]) p.2) →
      P (d ++ vs) (accs.getLastD a)
  | _, [], [], _, _, ha, _ => by simpa using ha
  | a, x :: vs, b :: accs, d, hlen, ha, hstep => by
    rw [List.getLastD_cons]
    have hb : P (d ++ [x]) b := hstep ((a, x), b) (by simp) d ha
    simpa using List.foldSteps_induct_prefix (d := d ++ [x]) (by simpa using hlen) hb
      fun p hp => hstep p (by simp [hp])

/-- What the fold in `CommentBatch.isWellFormed` keeps of the comments `p` scanned so far, in the
maps `R` (`seenRefs`), `L` (`latestCreated`) and `E` (`earliestReply`). -/
structure CommentBatch.isWellFormed.Inv (td : TypeDecls) (p : List Value) (R L E : KeyValues) :
    Prop where
  hasType : ∀ c ∈ p, c.HasType td (.struct "Comment")
  backendIds : ∀ c ∈ p, ∃ sid, c.field? "backendId" = some (.option (some sid))
  refsDistinguish : ∀ c ∈ p, ∀ c' ∈ p, ∀ ref,
    c.field? "ref" = some ref → c'.field? "ref" = some ref → c = c'
  nodup : p.Nodup
  seenKeys : ∀ q ∈ R, q.1.HasType td (.struct "CommentRef")
  seen : ∀ c ∈ p, ∀ ref, c.field? "ref" = some ref → ∃ b, KeyValues.lookup? R ref = some (some b)
  latestKeys : ∀ q ∈ L, q.1.HasType td (.struct "ServerId")
  latest : ∀ c ∈ p, ∀ sid i, c.field? "backendId" = some (.option (some sid)) →
    c.field? "createdTimestamp" = some (.int i) →
    ∃ t, KeyValues.lookup? L sid = some (some (.int t)) ∧ i ≤ t
  latestNone : ∀ k, k.HasType td (.struct "ServerId") →
    (∀ c ∈ p, c.field? "backendId" ≠ some (.option (some k))) → KeyValues.lookup? L k = some none
  replyKeys : ∀ q ∈ E, q.1.HasType td (.struct "ServerId")
  reply : ∀ r ∈ p, ∀ pid i, r.field? "parent" = some (.option (some pid)) →
    r.field? "createdTimestamp" = some (.int i) →
    ∃ t, KeyValues.lookup? E pid = some (some (.int t)) ∧ t ≤ i
  before : ∀ c ∈ p, ∀ pid i,
    c.field? "parent" = some (.option (some pid)) →
    c.field? "createdTimestamp" = some (.int i) →
    ∀ c' ∈ p, ∀ j, c'.field? "backendId" = some (.option (some pid)) →
      c'.field? "createdTimestamp" = some (.int j) → j < i

theorem CommentBatch.isWellFormed.Inv.nil {td : TypeDecls} :
    CommentBatch.isWellFormed.Inv td [] [] [] [] where
  hasType := by simp
  backendIds := by simp
  refsDistinguish := by simp
  nodup := List.nodup_nil
  seenKeys := by simp
  seen := by simp
  latestKeys := by simp
  latest := by simp
  latestNone _ _ _ := rfl
  replyKeys := by simp
  reply := by simp
  before := by simp

/-- One comment scanned without a violation: its ref unseen, `asParentOk` (`hparent`), the puts of
`s1`, and either no parent or the `asReplyOk` check and the put into `earliestReply`. -/
theorem CommentBatch.isWellFormed.Inv.push {td : TypeDecls} {p : List Value}
    {R L E R' L' E₁ : KeyValues} {c ref sid : Value} {par : Option Value} {i m : Int}
    (hd : Model.DeclaresTypes td) (hinv : CommentBatch.isWellFormed.Inv td p R L E)
    (hc : c.HasType td (.struct "Comment")) (href : c.field? "ref" = some ref)
    (hsid : c.field? "backendId" = some (.option (some sid)))
    (hi : c.field? "createdTimestamp" = some (.int i))
    (hpar : c.field? "parent" = some (.option par))
    (hunseen : KeyValues.lookup? R ref = some none) (hR' : KeyValues.erase? R ref = some R')
    (hL' : KeyValues.erase? L sid = some L') (him : i ≤ m)
    (hm : ∀ t, KeyValues.lookup? L sid = some (some (.int t)) → t ≤ m)
    (hparent : ∀ t, KeyValues.lookup? E sid = some (some (.int t)) → i < t)
    (hE₁ : (par = none ∧ E₁ = E) ∨ ∃ pid m' E', par = some pid ∧ E₁ = (pid, .int m') :: E' ∧
      KeyValues.erase? E pid = some E' ∧ m' ≤ i ∧
      (∀ t, KeyValues.lookup? E pid = some (some (.int t)) → m' ≤ t) ∧
      ∀ t, KeyValues.lookup? ((sid, .int m) :: L') pid = some (some (.int t)) → t < i) :
    CommentBatch.isWellFormed.Inv td (p ++ [c]) ((ref, .bool true) :: R') ((sid, .int m) :: L')
      E₁ := by
  have hRef := hd.rigidCommentRef
  have hSid := hd.rigidServerId
  have hrefTy : ref.HasType td (.struct "CommentRef") := by
    obtain ⟨ref₀, href₀, hrefTy⟩ := Comment.hasType_ref hd hc
    rwa [Option.some.inj (href₀.symm.trans href)] at hrefTy
  have hsidTy := Comment.hasType_backendId hd hc hsid
  have hmem : ∀ x, x ∈ p ++ [c] ↔ x ∈ p ∨ x = c := by simp
  have hnew : ∀ c₀ ∈ p, c₀.field? "ref" ≠ some ref := by
    intro c₀ hc₀ h₀
    obtain ⟨b, hb⟩ := hinv.seen c₀ hc₀ ref h₀
    rw [hunseen] at hb
    cases hb
  have hRget : ∀ k, k.HasType td (.struct "CommentRef") → k ≠ ref →
      KeyValues.lookup? ((ref, .bool true) :: R') k = KeyValues.lookup? R k :=
    fun k hk hne => hRef.lookup?_put_ne hinv.seenKeys hrefTy hk (Ne.symm hne) hR'
  have hLget : ∀ k, k.HasType td (.struct "ServerId") → k ≠ sid →
      KeyValues.lookup? ((sid, .int m) :: L') k = KeyValues.lookup? L k :=
    fun k hk hne => hSid.lookup?_put_ne hinv.latestKeys hsidTy hk (Ne.symm hne) hL'
  have latest' : ∀ c₀ ∈ p ++ [c], ∀ sid₀ i₀, c₀.field? "backendId" = some (.option (some sid₀)) →
      c₀.field? "createdTimestamp" = some (.int i₀) →
      ∃ t, KeyValues.lookup? ((sid, .int m) :: L') sid₀ = some (some (.int t)) ∧ i₀ ≤ t := by
    intro c₀ hc₀ sid₀ i₀ hs₀ hi₀
    by_cases heq : sid₀ = sid
    · subst heq
      refine ⟨m, KeyValues.lookup?_cons_self (hSid.beq?_self hsidTy), ?_⟩
      rcases (hmem c₀).mp hc₀ with hc₀ | rfl
      · obtain ⟨t, ht, hle⟩ := hinv.latest c₀ hc₀ _ i₀ hs₀ hi₀
        exact Int.le_trans hle (hm t ht)
      · rw [hi] at hi₀
        cases hi₀
        exact him
    · rcases (hmem c₀).mp hc₀ with hc₀ | rfl
      · rw [hLget _ (Comment.hasType_backendId hd (hinv.hasType c₀ hc₀) hs₀) heq]
        exact hinv.latest c₀ hc₀ _ _ hs₀ hi₀
      · rw [hsid] at hs₀
        cases hs₀
        exact absurd rfl heq
  refine
    { hasType := ?_, backendIds := ?_, refsDistinguish := ?_, nodup := ?_, seenKeys := ?_,
      seen := ?_, latestKeys := ?_, latest := latest', latestNone := ?_, replyKeys := ?_,
      reply := ?_, before := ?_ }
  · intro c₀ hc₀
    rcases (hmem c₀).mp hc₀ with hc₀ | rfl
    · exact hinv.hasType c₀ hc₀
    · exact hc
  · intro c₀ hc₀
    rcases (hmem c₀).mp hc₀ with hc₀ | rfl
    · exact hinv.backendIds c₀ hc₀
    · exact ⟨sid, hsid⟩
  · intro c₀ hc₀ c₁ hc₁ ref₁ h₀ h₁
    rcases (hmem c₀).mp hc₀ with hq₀ | rfl <;> rcases (hmem c₁).mp hc₁ with hq₁ | rfl
    · exact hinv.refsDistinguish c₀ hq₀ c₁ hq₁ ref₁ h₀ h₁
    · exact absurd (h₀.trans (h₁.symm.trans href)) (hnew c₀ hq₀)
    · exact absurd (h₁.trans (h₀.symm.trans href)) (hnew c₁ hq₁)
    · rfl
  · refine List.nodup_append.mpr ⟨hinv.nodup, by simp, ?_⟩
    intro a ha b hb hab
    rw [List.mem_singleton] at hb
    subst hb hab
    exact hnew a ha href
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hrefTy
    · exact hinv.seenKeys q (KeyValues.mem_of_erase? hR' hq)
  · intro c₀ hc₀ ref₀ h₀
    by_cases heq : ref₀ = ref
    · subst heq
      exact ⟨_, KeyValues.lookup?_cons_self (hRef.beq?_self hrefTy)⟩
    · rcases (hmem c₀).mp hc₀ with hc₀ | rfl
      · obtain ⟨r, hr, hrTy⟩ := Comment.hasType_ref hd (hinv.hasType c₀ hc₀)
        obtain rfl : r = ref₀ := Option.some.inj (hr.symm.trans h₀)
        rw [hRget _ hrTy heq]
        exact hinv.seen c₀ hc₀ _ h₀
      · exact absurd (Option.some.inj (h₀.symm.trans href)) heq
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hsidTy
    · exact hinv.latestKeys q (KeyValues.mem_of_erase? hL' hq)
  · intro k hk hno
    have hne : k ≠ sid := by
      rintro rfl
      exact hno c ((hmem c).mpr (.inr rfl)) hsid
    rw [hLget k hk hne]
    exact hinv.latestNone k hk fun c₀ hc₀ => hno c₀ ((hmem c₀).mpr (.inl hc₀))
  · intro q hq
    rcases hE₁ with ⟨-, rfl⟩ | ⟨pid, m', E', rfl, rfl, hE', -⟩
    · exact hinv.replyKeys q hq
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact Comment.hasType_parent hd hc hpar
      · exact hinv.replyKeys q (KeyValues.mem_of_erase? hE' hq)
  · intro r hr pid₀ i₀ hp₀ hi₀
    rcases hE₁ with ⟨rfl, rfl⟩ | ⟨pid, m', E', rfl, rfl, hE', hm'i, hm'E, -⟩
    · rcases (hmem r).mp hr with hr | rfl
      · exact hinv.reply r hr pid₀ i₀ hp₀ hi₀
      · rw [hpar] at hp₀
        cases hp₀
    · have hpidTy := Comment.hasType_parent hd hc hpar
      by_cases heq : pid₀ = pid
      · subst heq
        refine ⟨m', KeyValues.lookup?_cons_self (hSid.beq?_self hpidTy), ?_⟩
        rcases (hmem r).mp hr with hr | rfl
        · obtain ⟨t, ht, hle⟩ := hinv.reply r hr _ i₀ hp₀ hi₀
          exact Int.le_trans (hm'E t ht) hle
        · rw [hi] at hi₀
          cases hi₀
          exact hm'i
      · rcases (hmem r).mp hr with hr | rfl
        · rw [hSid.lookup?_put_ne hinv.replyKeys hpidTy
            (Comment.hasType_parent hd (hinv.hasType r hr) hp₀) (Ne.symm heq) hE']
          exact hinv.reply r hr pid₀ i₀ hp₀ hi₀
        · rw [hpar] at hp₀
          cases hp₀
          exact absurd rfl heq
  · intro r hr pid₀ i₀ hp₀ hi₀ c' hc' j hs' hj
    rcases (hmem r).mp hr with hrp | rfl
    · rcases (hmem c').mp hc' with hc'p | rfl
      · exact hinv.before r hrp pid₀ i₀ hp₀ hi₀ c' hc'p j hs' hj
      · rw [hsid] at hs'
        cases hs'
        rw [hi] at hj
        cases hj
        obtain ⟨t, ht, hle⟩ := hinv.reply r hrp _ i₀ hp₀ hi₀
        exact Int.lt_of_lt_of_le (hparent t ht) hle
    · rw [hi] at hi₀
      cases hi₀
      rcases hE₁ with ⟨rfl, -⟩ | ⟨pid, m', E', rfl, -, -, -, -, hreply⟩
      · rw [hpar] at hp₀
        cases hp₀
      · rw [hpar] at hp₀
        cases hp₀
        obtain ⟨t, ht, hle⟩ := latest' c' hc' _ j hs' hj
        exact Int.lt_of_le_of_lt hle (hreply t ht)

/-- An accumulator of the fold after scanning `p`: a violation found, or a `BatchScan` whose maps
keep `CommentBatch.isWellFormed.Inv`. -/
def CommentBatch.isWellFormed.Scan (td : TypeDecls) (p : List Value) (acc : Value) : Prop :=
  acc = .option none ∨ ∃ s R L E, acc = .option (some s) ∧
    s.field? "seenRefs" = some (.hashmap R) ∧ s.field? "latestCreated" = some (.hashmap L) ∧
    s.field? "earliestReply" = some (.hashmap E) ∧ CommentBatch.isWellFormed.Inv td p R L E

/-- The fold's step function, as `CommentBatch.isWellFormed` elaborates it; held to it by
`wellFormed_of_isWellFormed` applying `step_scan` to the fold's steps. -/
def CommentBatch.isWellFormed.step : Expression :=
  .optionMatch (.varRef "acc") (.optionNone (.struct "BatchScan")) "s"
    (.optionMatch (.structGet (.varRef "c") "backendId") (.optionNone (.struct "BatchScan")) "sid"
      (.optionMatch
        (.prim (.builtin .hashmapGet) []
          [.structGet (.varRef "s") "seenRefs", .structGet (.varRef "c") "ref"])
        (.let_ "asParentOk"
          (.optionMatch
            (.prim (.builtin .hashmapGet) []
              [.structGet (.varRef "s") "earliestReply", .varRef "sid"])
            (.boolLit true) "t"
            (.lt (.structGet (.varRef "c") "createdTimestamp") (.varRef "t")))
          (.let_ "s1"
            (.structUpdate (.varRef "s")
              [("seenRefs",
                  .prim (.builtin .hashmapPut) []
                    [.structGet (.varRef "s") "seenRefs", .structGet (.varRef "c") "ref",
                      .boolLit true]),
                ("latestCreated",
                  .prim (.builtin .hashmapPut) []
                    [.structGet (.varRef "s") "latestCreated", .varRef "sid",
                      .optionMatch
                        (.prim (.builtin .hashmapGet) []
                          [.structGet (.varRef "s") "latestCreated", .varRef "sid"])
                        (.structGet (.varRef "c") "createdTimestamp") "t"
                        (.prim (.builtin .intMax) []
                          [.varRef "t", .structGet (.varRef "c") "createdTimestamp"])])])
            (.optionMatch (.structGet (.varRef "c") "parent")
              (.ite (.varRef "asParentOk") (.optionSome (.varRef "s1"))
                (.optionNone (.struct "BatchScan")))
              "pid"
              (.let_ "asReplyOk"
                (.optionMatch
                  (.prim (.builtin .hashmapGet) []
                    [.structGet (.varRef "s1") "latestCreated", .varRef "pid"])
                  (.boolLit true) "t"
                  (.lt (.varRef "t") (.structGet (.varRef "c") "createdTimestamp")))
                (.ite (.boolAnd (.varRef "asParentOk") (.varRef "asReplyOk"))
                  (.optionSome
                    (.structUpdate (.varRef "s1")
                      [("earliestReply",
                          .prim (.builtin .hashmapPut) []
                            [.structGet (.varRef "s1") "earliestReply", .varRef "pid",
                              .optionMatch
                                (.prim (.builtin .hashmapGet) []
                                  [.structGet (.varRef "s1") "earliestReply", .varRef "pid"])
                                (.structGet (.varRef "c") "createdTimestamp") "t"
                                (.prim (.builtin .intMin) []
                                  [.varRef "t", .structGet (.varRef "c") "createdTimestamp"])])]))
                  (.optionNone (.struct "BatchScan")))))))
        "_b" (.optionNone (.struct "BatchScan"))))

/-- One step of the fold keeps `Scan`. -/
theorem CommentBatch.isWellFormed.step_scan {td : TypeDecls} {env : Env} {p : List Value}
    {acc c acc' : Value} (hd : Model.DeclaresTypes td) (hc : c.HasType td (.struct "Comment"))
    (hacc : env.lookup "acc" = some acc) (hcv : env.lookup "c" = some c)
    (hP : CommentBatch.isWellFormed.Scan td p acc)
    (h : Eval td env CommentBatch.isWellFormed.step acc') :
    CommentBatch.isWellFormed.Scan td (p ++ [c]) acc' := by
  obtain ⟨i, hi⟩ := Comment.hasType_createdTimestamp hd hc
  unfold CommentBatch.isWellFormed.step at h
  obtain rfl | ⟨s, R, L, E, rfl, hR, hL, hE, hinv⟩ := hP
  · cases h with
    | EOptionMatchNone _ _ _ _ _ hn => cases hn; exact .inl rfl
    | EOptionMatchSome _ _ _ _ hs _ =>
      replace hs := Eval.varRef_inv hs
      rw [hacc] at hs
      cases hs
  cases h with
  | EOptionMatchNone _ _ _ _ hs _ =>
    replace hs := Eval.varRef_inv hs
    rw [hacc] at hs
    cases hs
  | EOptionMatchSome _ _ _ _ hs h =>
  rename_i w
  replace hs := Eval.varRef_inv hs
  rw [hacc] at hs
  obtain rfl : s = w := by simpa using hs
  clear hs
  cases h with
  | EOptionMatchNone _ _ _ _ _ hn => cases hn; exact .inl rfl
  | EOptionMatchSome _ _ _ _ hb h =>
  rename_i sid
  have hsid := Eval.field?_of_structGet_varRef (u := c) (by simp [lgtm_env, hcv]) hb
  clear hb
  cases h with
  | EOptionMatchSome _ _ _ _ _ hn => cases hn; exact .inl rfl
  | EOptionMatchNone _ _ _ _ hg h =>
  obtain ⟨kvs, ref, hm, hk, hunseen⟩ := Eval.hashmapGet_inv hg
  clear hg
  replace hm := Eval.field?_of_structGet_varRef (u := s) (by simp [lgtm_env]) hm
  rw [hR] at hm
  cases hm
  have href := Eval.field?_of_structGet_varRef (u := c) (by simp [lgtm_env, hcv]) hk
  clear hk
  replace h := Eval.let_inv h
  obtain ⟨bP, hbP, h⟩ := h
  replace h := Eval.let_inv h
  obtain ⟨s1, hs1, h⟩ := h
  -- `asParentOk`, when it holds.
  have hparent : bP = .bool true →
      ∀ t, KeyValues.lookup? E sid = some (some (.int t)) → i < t := by
    rintro rfl t ht
    cases hbP with
    | EOptionMatchNone _ _ _ _ hg _ =>
      obtain ⟨kvs, vk, hm, hk, hl⟩ := Eval.hashmapGet_inv hg
      replace hm := Eval.field?_of_structGet_varRef (u := s) (by simp [lgtm_env]) hm
      rw [hE] at hm
      cases hm
      replace hk := Eval.varRef_inv hk
      simp [lgtm_env] at hk
      subst hk
      rw [ht] at hl
      cases hl
    | EOptionMatchSome _ _ _ _ hg hlt =>
      obtain ⟨kvs, vk, hm, hk, hl⟩ := Eval.hashmapGet_inv hg
      replace hm := Eval.field?_of_structGet_varRef (u := s) (by simp [lgtm_env]) hm
      rw [hE] at hm
      cases hm
      replace hk := Eval.varRef_inv hk
      simp [lgtm_env] at hk
      subst hk
      rw [ht] at hl
      cases hl
      cases hlt with
      | ELt _ _ hl hr hlt =>
        replace hl := Eval.field?_of_structGet_varRef (u := c) (by simp [lgtm_env, hcv]) hl
        replace hr := Eval.varRef_inv hr
        rw [hi] at hl
        cases hl
        simp [lgtm_env] at hr
        subst hr
        simpa [Value.lt?, Value.cmp?] using hlt
  -- `s1`: the puts.
  cases hs1 with
  | EStructUpdate _ _ hsv hnames hus =>
  rename_i name fvs us
  replace hsv := Eval.varRef_inv hsv
  simp [lgtm_env] at hsv
  subst hsv
  obtain ⟨u1, u2, rfl⟩ : ∃ u1 u2, us = [("seenRefs", u1), ("latestCreated", u2)] := by
    rcases us with _ | ⟨⟨f1, u1⟩, _ | ⟨⟨f2, u2⟩, _ | _⟩⟩ <;> simp at hnames
    obtain ⟨rfl, rfl⟩ := hnames
    exact ⟨u1, u2, rfl⟩
  simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
    forall_eq_or_imp, or_false, forall_eq] at hus
  obtain ⟨hput1, hput2⟩ := hus
  obtain ⟨_, _, _, R', hm, hk, hv, her1, rfl⟩ := Eval.hashmapPut_inv hput1
  replace hm := Eval.field?_of_structGet_varRef (u := .struct name fvs) (by simp [lgtm_env]) hm
  rw [hR] at hm
  cases hm
  replace hk := Eval.field?_of_structGet_varRef (u := c) (by simp [lgtm_env, hcv]) hk
  rw [href] at hk
  cases hk
  cases hv
  obtain ⟨_, _, nv, L', hm, hk, hv, her2, rfl⟩ := Eval.hashmapPut_inv hput2
  replace hm := Eval.field?_of_structGet_varRef (u := .struct name fvs) (by simp [lgtm_env]) hm
  rw [hL] at hm
  cases hm
  replace hk := Eval.varRef_inv hk
  simp [lgtm_env] at hk
  subst hk
  obtain ⟨m, rfl, him, hm⟩ : ∃ m : Int, nv = .int m ∧ i ≤ m ∧
      ∀ t, KeyValues.lookup? L sid = some (some (.int t)) → t ≤ m := by
    cases hv with
    | EOptionMatchNone _ _ _ _ hg hts =>
      obtain ⟨kvs, vk, hm, hk, hl⟩ := Eval.hashmapGet_inv hg
      replace hm := Eval.field?_of_structGet_varRef (u := .struct name fvs) (by simp [lgtm_env]) hm
      rw [hL] at hm
      cases hm
      replace hk := Eval.varRef_inv hk
      simp [lgtm_env] at hk
      subst hk
      replace hts := Eval.field?_of_structGet_varRef (u := c) (by simp [lgtm_env, hcv]) hts
      rw [hi] at hts
      cases hts
      refine ⟨i, rfl, Int.le_refl i, fun t ht => ?_⟩
      rw [ht] at hl
      cases hl
    | EOptionMatchSome _ _ _ _ hg hmax =>
      obtain ⟨kvs, vk, hm, hk, hl⟩ := Eval.hashmapGet_inv hg
      replace hm := Eval.field?_of_structGet_varRef (u := .struct name fvs) (by simp [lgtm_env]) hm
      rw [hL] at hm
      cases hm
      replace hk := Eval.varRef_inv hk
      simp [lgtm_env] at hk
      subst hk
      obtain ⟨_, _, h1, h2, rfl⟩ := Eval.max_inv hmax
      replace h1 := Eval.varRef_inv h1
      simp [lgtm_env] at h1
      subst h1
      replace h2 := Eval.field?_of_structGet_varRef (u := c) (by simp [lgtm_env, hcv]) h2
      rw [hi] at h2
      cases h2
      refine ⟨_, rfl, Int.le_max_right _ _, fun t ht => ?_⟩
      rw [ht] at hl
      cases hl
      exact Int.le_max_left _ _
  -- The fields of `s1`.
  have hs1 : ∀ f, (Value.struct name (FieldValues.update fvs
      [("seenRefs", .hashmap ((ref, .bool true) :: R')),
        ("latestCreated", .hashmap ((sid, .int m) :: L'))])).field? f =
      (fvs.lookup f).map fun v =>
        ([("seenRefs", Value.hashmap ((ref, .bool true) :: R')),
          ("latestCreated", .hashmap ((sid, .int m) :: L'))].lookup f).getD v := by
    intro f
    simp [Value.field?]
  simp only [Value.field?] at hR hL hE
  have hs1E := (hs1 "earliestReply").trans
    (show _ = some (Value.hashmap E) by rw [hE]; first | rfl | simp [List.lookup])
  have hs1L := (hs1 "latestCreated").trans
    (show _ = some (Value.hashmap ((sid, .int m) :: L')) by
      rw [hL]; first | rfl | simp [List.lookup])
  have hs1R := (hs1 "seenRefs").trans
    (show _ = some (Value.hashmap ((ref, .bool true) :: R')) by
      rw [hR]; first | rfl | simp [List.lookup])
  clear hs1
  cases h with
  | EOptionMatchNone _ _ _ _ hp h =>
    replace hp := Eval.field?_of_structGet_varRef (u := c) (by simp [lgtm_env, hcv]) hp
    cases h with
    | EIteFalse _ _ _ _ h => cases h; exact .inl rfl
    | EIteTrue _ _ _ hcond h =>
      replace hcond := Eval.varRef_inv hcond
      simp [lgtm_env] at hcond
      cases h with
      | ESome _ h =>
        replace h := Eval.varRef_inv h
        simp [lgtm_env] at h
        subst h
        exact .inr ⟨_, _, _, _, rfl, hs1R, hs1L, hs1E, hinv.push hd hc href hsid hi hp hunseen
          her1 her2 him hm (hparent hcond) (.inl ⟨rfl, rfl⟩)⟩
  | EOptionMatchSome _ _ _ _ hp h =>
    rename_i pid
    replace hp := Eval.field?_of_structGet_varRef (u := c) (by simp [lgtm_env, hcv]) hp
    replace h := Eval.let_inv h
    obtain ⟨bR, hbR, h⟩ := h
    cases h with
    | EIteFalse _ _ _ _ h => cases h; exact .inl rfl
    | EIteTrue _ _ _ hcond h =>
    obtain ⟨hc1, hc2⟩ := Eval.boolAnd_true_inv hcond
    clear hcond
    replace hc1 := Eval.varRef_inv hc1
    simp [lgtm_env] at hc1
    replace hc2 := Eval.varRef_inv hc2
    simp [lgtm_env] at hc2
    subst hc2
    -- `asReplyOk`.
    have hreply : ∀ t, KeyValues.lookup? ((sid, .int m) :: L') pid = some (some (.int t)) →
        t < i := by
      intro t ht
      cases hbR with
      | EOptionMatchNone _ _ _ _ hg _ =>
        obtain ⟨kvs, vk, hm, hk, hl⟩ := Eval.hashmapGet_inv hg
        replace hm := Eval.field?_of_structGet_varRef (by simp [lgtm_env]; rfl) hm
        rw [hs1L] at hm
        cases hm
        replace hk := Eval.varRef_inv hk
        simp [lgtm_env] at hk
        subst hk
        rw [ht] at hl
        cases hl
      | EOptionMatchSome _ _ _ _ hg hlt =>
        obtain ⟨kvs, vk, hm, hk, hl⟩ := Eval.hashmapGet_inv hg
        replace hm := Eval.field?_of_structGet_varRef (by simp [lgtm_env]; rfl) hm
        rw [hs1L] at hm
        cases hm
        replace hk := Eval.varRef_inv hk
        simp [lgtm_env] at hk
        subst hk
        rw [ht] at hl
        cases hl
        cases hlt with
        | ELt _ _ hl hr hlt =>
          replace hl := Eval.varRef_inv hl
          simp [lgtm_env] at hl
          subst hl
          replace hr := Eval.field?_of_structGet_varRef (u := c) (by simp [lgtm_env, hcv]) hr
          rw [hi] at hr
          cases hr
          simpa [Value.lt?, Value.cmp?] using hlt
    clear hbR
    cases h with
    | ESome _ h =>
    cases h with
    | EStructUpdate _ _ hsv hnames hus =>
    rename_i us'
    replace hsv := Eval.varRef_inv hsv
    simp [lgtm_env] at hsv
    obtain ⟨rfl, rfl⟩ := hsv
    obtain ⟨u3, rfl⟩ : ∃ u3, us' = [("earliestReply", u3)] := by
      rcases us' with _ | ⟨⟨f, u3⟩, _ | _⟩ <;> simp at hnames
      subst hnames
      exact ⟨u3, rfl⟩
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq] at hus
    obtain ⟨_, _, ev, E', hm, hk, hv, her3, rfl⟩ := Eval.hashmapPut_inv hus
    replace hm := Eval.field?_of_structGet_varRef (by simp [lgtm_env]; rfl) hm
    rw [hs1E] at hm
    cases hm
    replace hk := Eval.varRef_inv hk
    simp [lgtm_env] at hk
    subst hk
    obtain ⟨m', rfl, hm'i, hm'E⟩ : ∃ m' : Int, ev = .int m' ∧ m' ≤ i ∧
        ∀ t, KeyValues.lookup? E pid = some (some (.int t)) → m' ≤ t := by
      cases hv with
      | EOptionMatchNone _ _ _ _ hg hts =>
        obtain ⟨kvs, vk, hm, hk, hl⟩ := Eval.hashmapGet_inv hg
        replace hm := Eval.field?_of_structGet_varRef (by simp [lgtm_env]; rfl) hm
        rw [hs1E] at hm
        cases hm
        replace hk := Eval.varRef_inv hk
        simp [lgtm_env] at hk
        subst hk
        replace hts := Eval.field?_of_structGet_varRef (u := c) (by simp [lgtm_env, hcv]) hts
        rw [hi] at hts
        cases hts
        refine ⟨i, rfl, Int.le_refl i, fun t ht => ?_⟩
        rw [ht] at hl
        cases hl
      | EOptionMatchSome _ _ _ _ hg hmin =>
        obtain ⟨kvs, vk, hm, hk, hl⟩ := Eval.hashmapGet_inv hg
        replace hm := Eval.field?_of_structGet_varRef (by simp [lgtm_env]; rfl) hm
        rw [hs1E] at hm
        cases hm
        replace hk := Eval.varRef_inv hk
        simp [lgtm_env] at hk
        subst hk
        obtain ⟨n₁, n₂, h1, h2, rfl⟩ := Eval.min_inv hmin
        replace h1 := Eval.varRef_inv h1
        simp [lgtm_env] at h1
        subst h1
        replace h2 := Eval.field?_of_structGet_varRef (u := c) (by simp [lgtm_env, hcv]) h2
        rw [hi] at h2
        cases h2
        refine ⟨_, rfl, Int.min_le_right _ _, fun t ht => ?_⟩
        rw [ht] at hl
        cases hl
        exact Int.min_le_left _ _
    refine .inr ⟨_, _, _, _, rfl, ?_, ?_, ?_, hinv.push hd hc href hsid hi hp hunseen her1 her2
      him hm (hparent hc1) (.inr ⟨pid, m', E', rfl, rfl, her3, hm'i, hm'E, hreply⟩)⟩
    · simp only [Value.field?] at hs1R ⊢
      simp [hs1R]
      rfl
    · simp only [Value.field?] at hs1L ⊢
      simp [hs1L]
      rfl
    · simp only [Value.field?] at hs1E ⊢
      simp [hs1E]

theorem CommentBatch.wellFormed_of_isWellFormed {td : TypeDecls} {gs : Globals}
    {comments : List Value} (hd : Model.DeclaresTypes td)
    (h : CommentBatch.isWellFormed.Apply td gs [.list comments] (.bool true)) :
    CommentBatch.WellFormed td comments := by
  cases h with
  | EApply _ hargs hbody =>
  have hty : ∀ c ∈ comments, c.HasType td (.struct "Comment") := by
    have hv : (Value.list comments).HasType td (.list (.struct "Comment")) := by
      cases hargs; assumption
    cases hv with
    | list hall => exact hall
  obtain ⟨b1, h1, hbody⟩ := Eval.let_inv hbody
  obtain ⟨b2, h2, hbody⟩ := Eval.let_inv hbody
  -- The initial `BatchScan`: empty maps.
  have hinit : CommentBatch.isWellFormed.Scan td [] (.option (some b1)) := by
    cases h1 with
    | @EStructNew fvs _ _ _ hnames hfs =>
    rcases fvs with _ | ⟨⟨f1, v1⟩, _ | ⟨⟨f2, v2⟩, _ | ⟨⟨f3, v3⟩, _ | _⟩⟩⟩ <;> simp at hnames
    obtain ⟨rfl, rfl, rfl⟩ := hnames
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
      forall_eq_or_imp, or_false, forall_eq] at hfs
    obtain ⟨e1, e2, e3⟩ := hfs
    obtain rfl := Eval.hashmapEmpty_inv e1
    obtain rfl := Eval.hashmapEmpty_inv e2
    obtain rfl := Eval.hashmapEmpty_inv e3
    exact .inr ⟨_, [], [], [], rfl, rfl, rfl, rfl, CommentBatch.isWellFormed.Inv.nil⟩
  obtain ⟨vs, a, accs, cb, cg, ps, body, he, hi, hf, hlen, hev, rfl⟩ := Eval.listFoldl_inv h2
  have he := Eval.varRef_inv he
  simp [lgtm_env, CommentBatch.isWellFormed] at he
  subst he
  cases hi with
  | ESome _ hi =>
  have hi := Eval.varRef_inv hi
  simp [lgtm_env] at hi
  subst hi
  cases Eval.lam_inv hf
  have hscan : CommentBatch.isWellFormed.Scan td comments (accs.getLastD (.option (some b1))) := by
    simpa using List.foldSteps_induct_prefix (P := CommentBatch.isWellFormed.Scan td) (d := [])
      hlen hinit fun p hp d hP =>
        CommentBatch.isWellFormed.step_scan hd (hty _ (List.mem_of_mem_foldSteps hp))
          (by simp [lgtm_env]) (by simp [lgtm_env]) hP (hev p hp)
  -- The final check: every parent a reply named has a `latestCreated` binding.
  cases hbody with
  | EOptionMatchNone _ _ _ _ _ hb => cases hb
  | EOptionMatchSome _ _ _ _ hs hbody =>
  have hs := Eval.varRef_inv hs
  simp only [lgtm_env, Option.some.injEq] at hs
  rw [hs] at hscan
  obtain hnone | ⟨s, R, L, E, hsv, hR, hL, hE, hinv⟩ := hscan
  · cases hnone
  cases hsv
  have hcarried : ∀ q ∈ E, ∃ c' ∈ comments, c'.field? "backendId" = some (.option (some q.1)) := by
    cases hbody with
    | EOptionMatchSome _ _ _ _ _ hb => cases hb
    | EOptionMatchNone _ _ _ _ hfi _ =>
    obtain ⟨vs', cb', cg', ps', body', hl, hf', hfound | ⟨hall, -⟩⟩ := Eval.listFindIndex_inv hfi
    · obtain ⟨_, _, _, _, _, _, h⟩ := hfound
      cases h
    obtain ⟨kvs, hm, rfl⟩ := Eval.hashmapToList_inv hl
    have hm := Eval.field?_of_structGet_varRef (by simp [lgtm_env]; rfl) hm
    rw [hE] at hm
    cases hm
    cases Eval.lam_inv hf'
    intro q hq
    have hq' := hall (.tuple [q.1, q.2]) (List.mem_map.mpr ⟨q, hq, rfl⟩)
    cases hq' with
    | EOptionMatchNone _ _ _ _ _ hb => cases hb
    | EOptionMatchSome _ _ _ _ hg _ =>
    obtain ⟨kvs', vk, hm', hk, hlook⟩ := Eval.hashmapGet_inv hg
    have hm' := Eval.field?_of_structGet_varRef (by simp [lgtm_env]; rfl) hm'
    rw [hL] at hm'
    cases hm'
    obtain ⟨tvs, ht, hidx⟩ := Eval.tupleGet_inv hk
    have ht := Eval.varRef_inv ht
    simp [lgtm_env] at ht
    subst ht
    simp at hidx
    subst hidx
    refine Classical.byContradiction fun hno => ?_
    have hno' : ∀ c ∈ comments, c.field? "backendId" ≠ some (.option (some q.1)) :=
      fun c hc hc' => hno ⟨c, hc, hc'⟩
    rw [hinv.latestNone q.1 (hinv.replyKeys q hq) hno'] at hlook
    cases hlook
  exact {
    hasType := hty
    backendIds := hinv.backendIds
    parentsInBatch := by
      intro c hc pid hpid
      obtain ⟨i, hi⟩ := Comment.hasType_createdTimestamp hd (hty c hc)
      obtain ⟨t, ht, -⟩ := hinv.reply c hc pid i hpid hi
      obtain ⟨k, hk, hb⟩ := KeyValues.mem_of_lookup?_key ht
      obtain rfl := hd.rigidServerId.2 k pid (hinv.replyKeys _ hk) hb
      exact hcarried _ hk
    refsDistinguish := hinv.refsDistinguish
    parentsCreatedBefore := hinv.before
    nodup := hinv.nodup }

end
