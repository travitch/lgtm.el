module

public import LgtmDeepLean.Lang.Eval.Yields
public import LgtmDeepLean.Lang.Progress
meta import LgtmDeepLean.Lang.Syntax
public import LgtmDeepLean.Lang.Value
public import LgtmDeepLean.Model.Basic.WellFormed
public import LgtmDeepLean.Model.CommentManager.Properties
public import LgtmDeepLean.Model.CommentThreads.Helpers
public import LgtmDeepLean.Model.CommentThreads.Operations
public import LgtmDeepLean.Model.CommentThreads.Properties.Assemble
public import LgtmDeepLean.Model.CommentThreads.Properties.Nodup
public import LgtmDeepLean.Model.CommentThreads.Properties.Sorted
public import LgtmDeepLean.Model.Program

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
      match ~(Expression.listIndex (.varRef "linearizedCommentRefs") (.varRef "nextIndex")) with
      | none => (unreachable "The next comment index must exist in the linearized comment list" : struct CommentRef)
      | some(r) => r;
    new SelectedComment { version = selection.version, thread = selection.thread, comment = nextCommentRef }]

/-- The second conjunct for either declaration: a call has a value, which is where the two
`unreachable`s are paid for.

`Eval` has no rule for the form, so building a derivation *is* showing neither branch that reaches
one is taken.  The search finds an index because the selected ref occurs among the refs of the
linearized thread — `CommentThread.linearize_hasAllThreadComments` at `ref`, with
`hManagerWF.refMatchesKey` to turn the comment the manager holds back into the ref the mapping read
off it — and `exists_first_of_mem` is what turns that into the split
`Eval.Yields.listFindIndex_found` needs.

`CommentRef.beq?_eq_some` is what the `==` costs, three times over: it has an answer at all, it is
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
      cases hev with
      | EMax _ _ h₁ h₂ =>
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

/-- The body `nextThread` and `previousThread` share, with the index they read the answer at, the
names they bind it and the thread at it to, and the branch for another version left open.
`CommentThreads.thread.apply_inv` is applied to each at `rfl`, which is what holds this to them. -/
def CommentThreads.thread.body (idxName thrName : String)
    (nextIndex otherVersion : Expression) : Expression :=
  .let_ "orderedThreads"
    (.app (.varRef "CommentThreads.toThreadsOrdered") [.varRef "threads", .varRef "manager"])
    (.let_ "expectThreadAt"
      (.lam [("idx", .int)]
        (.optionMatch (.listIndex (.varRef "orderedThreads") (.varRef "idx"))
          (.unreachable (.struct "CommentThread") "Thread indexing is required to be total") "thread"
          (.varRef "thread")))
      (.ite (.equals (.varRef "version") (.structGet (.varRef "selection") "version"))
        (.optionMatch
          (.listFindIndex (.varRef "orderedThreads")
            (.lam [("thread", .struct "CommentThread")]
              (.equals (.structGet (.varRef "thread") "value")
                (.structGet (.structGet (.varRef "selection") "thread") "value"))))
          (.optionNone (.struct "SelectedComment")) "currentIndex"
          (.let_ idxName nextIndex
            (.let_ thrName (.app (.varRef "expectThreadAt") [.varRef idxName])
              (.optionSome (.structNew "SelectedComment"
                [("version", .varRef "version"), ("thread", .varRef thrName),
                  ("comment", .structGet (.varRef thrName) "value")])))))
        otherVersion))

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
      ("selection", .struct "SelectedComment")])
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
    (h : d.Apply td gs [threads, manager, version, selection] v) :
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
  -- the version comparison takes the first branch
  cases hev with
  | EIteFalse _ _ _ hc _ =>
    exfalso
    cases hc with
    | EEquals _ _ h1 h2 hb =>
      have e1 := Eval.varRef_inv h1
      obtain ⟨_, _, hs, hf⟩ := Eval.structGet_inv h2
      have e2 := Eval.varRef_inv hs
      simp [lgtm_env] at e1 e2
      subst e1 e2
      obtain rfl : _ = version := Option.some.inj (hf.symm.trans (by simpa [Value.field?] using hVersion))
      simp [hVersionEq] at hb
  | EIteTrue _ _ _ _ hev =>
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
    (h : CommentThreads.nextThread.Apply td gs [threads, manager, version, selection] v) :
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
    (h : CommentThreads.previousThread.Apply td gs [threads, manager, version, selection] v) :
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

/-- A search that came out empty, read off the match that answers `true` only then: the predicate
said `false` of every element. -/
theorem Eval.findIndex_lam_none {td : TypeDecls} {env : Env} {xs y : String} {vs : List Value}
    {ps : List (String × Ty)} {body : Expression} {b : Bool} (hxs : env.lookup xs = some (.list vs))
    (h : Eval td env
      (.optionMatch (.listFindIndex (.varRef xs) (.lam ps body)) (.boolLit b) y (.boolLit (!b)))
      (.bool b)) :
    ∀ u ∈ vs, Eval td (Env.extend env ps [u]) body (.bool false) := by
  cases h with
  | EOptionMatchNone _ _ _ _ hs _ =>
    obtain ⟨vs', cb, cg, ps', body', he, hf, hfound | ⟨hall, -⟩⟩ := Eval.listFindIndex_inv hs
    · obtain ⟨_, _, _, _, _, _, h⟩ := hfound
      cases h
    · have := Eval.varRef_inv he
      rw [hxs] at this
      cases this
      cases Eval.lam_inv hf
      simpa [Env.closure] using hall
  | EOptionMatchSome _ _ _ _ _ hb =>
    cases b <;> cases hb

/-- And one that came out with an index: the predicate said `true` of some element. -/
theorem Eval.findIndex_lam_some {td : TypeDecls} {env : Env} {xs y : String} {vs : List Value}
    {ps : List (String × Ty)} {body : Expression} (hxs : env.lookup xs = some (.list vs))
    (h : Eval td env
      (.optionMatch (.listFindIndex (.varRef xs) (.lam ps body)) (.boolLit true) y (.boolLit false))
      (.bool false)) :
    ∃ w ∈ vs, Eval td (Env.extend env ps [w]) body (.bool true) := by
  cases h with
  | EOptionMatchNone _ _ _ _ _ hb => cases hb
  | EOptionMatchSome _ _ _ _ hs _ =>
    obtain ⟨vs', cb, cg, ps', body', he, hf, ⟨pre, w, post, hsplit, -, hw, -⟩ | ⟨-, h⟩⟩ :=
      Eval.listFindIndex_inv hs
    · have := Eval.varRef_inv he
      rw [hxs] at this
      cases this
      cases Eval.lam_inv hf
      exact ⟨w, by simp [hsplit], by simpa [Env.closure] using hw⟩
    · cases h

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

theorem CommentBatch.isWellFormed.backendIds {td : TypeDecls} {env : Env} {comments : List Value}
    (hc : env.lookup "comments" = some (.list comments))
    (h : Eval td env
      (.optionMatch (.listFindIndex (.varRef "comments")
          (.lam [("c", .struct "Comment")]
            (.optionMatch (.structGet (.varRef "c") "backendId") (.boolLit true) "_sid"
              (.boolLit false))))
        (.boolLit true) "_i" (.boolLit false))
      (.bool true)) :
    ∀ c ∈ comments, ∃ sid, c.field? "backendId" = some (.option (some sid)) := by
  intro c hmem
  have hu := Eval.findIndex_lam_none (b := true) hc h c hmem
  cases hu with
  | EOptionMatchNone _ _ _ _ _ hb => cases hb
  | EOptionMatchSome _ _ _ _ hs _ =>
    exact ⟨_, Eval.field?_of_structGet_varRef (by simp [lgtm_env]) hs⟩

theorem CommentBatch.isWellFormed.parentsInBatch {td : TypeDecls} {env : Env}
    {comments : List Value} (hd : Model.DeclaresTypes td)
    (hty : ∀ c ∈ comments, c.HasType td (.struct "Comment"))
    (hc : env.lookup "comments" = some (.list comments))
    (h : Eval td env
      (.optionMatch (.listFindIndex (.varRef "comments")
          (.lam [("c", .struct "Comment")]
            (.optionMatch (.structGet (.varRef "c") "parent") (.boolLit false) "pid"
              (.optionMatch (.listFindIndex (.varRef "comments")
                  (.lam [("c2", .struct "Comment")]
                    (.equals (.structGet (.varRef "c2") "backendId")
                      (.optionSome (.varRef "pid")))))
                (.boolLit true) "_j" (.boolLit false)))))
        (.boolLit true) "_i" (.boolLit false))
      (.bool true)) :
    ∀ c ∈ comments, ∀ pid, c.field? "parent" = some (.option (some pid)) →
      ∃ c' ∈ comments, c'.field? "backendId" = some (.option (some pid)) := by
  intro c hmem pid hpid
  have hu := Eval.findIndex_lam_none (b := true) hc h c hmem
  cases hu with
  | EOptionMatchNone _ _ _ _ hs _ =>
    have := Eval.field?_of_structGet_varRef (u := c) (by simp [lgtm_env]) hs
    rw [hpid] at this
    cases this
  | EOptionMatchSome _ _ _ _ hs hinner =>
    have := Eval.field?_of_structGet_varRef (u := c) (by simp [lgtm_env]) hs
    rw [hpid] at this
    cases this
    obtain ⟨c', hmem', hc'⟩ := Eval.findIndex_lam_some (vs := comments) (by simp [lgtm_env, hc]) hinner
    cases hc' with
    | EEquals _ _ hl hr hbeq =>
      have hl := Eval.field?_of_structGet_varRef (u := c') (by simp [lgtm_env]) hl
      cases hr with
      | ESome _ hr =>
        have hr := Eval.varRef_inv hr
        simp [lgtm_env] at hr
        subst hr
        obtain ⟨w, hw, hwTy⟩ := Value.hasType_field (hty c' hmem') hd.comment
          (f := "backendId") (t := .option (.struct "ServerId")) rfl
        rw [hl] at hw
        cases hw
        cases hwTy with
        | optionNone => simp [Value.beq?] at hbeq
        | optionSome hsTy =>
          refine ⟨c', hmem', ?_⟩
          rw [hl, ServerId.eq_of_beq? hd _ _ hsTy (by simpa [Value.beq?] using hbeq)]

theorem CommentBatch.isWellFormed.refsUnique {td : TypeDecls} {env : Env} {comments : List Value}
    (hc : env.lookup "comments" = some (.list comments))
    (h : Eval td env
      (.optionMatch (.listFindIndex (.varRef "comments")
          (.lam [("c", .struct "Comment")]
            (.boolNot (.equals (.listLength (.listFilter (.varRef "comments")
                (.lam [("c2", .struct "Comment")]
                  (.equals (.structGet (.varRef "c2") "ref") (.structGet (.varRef "c") "ref")))))
              (.intLit 1)))))
        (.boolLit true) "_i" (.boolLit false))
      (.bool true)) :
    ∀ c ∈ comments, ∃ p : Value → Bool, (comments.filter p).length = 1 ∧
      ∀ c' ∈ comments, c'.field? "ref" = c.field? "ref" → p c' = true := by
  intro c hmem
  have hu := Eval.findIndex_lam_none (b := true) hc h c hmem
  obtain ⟨b, hb, hbv⟩ := Eval.boolNot_inv hu
  obtain rfl : b = true := by simpa using hbv
  cases hb with
  | EEquals _ _ hl hr hbeq =>
    cases hr
    obtain ⟨vs, hf, hlen⟩ := Eval.listLength_inv hl
    obtain ⟨vs', p, cb, cg, ps, body, he, hlam, hall, hres⟩ := Eval.listFilter_inv hf
    have := Eval.varRef_inv he
    simp [lgtm_env, hc] at this
    subst this
    cases Eval.lam_inv hlam
    simp only [Value.list.injEq] at hres
    subst hres
    refine ⟨p, ?_, ?_⟩
    · simp only [hlen, Value.beq?] at hbeq
      exact_mod_cast (by simpa using hbeq : ((comments.filter p).length : Int) = 1)
    · intro c' hmem' hrefs
      cases hall c' hmem' with
      | EEquals _ _ hl' hr' hbeq' =>
        have hl' := Eval.field?_of_structGet_varRef (u := c') (by simp [lgtm_env]) hl'
        have hr' := Eval.field?_of_structGet_varRef (u := c) (by simp [lgtm_env]) hr'
        rw [hrefs, hr'] at hl'
        cases hl'
        exact (Value.beq?_eq_some_iff _ _ _ hbeq').mpr (Value.Equiv.refl _)

theorem CommentBatch.isWellFormed.parentsCreatedBefore {td : TypeDecls} {env : Env}
    {comments : List Value} (hc : env.lookup "comments" = some (.list comments))
    (h : Eval td env
      (.optionMatch (.listFindIndex (.varRef "comments")
          (.lam [("c", .struct "Comment")]
            (.optionMatch (.structGet (.varRef "c") "parent") (.boolLit false) "pid"
              (.optionMatch (.listFindIndex (.varRef "comments")
                  (.lam [("c2", .struct "Comment")]
                    (.boolAnd
                      (.equals (.structGet (.varRef "c2") "backendId")
                        (.optionSome (.varRef "pid")))
                      (.boolNot (.lt (.structGet (.varRef "c2") "createdTimestamp")
                        (.structGet (.varRef "c") "createdTimestamp"))))))
                (.boolLit false) "_j" (.boolLit true)))))
        (.boolLit true) "_i" (.boolLit false))
      (.bool true)) :
    ∀ c ∈ comments, ∀ pid i,
      c.field? "parent" = some (.option (some pid)) →
      c.field? "createdTimestamp" = some (.int i) →
      ∀ c' ∈ comments, ∀ j, c'.field? "backendId" = some (.option (some pid)) →
        c'.field? "createdTimestamp" = some (.int j) → j < i := by
  intro c hmem pid i hpid hi c' hmem' j hsid hj
  have hu := Eval.findIndex_lam_none (b := true) hc h c hmem
  cases hu with
  | EOptionMatchNone _ _ _ _ hs _ =>
    have := Eval.field?_of_structGet_varRef (u := c) (by simp [lgtm_env]) hs
    rw [hpid] at this
    cases this
  | EOptionMatchSome _ _ _ _ hs hinner =>
    have := Eval.field?_of_structGet_varRef (u := c) (by simp [lgtm_env]) hs
    rw [hpid] at this
    cases this
    have hev := Eval.findIndex_lam_none (b := false) (vs := comments) (by simp [lgtm_env, hc]) hinner c' hmem'
    cases hev with
    | EBoolAndFalse _ _ hl =>
      cases hl with
      | EEquals _ _ hl hr hbeq =>
        have hl := Eval.field?_of_structGet_varRef (u := c') (by simp [lgtm_env]) hl
        rw [hsid] at hl
        cases hl
        cases hr with
        | ESome _ hr =>
          have hr := Eval.varRef_inv hr
          simp [lgtm_env] at hr
          subst hr
          exact absurd ((Value.beq?_eq_some_iff _ _ _ hbeq).mpr (Value.Equiv.refl _)) (by simp)
    | EBoolAndTrue _ _ _ hr =>
      obtain ⟨b, hb, hbv⟩ := Eval.boolNot_inv hr
      obtain rfl : b = true := by simpa using hbv
      cases hb with
      | ELt _ _ hl hr hlt =>
        have hl := Eval.field?_of_structGet_varRef (u := c') (by simp [lgtm_env]) hl
        have hr := Eval.field?_of_structGet_varRef (u := c) (by simp [lgtm_env]) hr
        rw [hj] at hl
        rw [hi] at hr
        cases hl
        cases hr
        simpa [Value.lt?, Value.cmp?] using hlt

/-- One ref per comment of the batch, the comment itself included, is a batch whose comments differ
and whose refs tell them apart. -/
theorem CommentBatch.refsUnique_spec {comments : List Value}
    (h : ∀ c ∈ comments, ∃ p : Value → Bool, (comments.filter p).length = 1 ∧
      ∀ c' ∈ comments, c'.field? "ref" = c.field? "ref" → p c' = true) :
    (∀ c ∈ comments, ∀ c' ∈ comments, ∀ ref,
      c.field? "ref" = some ref → c'.field? "ref" = some ref → c = c') ∧ comments.Nodup := by
  constructor
  · intro c hc c' hc' ref hr hr'
    obtain ⟨p, hlen, hp⟩ := h c hc
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hlen
    have h1 : c ∈ comments.filter p := List.mem_filter.mpr ⟨hc, hp c hc rfl⟩
    have h2 : c' ∈ comments.filter p := List.mem_filter.mpr ⟨hc', hp c' hc' (hr'.trans hr.symm)⟩
    rw [hx, List.mem_singleton] at h1 h2
    rw [h1, h2]
  · -- Every sublist is duplicate-free: a repeat `a` would put `[a, a]` under the filter for `a`.
    suffices ∀ s : List Value, s.Sublist comments → s.Nodup from this _ (List.Sublist.refl _)
    intro s
    induction s with
    | nil => intro _; exact List.nodup_nil
    | cons a t ih =>
      intro hsub
      refine List.nodup_cons.mpr ⟨fun hat => ?_, ih (List.sublist_of_cons_sublist hsub)⟩
      have ha : a ∈ comments := hsub.subset List.mem_cons_self
      obtain ⟨p, hlen, hp⟩ := h a ha
      have haa : [a, a].Sublist comments :=
        (List.Sublist.cons_cons a (List.singleton_sublist.mpr hat)).trans hsub
      have := (haa.filter p).length_le
      simp [hp a ha rfl, hlen] at this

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
  obtain ⟨b3, h3, hbody⟩ := Eval.let_inv hbody
  obtain ⟨b4, h4, hbody⟩ := Eval.let_inv hbody
  obtain ⟨hbody, e4⟩ := Eval.boolAnd_true_inv hbody
  obtain ⟨hbody, e3⟩ := Eval.boolAnd_true_inv hbody
  obtain ⟨e1, e2⟩ := Eval.boolAnd_true_inv hbody
  have hv1 := Eval.varRef_inv e1
  have hv2 := Eval.varRef_inv e2
  have hv3 := Eval.varRef_inv e3
  have hv4 := Eval.varRef_inv e4
  simp [lgtm_env] at hv1 hv2 hv3 hv4
  subst b1 b2 b3 b4
  obtain ⟨hdist, hnodup⟩ := CommentBatch.refsUnique_spec
    (CommentBatch.isWellFormed.refsUnique (comments := comments) (by simp [lgtm_env, CommentBatch.isWellFormed]) h3)
  exact {
    hasType := hty
    backendIds := CommentBatch.isWellFormed.backendIds
      (comments := comments) (by simp [lgtm_env, CommentBatch.isWellFormed]) h1
    parentsInBatch := CommentBatch.isWellFormed.parentsInBatch hd hty
      (comments := comments) (by simp [lgtm_env, CommentBatch.isWellFormed]) h2
    refsDistinguish := hdist
    parentsCreatedBefore := CommentBatch.isWellFormed.parentsCreatedBefore
      (comments := comments) (by simp [lgtm_env, CommentBatch.isWellFormed]) h4
    nodup := hnodup }

end
