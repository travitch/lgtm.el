module

public import LgtmDeepLean.Lang.Eval.Yields
public import LgtmDeepLean.Lang.Progress
meta import LgtmDeepLean.Lang.Syntax
public import LgtmDeepLean.Lang.Value
public import LgtmDeepLean.Model.Basic.WellFormed
public import LgtmDeepLean.Model.CommentManager.Properties
public import LgtmDeepLean.Model.CommentThreads.Operations
public import LgtmDeepLean.Model.CommentThreads.Properties.Assemble
public import LgtmDeepLean.Model.CommentThreads.Properties.Nodup
public import LgtmDeepLean.Model.CommentThreads.Properties.Sorted
public import LgtmDeepLean.Model.Program

/-! # Progress for `CommentThreads.nextCommentInThread` and `previousCommentInThread`

The order `toThreadsOrdered` returns threads in, and the progress of the declarations this one calls
through to the bottom, are in `Properties.Sorted`; the hypotheses here are the ones that module's
docstring describes, and what it proves of `CommentThread.linearize` is what this spends at the call
this body makes.

`Progress` (Lang/Progress.lean) stated of one declaration, and then strengthened past it.  `¬Stuck`
over the body under the environment a call builds is the general property read off this
declaration: nothing it evaluates reaches a form no rule of `Eval` can fire on.  It is silent about
the two other ways an expression has no value — divergence, and an `unreachable` reached — so the
second conjunct says a call has a value after all, which is where the model's invariants are spent.

`Eval` has no rule for `unreachable` (`Eval.not_unreachable`), so a derivation of a value for the
body is itself the proof that neither `unreachable` in it was evaluated: "the unreachables are not
reachable" needs no separate statement, and there is nothing weaker that could be said about them —
an `unreachable` is reached or the call has a value.

The second conjunct implies the first, and that is the whole of what `Eval.unique` buys: a value by
one derivation rules out a `Stuck` derivation, because the value a `Stuck` mismatch premise gave a
subexpression is the one the construction gave it (`Eval.not_stuck`).  The converse fails — `¬Stuck`
holds of a body stopped at an `unreachable` — which is why the second conjunct is the one that has
to be proved. -/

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
private def CommentThreads.commentInThread.body (nextIndex : Expression) : Expression :=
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
private theorem CommentThreads.commentInThread.apply_exists {td : TypeDecls} {gs : Globals}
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
private theorem CommentThreads.nextCommentInThread.apply_exists {td : TypeDecls} {gs : Globals}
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

/-- `nextCommentInThread` never goes wrong and always answers: no subexpression of its body is
stuck, and a call to it has a value — so neither `unreachable` in it is reached, and the recursion
`CommentThread.linearize` makes terminates.

Both conjuncts come out of `CommentThreads.nextCommentInThread.apply_exists`: the second is it, and
the first is it through `Eval.not_stuck`, since an expression with a value does not reach a form no
rule of `Eval` can fire on.  So every hypothesis below is one the *construction* needs.

`hDeclares` and `hWellTyped` make the `varRef`s resolve and keep the values flowing through the body
well typed — the call to `CommentThread.linearize` is checked against `gs`, and so is the call to
`CommentManager.get` its body makes in turn.  `hDeclares` also lets the field reads be read at their
declared types: `selection.thread` is a `CommentThread`, which is what the call to `linearize` needs
of its third argument, and `c.ref` is a `CommentRef`, which is what makes the `==` the search runs
have an answer.

The rest is what the `unreachable`s cost, one hypothesis per `unreachable` reachable without it:

* `hThreadsWF.childrenRegistered` and `hCovered` are `linearize`'s two — a child ref with no node,
  and a node naming a comment the manager does not hold — and `hNode` is what puts the selected
  thread in range of both, since `CommentThreads.NodesCovered` speaks of registered nodes only.
  `hThreadsWF.childEdgeWf` is what makes the recursion over the children well founded, and
  `hManagerWF` is what gives each comment the sort's comparison a timestamp to compare
  (`CommentManager.timestampIsInt`).
* `hHasRef` is this body's own: the selected ref has to occur in the linearized thread for the
  search to find an index, which is `CommentThread.linearize_hasAllThreadComments` at `ref`,
  together with `hManagerWF.refMatchesKey` to turn the comment the manager holds back into the ref
  the map of the result carries.

The index read needs nothing further: a found index is in range and the list is non-empty, so
`min (i + 1) (length - 1)` is in range too, which is the second `unreachable` ruled out by
arithmetic rather than by an invariant. -/
theorem CommentThreads.nextCommentInThread.progress {td : TypeDecls} {gs : Globals}
    {threads manager selection thread ref rootRef : Value}
    (hDeclares : Model.Declares td gs)
    (hWellTyped : Globals.WellTyped td gs)
    (hThreadsWF : CommentThreads.WellFormed td threads)
    (hManagerWF : CommentManager.WellFormed td manager)
    (hCovered : CommentThreads.NodesCovered manager threads)
    (hSelection : selection.HasType td (.struct "SelectedComment"))
    (hThread : selection.field? "thread" = some thread)
    (hRef : selection.field? "comment" = some ref)
    (hNode : CommentThreads.node? threads rootRef = some thread)
    (hHasRef : CommentThread.HasRef threads thread ref) :
    ¬Stuck td (CommentThreads.nextCommentInThread.callEnv gs [threads, manager, selection])
        CommentThreads.nextCommentInThread.body ∧
      ∃ v, CommentThreads.nextCommentInThread.Apply td gs [threads, manager, selection] v := by
  obtain ⟨v, happly⟩ := CommentThreads.nextCommentInThread.apply_exists hWellTyped hDeclares
    hThreadsWF hManagerWF hCovered hSelection hThread hRef hNode hHasRef
  refine ⟨?_, v, happly⟩
  cases happly with
  | EApply _ _ hbody => exact Eval.not_stuck hbody

/-- `previousCommentInThread`'s own share: the index is `max 0 (i - 1)`, and it is in range because
a found index is and this one is no larger.

Unlike `nextCommentInThread`'s it needs nothing of the list's length, which is why `hIndex` here
does not read `linearizedCommentRefs` — the only asymmetry between the two. -/
private theorem CommentThreads.previousCommentInThread.apply_exists {td : TypeDecls} {gs : Globals}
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

/-- `previousCommentInThread` never goes wrong and always answers, for the reasons
`CommentThreads.nextCommentInThread.progress` does: the bodies differ only in the index they read at,
and this one's is in range by arithmetic alone.  Every hypothesis is the same one, spent the same
way. -/
theorem CommentThreads.previousCommentInThread.progress {td : TypeDecls} {gs : Globals}
    {threads manager selection thread ref rootRef : Value}
    (hDeclares : Model.Declares td gs)
    (hWellTyped : Globals.WellTyped td gs)
    (hThreadsWF : CommentThreads.WellFormed td threads)
    (hManagerWF : CommentManager.WellFormed td manager)
    (hCovered : CommentThreads.NodesCovered manager threads)
    (hSelection : selection.HasType td (.struct "SelectedComment"))
    (hThread : selection.field? "thread" = some thread)
    (hRef : selection.field? "comment" = some ref)
    (hNode : CommentThreads.node? threads rootRef = some thread)
    (hHasRef : CommentThread.HasRef threads thread ref) :
    ¬Stuck td (CommentThreads.previousCommentInThread.callEnv gs [threads, manager, selection])
        CommentThreads.previousCommentInThread.body ∧
      ∃ v, CommentThreads.previousCommentInThread.Apply td gs [threads, manager, selection] v := by
  obtain ⟨v, happly⟩ := CommentThreads.previousCommentInThread.apply_exists hWellTyped hDeclares
    hThreadsWF hManagerWF hCovered hSelection hThread hRef hNode hHasRef
  refine ⟨?_, v, happly⟩
  cases happly with
  | EApply _ _ hbody => exact Eval.not_stuck hbody

/-- A call to either declaration taken apart: the answer keeps the selection's version and thread and
selects the ref at `idxOf refs i`, where `refs` are the refs of the linearized thread and `i` is the
position of the first of them the `==` accepted.

`hIndex` is the caller's share, the inversion of the index expression the two bodies differ in. -/
private theorem CommentThreads.commentInThread.apply_inv {td : TypeDecls} {gs : Globals}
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
private theorem CommentThreads.previousCommentInThread.apply_inv {td : TypeDecls} {gs : Globals}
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
private theorem FuncDecl.Apply.unique {d : FuncDecl} {td : TypeDecls} {gs : Globals}
    {args : List Value} {v w : Value} (h₁ : d.Apply td gs args v) (h₂ : d.Apply td gs args w) :
    v = w := by
  cases h₁ with
  | EApply _ _ hb₁ => cases h₂ with
    | EApply _ _ hb₂ => exact Eval.unique hb₁ hb₂

/-- `previousCommentInThread` saturates at 0: when the selected comment is the first one in the
linearized thread, the answer selects that same comment, in the same version and thread. -/
theorem CommentThreads.previousCommentInThread.saturates {td : TypeDecls} {gs : Globals}
    {threads manager selection thread ref c v : Value} {cs : List Value}
    (hDeclares : Model.Declares td gs)
    (hThread : selection.field? "thread" = some thread)
    (hRef : selection.field? "comment" = some ref)
    (hLin : CommentThread.linearize.Apply td gs [threads, manager, thread] (.list (c :: cs)))
    (hFirst : c.field? "ref" = some ref)
    (h : CommentThreads.previousCommentInThread.Apply td gs [threads, manager, selection] v) :
    v.field? "version" = selection.field? "version" ∧
      v.field? "thread" = some thread ∧
      v.field? "comment" = some ref := by
  obtain ⟨thread', ref', cs', refs, pre, w, post, r, hT, hR, hL, hlen, hrefs, hsplit, hne, -,
    hidx, hver, hthr, hcom⟩ := CommentThreads.previousCommentInThread.apply_inv hDeclares h
  obtain rfl : thread = thread' := Option.some.inj (hThread.symm.trans hT)
  obtain rfl : ref = ref' := Option.some.inj (hRef.symm.trans hR)
  obtain rfl : cs' = c :: cs := by simpa using hL.unique hLin
  -- The first ref is the selected one, so the search stops there.
  obtain ⟨r₀, rest, rfl⟩ : ∃ r₀ rest, refs = r₀ :: rest := by
    cases refs with
    | nil => simp at hlen
    | cons r₀ rest => exact ⟨r₀, rest, rfl⟩
  obtain rfl : ref = r₀ := Option.some.inj (hFirst.symm.trans (hrefs (c, r₀) (by simp)))
  obtain rfl : pre = [] := by
    cases pre with
    | nil => rfl
    | cons u pre =>
      obtain ⟨rfl, -⟩ := List.cons.inj hsplit
      exact absurd rfl (hne ref List.mem_cons_self)
  obtain rfl : ref = r := by
    simpa [Value.index?, show max (0 : Int) (-1) = 0 by omega] using hidx
  exact ⟨hver, hthr, hcom⟩

/-- `A ++ x :: B = C ++ x :: D` splits at the same place when `x` occurs in neither prefix. -/
private theorem List.eq_of_append_cons_of_not_mem {α : Type} {A B C D : List α} {x : α}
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

/-- `previousCommentInThread` steps back one comment: when the selected comment is not the first
of the linearized thread, the answer selects the comment just before it.

That the search stops at `ref` rather than at an earlier copy of it is
`CommentThread.linearize_refsNodup`, which is what the well-formedness hypotheses are for. -/
theorem CommentThreads.previousCommentInThread.selectsPrevious {td : TypeDecls} {gs : Globals}
    {threads manager selection thread rootRef ref prev v : Value}
    {cs refs pre post : List Value}
    (hDeclares : Model.Declares td gs)
    (hThreadsWF : CommentThreads.WellFormed td threads)
    (hManagerWF : CommentManager.WellFormed td manager)
    (hNode : CommentThreads.node? threads rootRef = some thread)
    (hThread : selection.field? "thread" = some thread)
    (hRef : selection.field? "comment" = some ref)
    (hLin : CommentThread.linearize.Apply td gs [threads, manager, thread] (.list cs))
    (hRefsLen : cs.length = refs.length)
    (hRefs : ∀ p ∈ cs.zip refs, p.1.field? "ref" = some p.2)
    (hSplit : refs = pre ++ prev :: ref :: post)
    (h : CommentThreads.previousCommentInThread.Apply td gs [threads, manager, selection] v) :
    v.field? "version" = selection.field? "version" ∧
      v.field? "thread" = some thread ∧
      v.field? "comment" = some prev := by
  obtain ⟨thread', ref', cs', refs', pre', w, post', r, hT, hR, hL, hlen, hrefs, hsplit, hne, hw,
    hidx, hver, hthr, hcom⟩ := CommentThreads.previousCommentInThread.apply_inv hDeclares h
  obtain rfl : thread = thread' := Option.some.inj (hThread.symm.trans hT)
  obtain rfl : ref = ref' := Option.some.inj (hRef.symm.trans hR)
  obtain rfl : cs = cs' := by simpa using hLin.unique hL
  obtain rfl : refs = refs' := List.eq_of_zip_unique hRefsLen hlen fun p hp q hq hpq =>
    Option.some.inj ((hRefs p hp).symm.trans (hpq ▸ hrefs q hq))
  -- The ref the search accepted is the selected one: it is a `CommentRef`, which is rigid.
  have hwTy : w.HasType td (.struct "CommentRef") := by
    have hwMem : w ∈ refs := by rw [hsplit]; simp
    obtain ⟨c, hp⟩ := exists_mem_zip_of_mem_right hlen hwMem
    obtain ⟨-, hsound⟩ := CommentThread.linearize_nodup_sound hDeclares hThreadsWF hManagerWF
      thread rootRef cs hNode hLin
    obtain ⟨r₀, -, hget⟩ := hsound c (List.of_mem_zip hp).1
    obtain ⟨rv, hrv, hrvTy⟩ := Value.hasType_field
      (CommentManager.hasType_get? hDeclares.toDeclaresTypes hManagerWF hget) hDeclares.comment
      (f := "ref") (t := .struct "CommentRef") rfl
    obtain rfl : rv = w := Option.some.inj (hrv.symm.trans (hrefs _ hp))
    exact hrvTy
  obtain rfl : ref = w := (CommentRef.eq_of_beq? hDeclares.toDeclaresTypes w ref hwTy hw).symm
  -- So the search stopped just after `prev`, since `ref` occurs once.
  have hnd := CommentThread.linearize_refsNodup hDeclares hThreadsWF hManagerWF hNode hLin
    hRefsLen hRefs
  have hnotPre : ref ∉ pre ++ [prev] := by
    rw [hSplit] at hnd
    have hnd' : (pre ++ [prev] ++ ref :: post).Nodup := by simpa using hnd
    intro hm
    exact (List.nodup_append.mp hnd').2.2 ref hm ref List.mem_cons_self rfl
  have hSplit' : refs = (pre ++ [prev]) ++ ref :: post := by rw [hSplit]; simp
  obtain rfl : pre' = pre ++ [prev] :=
    List.eq_of_append_cons_of_not_mem (hsplit.symm.trans hSplit')
      (fun hm => hne ref hm rfl) hnotPre
  obtain rfl : prev = r := by simpa [Value.index?, hSplit] using hidx
  exact ⟨hver, hthr, hcom⟩

/-- `CommentThreads.commentInThread.apply_inv` at `nextCommentInThread`'s index. -/
private theorem CommentThreads.nextCommentInThread.apply_inv {td : TypeDecls} {gs : Globals}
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
private theorem CommentThreads.nextCommentInThread.apply_inv_nodup {td : TypeDecls}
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

/-- `nextCommentInThread` saturates at the last comment: when the selected comment is the last one
in the linearized thread, the answer selects that same comment, in the same version and thread.

Unlike `previousCommentInThread.saturates` this needs the well-formedness hypotheses: the search
stops at the first copy of `ref`, so the last comment must not also occur earlier. -/
theorem CommentThreads.nextCommentInThread.saturates {td : TypeDecls} {gs : Globals}
    {threads manager selection thread rootRef ref c v : Value} {cs : List Value}
    (hDeclares : Model.Declares td gs)
    (hThreadsWF : CommentThreads.WellFormed td threads)
    (hManagerWF : CommentManager.WellFormed td manager)
    (hNode : CommentThreads.node? threads rootRef = some thread)
    (hThread : selection.field? "thread" = some thread)
    (hRef : selection.field? "comment" = some ref)
    (hLin : CommentThread.linearize.Apply td gs [threads, manager, thread] (.list (cs ++ [c])))
    (hLast : c.field? "ref" = some ref)
    (h : CommentThreads.nextCommentInThread.Apply td gs [threads, manager, selection] v) :
    v.field? "version" = selection.field? "version" ∧
      v.field? "thread" = some thread ∧
      v.field? "comment" = some ref := by
  obtain ⟨cs', refs, pre, post, r, hL, hlen, hrefs, hnd, hsplit, hnotPre, hidx, hver, hthr,
    hcom⟩ := CommentThreads.nextCommentInThread.apply_inv_nodup hDeclares hThreadsWF hManagerWF
      hNode hThread hRef h
  obtain rfl : cs' = cs ++ [c] := by simpa using hL.unique hLin
  -- The last ref is the selected one, and it occurs once, so the search stopped there.
  obtain ⟨init, l, rfl⟩ : ∃ init l, refs = init ++ [l] := by
    rcases List.eq_nil_or_concat refs with rfl | ⟨init, l, rfl⟩
    · simp at hlen
    · exact ⟨init, l, by simp⟩
  have hinit : cs.length = init.length := by simpa using hlen
  obtain rfl : l = ref := Option.some.inj ((hrefs (c, l) (by simp [List.zip_append hinit])).symm.trans hLast)
  have hnotInit : l ∉ init := by
    intro hm
    exact (List.nodup_append.mp hnd).2.2 l hm l List.mem_cons_self rfl
  obtain rfl : pre = init := List.eq_of_append_cons_of_not_mem hsplit.symm hnotPre hnotInit
  obtain rfl : r = l := by
    have hmin : min ((pre.length : Int) + 1) (((pre ++ [l]).length : Int) - 1) = pre.length := by
      simp; omega
    rw [hmin] at hidx
    simpa [Value.index?] using hidx.symm
  exact ⟨hver, hthr, hcom⟩

/-- `nextCommentInThread` steps forward one comment: when the selected comment is not the last
of the linearized thread, the answer selects the comment just after it. -/
theorem CommentThreads.nextCommentInThread.selectsNext {td : TypeDecls} {gs : Globals}
    {threads manager selection thread rootRef ref next v : Value}
    {cs refs pre post : List Value}
    (hDeclares : Model.Declares td gs)
    (hThreadsWF : CommentThreads.WellFormed td threads)
    (hManagerWF : CommentManager.WellFormed td manager)
    (hNode : CommentThreads.node? threads rootRef = some thread)
    (hThread : selection.field? "thread" = some thread)
    (hRef : selection.field? "comment" = some ref)
    (hLin : CommentThread.linearize.Apply td gs [threads, manager, thread] (.list cs))
    (hRefsLen : cs.length = refs.length)
    (hRefs : ∀ p ∈ cs.zip refs, p.1.field? "ref" = some p.2)
    (hSplit : refs = pre ++ ref :: next :: post)
    (h : CommentThreads.nextCommentInThread.Apply td gs [threads, manager, selection] v) :
    v.field? "version" = selection.field? "version" ∧
      v.field? "thread" = some thread ∧
      v.field? "comment" = some next := by
  obtain ⟨cs', refs', pre', post', r, hL, hlen, hrefs, hnd, hsplit, hnotPre', hidx, hver, hthr,
    hcom⟩ := CommentThreads.nextCommentInThread.apply_inv_nodup hDeclares hThreadsWF hManagerWF
      hNode hThread hRef h
  obtain rfl : cs = cs' := by simpa using hLin.unique hL
  obtain rfl : refs = refs' := List.eq_of_zip_unique hRefsLen hlen fun p hp q hq hpq =>
    Option.some.inj ((hRefs p hp).symm.trans (hpq ▸ hrefs q hq))
  -- `ref` occurs once, so the search stopped at `pre`, and `next` is in range after it.
  have hnotPre : ref ∉ pre := by
    rw [hSplit] at hnd
    intro hm
    exact (List.nodup_append.mp hnd).2.2 ref hm ref List.mem_cons_self rfl
  obtain rfl : pre' = pre :=
    List.eq_of_append_cons_of_not_mem (hsplit.symm.trans hSplit) hnotPre' hnotPre
  subst hSplit
  have hmin : min ((pre'.length : Int) + 1) (((pre' ++ ref :: next :: post).length : Int) - 1) =
      (pre'.length : Int) + 1 := by
    simp; omega
  obtain rfl : r = next := by
    have : ((pre'.length : Int) + 1).toNat = pre'.length + 1 := by omega
    rw [hmin] at hidx
    simpa [Value.index?, this, List.getElem?_append_right,
      show (0 : Int) ≤ pre'.length + 1 by omega] using hidx.symm
  exact ⟨hver, hthr, hcom⟩

end
