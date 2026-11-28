module

public import LgtmDeepLean.Lang.Eval.Yields
public import LgtmDeepLean.Lang.Progress
public import LgtmDeepLean.Lang.Value
public import LgtmDeepLean.Model.Basic.WellFormed
public import LgtmDeepLean.Model.CommentManager.Properties
public import LgtmDeepLean.Model.CommentThreads.Operations
public import LgtmDeepLean.Model.CommentThreads.Lemmas
public import LgtmDeepLean.Model.CommentThreads.Properties.Assemble
public import LgtmDeepLean.Model.CommentThreads.Properties.Nodup
public import LgtmDeepLean.Model.CommentThreads.Properties.Sorted
public import LgtmDeepLean.Model.Program
public import LgtmDeepLean.Model.WellTyped
meta import LgtmDeepLean.Lang.Guarantee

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
@[lgtm_progress, lgtm_result]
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

/-- `previousCommentInThread` never goes wrong and always answers, for the reasons
`CommentThreads.nextCommentInThread.progress` does: the bodies differ only in the index they read at,
and this one's is in range by arithmetic alone.  Every hypothesis is the same one, spent the same
way. -/
@[lgtm_progress, lgtm_result]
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

/-! ## Moving between threads

`nextThread` and `previousThread` find the selected thread in `toThreadsOrdered` by comparing roots
(`thread.value`), so the hypotheses name the ordered threads `ts` beside the roots `roots` read off
them, and the answer is the thread of `ts` the index lands on rather than `selection.thread` itself.
Where the search could stop at an earlier thread with the same root,
`CommentThreads.toThreadsOrdered.rootsNodup` is what rules that out; `hVersionTy` is what makes the
`version == selection.version` comparison answer. -/

/-- `nextThread` saturates at the last thread: when the selected thread's root is the root of the
last thread in `toThreadsOrdered` order, the answer selects that thread, at its root comment. -/
theorem CommentThreads.nextThread.saturates {td : TypeDecls} {gs : Globals}
    {threads manager version selection sel ref last v : Value} {ts roots init : List Value}
    (hDeclares : Model.Declares td gs)
    (hThreadsWF : CommentThreads.WellFormed td threads)
    (hManagerWF : CommentManager.WellFormed td manager)
    (hVersionTy : version.HasType td (.ind "FileVersion"))
    (hVersion : selection.field? "version" = some version)
    (hThread : selection.field? "thread" = some sel)
    (hRoot : sel.field? "value" = some ref)
    (hOrd : CommentThreads.toThreadsOrdered.Apply td gs [threads, manager] (.list ts))
    (hRootsLen : ts.length = roots.length)
    (hRoots : ∀ p ∈ ts.zip roots, p.1.field? "value" = some p.2)
    (hSplit : ts = init ++ [last])
    (hLast : last.field? "value" = some ref)
    (h : CommentThreads.nextThread.Apply td gs [threads, manager, version, selection] v) :
    ∃ w, v = .option (some w) ∧
      w.field? "version" = some version ∧
      w.field? "thread" = some last ∧
      w.field? "comment" = some ref := by
  obtain ⟨ts', hOrd', hcases⟩ := CommentThreads.nextThread.apply_inv hDeclares hVersionTy hVersion h
  obtain rfl : ts = ts' := by simpa using hOrd.unique hOrd'
  have hTy := CommentThreads.toThreadsOrdered.value_hasType hDeclares hThreadsWF hManagerWF hOrd
  have hnd : (ts.map (·.field? "value")).Nodup := by
    rw [map_eq_map_of_zip (f := (·.field? "value")) (g := some) hRootsLen hRoots]
    exact (CommentThreads.toThreadsOrdered.rootsNodup hDeclares hThreadsWF hManagerWF hOrd
      hRootsLen hRoots).map some fun _ _ h heq => h (Option.some.inj heq)
  subst hSplit
  rcases hcases with ⟨pre, w, post, t, a, w', hsplit, hpre, hw, hidx, ha, rfl, hver, hthr, hcom⟩ |
    ⟨hall, -⟩
  · -- the search stopped at `last`, since its root occurs once
    obtain ⟨r, hr, hrTy⟩ := hTy w (by rw [hsplit]; simp)
    have hwRef := hw.eq_true hDeclares.toDeclaresTypes hThread hRoot hr hrTy
    have hinit : ∀ u ∈ init, ¬u.field? "value" = some ref := by
      intro u hu hu'
      rw [List.map_append] at hnd
      exact (List.nodup_append.mp hnd).2.2 _ (List.mem_map_of_mem hu) _ (by simp [hLast]) hu'
    obtain ⟨rfl, rfl, rfl⟩ := List.eq_of_append_cons_first (P := (·.field? "value" = some ref))
      hsplit hLast hwRef hinit fun u hu hu' => (hpre u hu).not_false hThread hRoot hu'
    -- and `min (i + 1) (length - 1)` is `i` there
    have hmin : min ((init.length : Int) + 1) (((init ++ [last]).length : Int) - 1) =
        init.length := by
      simp; omega
    rw [hmin] at hidx
    obtain rfl : t = last := by simpa [Value.index?] using hidx.symm
    obtain rfl : a = ref := Option.some.inj (ha.symm.trans hLast)
    exact ⟨w', rfl, hver, hthr, hcom⟩
  · exact ((hall last (by simp)).not_false hThread hRoot hLast).elim

/-- `nextThread` steps forward one thread: when the selected thread's root is not the last root in
`toThreadsOrdered` order, the answer selects the thread just after it, at its root comment. -/
theorem CommentThreads.nextThread.selectsNext {td : TypeDecls} {gs : Globals}
    {threads manager version selection sel ref cur next nextRef v : Value}
    {ts roots pre post : List Value}
    (hDeclares : Model.Declares td gs)
    (hThreadsWF : CommentThreads.WellFormed td threads)
    (hManagerWF : CommentManager.WellFormed td manager)
    (hVersionTy : version.HasType td (.ind "FileVersion"))
    (hVersion : selection.field? "version" = some version)
    (hThread : selection.field? "thread" = some sel)
    (hRoot : sel.field? "value" = some ref)
    (hOrd : CommentThreads.toThreadsOrdered.Apply td gs [threads, manager] (.list ts))
    (hRootsLen : ts.length = roots.length)
    (hRoots : ∀ p ∈ ts.zip roots, p.1.field? "value" = some p.2)
    (hSplit : ts = pre ++ cur :: next :: post)
    (hCur : cur.field? "value" = some ref)
    (hNext : next.field? "value" = some nextRef)
    (h : CommentThreads.nextThread.Apply td gs [threads, manager, version, selection] v) :
    ∃ w, v = .option (some w) ∧
      w.field? "version" = some version ∧
      w.field? "thread" = some next ∧
      w.field? "comment" = some nextRef := by
  obtain ⟨ts', hOrd', hcases⟩ := CommentThreads.nextThread.apply_inv hDeclares hVersionTy hVersion h
  obtain rfl : ts = ts' := by simpa using hOrd.unique hOrd'
  have hTy := CommentThreads.toThreadsOrdered.value_hasType hDeclares hThreadsWF hManagerWF hOrd
  have hnd : (ts.map (·.field? "value")).Nodup := by
    rw [map_eq_map_of_zip (f := (·.field? "value")) (g := some) hRootsLen hRoots]
    exact (CommentThreads.toThreadsOrdered.rootsNodup hDeclares hThreadsWF hManagerWF hOrd
      hRootsLen hRoots).map some fun _ _ h heq => h (Option.some.inj heq)
  subst hSplit
  rcases hcases with ⟨pre', w, post', t, a, w', hsplit, hpre', hw, hidx, ha, rfl, hver, hthr, hcom⟩ |
    ⟨hall, -⟩
  · -- the search stopped at `cur`, since its root occurs once
    obtain ⟨r, hr, hrTy⟩ := hTy w (by rw [hsplit]; simp)
    have hwRef := hw.eq_true hDeclares.toDeclaresTypes hThread hRoot hr hrTy
    have hpre : ∀ u ∈ pre, ¬u.field? "value" = some ref := by
      intro u hu hu'
      rw [List.map_append] at hnd
      exact (List.nodup_append.mp hnd).2.2 _ (List.mem_map_of_mem hu) _ (by simp [hCur]) hu'
    obtain ⟨rfl, rfl, rfl⟩ := List.eq_of_append_cons_first (P := (·.field? "value" = some ref))
      hsplit hCur hwRef hpre fun u hu hu' => (hpre' u hu).not_false hThread hRoot hu'
    -- and `min (i + 1) (length - 1)` is `i + 1` there
    have hmin : min ((pre.length : Int) + 1)
        (((pre ++ cur :: next :: post).length : Int) - 1) = (pre.length : Int) + 1 := by
      simp; omega
    rw [hmin] at hidx
    obtain rfl : t = next := by
      have : ((pre.length : Int) + 1).toNat = pre.length + 1 := by omega
      simpa [Value.index?, this, List.getElem?_append_right,
        show ¬((pre.length : Int) + 1 < 0) by omega] using hidx.symm
    obtain rfl : a = nextRef := Option.some.inj (ha.symm.trans hNext)
    exact ⟨w', rfl, hver, hthr, hcom⟩
  · exact ((hall cur (by simp)).not_false hThread hRoot hCur).elim

/-- `previousThread` saturates at the first thread: when the selected thread's root is the root of
the first thread in `toThreadsOrdered` order, the answer selects that thread, at its root comment.

Unlike the other three this needs no well-formedness: the search stops at the first thread with the
selected root, and here that is the first thread whatever follows it. -/
theorem CommentThreads.previousThread.saturates {td : TypeDecls} {gs : Globals}
    {threads manager version selection sel ref first v : Value} {rest : List Value}
    (hDeclares : Model.Declares td gs)
    (hVersionTy : version.HasType td (.ind "FileVersion"))
    (hVersion : selection.field? "version" = some version)
    (hThread : selection.field? "thread" = some sel)
    (hRoot : sel.field? "value" = some ref)
    (hOrd : CommentThreads.toThreadsOrdered.Apply td gs [threads, manager] (.list (first :: rest)))
    (hFirst : first.field? "value" = some ref)
    (h : CommentThreads.previousThread.Apply td gs [threads, manager, version, selection] v) :
    ∃ w, v = .option (some w) ∧
      w.field? "version" = some version ∧
      w.field? "thread" = some first ∧
      w.field? "comment" = some ref := by
  obtain ⟨ts', hOrd', hcases⟩ :=
    CommentThreads.previousThread.apply_inv hDeclares hVersionTy hVersion h
  obtain rfl : first :: rest = ts' := by simpa using hOrd.unique hOrd'
  rcases hcases with ⟨pre, w, post, t, a, w', hsplit, hpre, -, hidx, ha, rfl, hver, hthr, hcom⟩ |
    ⟨hall, -⟩
  · -- nothing the `==` rejected comes before `first`, whose root is the selected one
    cases pre with
    | cons u pre =>
      obtain ⟨rfl, -⟩ := List.cons.inj hsplit
      exact ((hpre first List.mem_cons_self).not_false hThread hRoot hFirst).elim
    | nil =>
    obtain rfl : t = first := by simpa [Value.index?] using hidx.symm
    obtain rfl : a = ref := Option.some.inj (ha.symm.trans hFirst)
    exact ⟨w', rfl, hver, hthr, hcom⟩
  · exact ((hall first List.mem_cons_self).not_false hThread hRoot hFirst).elim

/-- `previousThread` steps back one thread: when the selected thread's root is not the first root
in `toThreadsOrdered` order, the answer selects the thread just before it, at its root comment. -/
theorem CommentThreads.previousThread.selectsPrevious {td : TypeDecls} {gs : Globals}
    {threads manager version selection sel ref prev prevRef cur v : Value}
    {ts roots pre post : List Value}
    (hDeclares : Model.Declares td gs)
    (hThreadsWF : CommentThreads.WellFormed td threads)
    (hManagerWF : CommentManager.WellFormed td manager)
    (hVersionTy : version.HasType td (.ind "FileVersion"))
    (hVersion : selection.field? "version" = some version)
    (hThread : selection.field? "thread" = some sel)
    (hRoot : sel.field? "value" = some ref)
    (hOrd : CommentThreads.toThreadsOrdered.Apply td gs [threads, manager] (.list ts))
    (hRootsLen : ts.length = roots.length)
    (hRoots : ∀ p ∈ ts.zip roots, p.1.field? "value" = some p.2)
    (hSplit : ts = pre ++ prev :: cur :: post)
    (hPrev : prev.field? "value" = some prevRef)
    (hCur : cur.field? "value" = some ref)
    (h : CommentThreads.previousThread.Apply td gs [threads, manager, version, selection] v) :
    ∃ w, v = .option (some w) ∧
      w.field? "version" = some version ∧
      w.field? "thread" = some prev ∧
      w.field? "comment" = some prevRef := by
  obtain ⟨ts', hOrd', hcases⟩ :=
    CommentThreads.previousThread.apply_inv hDeclares hVersionTy hVersion h
  obtain rfl : ts = ts' := by simpa using hOrd.unique hOrd'
  have hTy := CommentThreads.toThreadsOrdered.value_hasType hDeclares hThreadsWF hManagerWF hOrd
  have hnd : (ts.map (·.field? "value")).Nodup := by
    rw [map_eq_map_of_zip (f := (·.field? "value")) (g := some) hRootsLen hRoots]
    exact (CommentThreads.toThreadsOrdered.rootsNodup hDeclares hThreadsWF hManagerWF hOrd
      hRootsLen hRoots).map some fun _ _ h heq => h (Option.some.inj heq)
  have hSplit' : ts = (pre ++ [prev]) ++ cur :: post := by rw [hSplit]; simp
  subst hSplit
  rcases hcases with ⟨pre', w, post', t, a, w', hsplit, hpre', hw, hidx, ha, rfl, hver, hthr, hcom⟩ |
    ⟨hall, -⟩
  · -- the search stopped at `cur`, since its root occurs once
    obtain ⟨r, hr, hrTy⟩ := hTy w (by rw [hsplit]; simp)
    have hwRef := hw.eq_true hDeclares.toDeclaresTypes hThread hRoot hr hrTy
    have hpre : ∀ u ∈ pre ++ [prev], ¬u.field? "value" = some ref := by
      intro u hu hu'
      rw [hSplit', List.map_append] at hnd
      exact (List.nodup_append.mp hnd).2.2 _ (List.mem_map_of_mem hu) _ (by simp [hCur]) hu'
    obtain ⟨rfl, rfl, rfl⟩ := List.eq_of_append_cons_first (P := (·.field? "value" = some ref))
      (hSplit'.symm.trans hsplit) hCur hwRef hpre
      fun u hu hu' => (hpre' u hu).not_false hThread hRoot hu'
    -- and the index one back from `cur` is `prev`'s
    have hif : (if (((pre ++ [prev]).length : Nat) : Int) = 0 then (0 : Int)
        else (((pre ++ [prev]).length : Nat) : Int) - 1) = pre.length := by
      simp; omega
    rw [hif] at hidx
    obtain rfl : t = prev := by
      simpa [Value.index?, List.getElem?_append_right] using hidx.symm
    obtain rfl : a = prevRef := Option.some.inj (ha.symm.trans hPrev)
    exact ⟨w', rfl, hver, hthr, hcom⟩
  · exact ((hall cur (by simp)).not_false hThread hRoot hCur).elim

/-! ## Adding a comment: `CommentThreads.addComment`

A reply resolves its parent through `serverCommentIds` and then `commentTreeNodes`.
`CommentThreads.WellFormed.serverIdsRegistered` makes the second lookup succeed whenever the first
does, but the first is about the comment rather than the pool: its parent's server id has to be
registered, which is `hParent` below.  Without it a call can reach an `unreachable` and have no
value, but it still cannot go wrong, which is `CommentThreads.addComment.not_stuck`. -/

/-- A lookup at a key of a key type answers. -/
theorem KeyValues.lookup?_of_keyTy {td : TypeDecls} {kt : Ty} (hK : Value.KeyTy td kt)
    {kvs : KeyValues} (hkeys : ∀ p ∈ kvs, p.1.HasType td kt) {k : Value}
    (hk : k.HasType td kt) : ∃ o, KeyValues.lookup? kvs k = some o := by
  induction kvs with
  | nil => exact ⟨none, rfl⟩
  | cons p kvs ih =>
    obtain ⟨a, w⟩ := p
    obtain ⟨b, hb, -⟩ := hK a k (hkeys (a, w) List.mem_cons_self) hk
    cases b with
    | true => exact ⟨some w, by simp [KeyValues.lookup?, hb]⟩
    | false =>
      obtain ⟨o, ho⟩ := ih fun q hq => hkeys q (List.mem_cons_of_mem _ hq)
      exact ⟨o, by simp [KeyValues.lookup?, hb, ho]⟩

/-- A well-typed map over a key type models its own lookups. -/
theorem KeyValues.Models.ofHasType {td : TypeDecls} {kt vt : Ty} {kvs : KeyValues}
    (hK : Value.KeyTy td kt) (h : (Value.hashmap kvs).HasType td (.hashmap kt vt)) :
    KeyValues.Models td kt vt kvs (fun k => (KeyValues.lookup? kvs k).join) := by
  cases h with
  | hashmap hkeys hvals =>
    refine ⟨hkeys, hvals, fun k hk => ?_⟩
    obtain ⟨o, ho⟩ := KeyValues.lookup?_of_keyTy hK hkeys hk
    simp [ho]

/-- A well-typed `CommentThreads` value is a struct carrying its three maps, each modelling its own
lookups. -/
theorem CommentThreads.hashmapFields {td : TypeDecls} {threads : Value}
    (hd : Model.DeclaresTypes td) (h : threads.HasType td (.struct "CommentThreads")) :
    ∃ fvs nodes sids roots, threads = .struct "CommentThreads" fvs ∧
      threads.field? "commentTreeNodes" = some (.hashmap nodes) ∧
      threads.field? "serverCommentIds" = some (.hashmap sids) ∧
      threads.field? "locationRoots" = some (.hashmap roots) ∧
      KeyValues.Models td (.struct "CommentRef") (.struct "CommentThread") nodes
        (fun k => (KeyValues.lookup? nodes k).join) ∧
      KeyValues.Models td (.struct "ServerId") (.struct "CommentRef") sids
        (fun k => (KeyValues.lookup? sids k).join) ∧
      KeyValues.Models td (.ind "ThreadLocation") (.list (.struct "CommentRef")) roots
        (fun k => (KeyValues.lookup? roots k).join) := by
  obtain ⟨fvs, rfl⟩ := Value.eq_struct_of_hasType h
  obtain ⟨n, hn, hnTy⟩ := Value.hasType_field h hd.commentThreads
    (f := "commentTreeNodes") (t := .hashmap (.struct "CommentRef") (.struct "CommentThread")) rfl
  obtain ⟨s, hs, hsTy⟩ := Value.hasType_field h hd.commentThreads
    (f := "serverCommentIds") (t := .hashmap (.struct "ServerId") (.struct "CommentRef")) rfl
  obtain ⟨r, hr, hrTy⟩ := Value.hasType_field h hd.commentThreads
    (f := "locationRoots") (t := .hashmap (.ind "ThreadLocation") (.list (.struct "CommentRef"))) rfl
  obtain ⟨nodes, rfl⟩ := Value.eq_hashmap_of_hasType hnTy
  obtain ⟨sids, rfl⟩ := Value.eq_hashmap_of_hasType hsTy
  obtain ⟨roots, rfl⟩ := Value.eq_hashmap_of_hasType hrTy
  exact ⟨fvs, nodes, sids, roots, rfl, hn, hs, hr,
    .ofHasType hd.keyTyCommentRef hnTy, .ofHasType hd.keyTyServerId hsTy,
    .ofHasType hd.keyTyThreadLocation hrTy⟩

/-- A `let` whose bound expression has a value is not stuck where its body is not, under that
value. -/
theorem Stuck.not_let_of_yields {td : TypeDecls} {env : Env} {x : String} {e body : Expression}
    {w : Value} (he : Eval.Yields td env e w)
    (hbody : ¬Stuck td ⟨(x, w) :: env.bindings, env.globals⟩ body) :
    ¬Stuck td env (.let_ x e body) :=
  Stuck.not_let (Eval.not_stuck he) fun _ hv => he.unique hv ▸ hbody

/-- A match on an option holding `w` is not stuck where the `some` case is not, under `w`. -/
theorem Stuck.not_optionMatch_of_yields_some {td : TypeDecls} {env : Env}
    {scrut nbody sbody : Expression} {x : String} {w : Value}
    (hscrut : Eval.Yields td env scrut (.option (some w)))
    (hbody : ¬Stuck td ⟨(x, w) :: env.bindings, env.globals⟩ sbody) :
    ¬Stuck td env (.optionMatch scrut nbody x sbody) := by
  rintro hs
  cases hs with
  | optionMatchScrut h => exact Eval.not_stuck hscrut h
  | optionMatchNotOption hev hn => exact hn ⟨_, hscrut.unique hev⟩
  | optionMatchNone hev _ => cases hscrut.unique hev
  | optionMatchSome hev h =>
    cases hscrut.unique hev
    exact hbody h

/-- The model's `let x := match o with | none => unreachable | some(y) => y; body`: not stuck where
the body is not under whatever `o` holds.  An empty `o` reaches the `unreachable`, which is not
stuck, and leaves the body unevaluated. -/
theorem Stuck.not_let_optionMatch_unreachable {td : TypeDecls} {env : Env}
    {x y why : String} {t : Ty} {scrut body : Expression} {o : Option Value}
    (hscrut : Eval.Yields td env scrut (.option o))
    (hbody : ∀ w, o = some w → ¬Stuck td ⟨(x, w) :: env.bindings, env.globals⟩ body) :
    ¬Stuck td env (.let_ x (.optionMatch scrut (.unreachable t why) y (.varRef y)) body) := by
  refine Stuck.not_let (Stuck.not_optionMatch_unreachable (Eval.not_stuck hscrut)
    (fun v hv => ⟨_, hscrut.unique hv⟩) fun w _ => Stuck.not_varRef (v := w) (by simp [lgtm_env]))
    ?_
  intro v hv
  obtain ⟨w, hs, hb⟩ := Eval.optionMatch_unreachable_inv hv
  have hv' : v = w := by simpa [lgtm_env] using (Eval.varRef_inv hb).symm
  subst hv'
  cases hscrut.unique hs
  exact hbody v rfl

/-- `addComment` never goes wrong on a well-formed pool and a comment with a server id, whether or
not its parent is registered.

`hThreadsWF` gives the three maps their types, which is what makes every get and put on them
answer; `hComment` gives the fields the body reads; `hBackendId` rules out the first `unreachable`,
which is what gives the root branch a value.  The reply branch's two `unreachable`s are not ruled
out — nothing here says the parent is registered — and reaching one is not being stuck. -/
theorem CommentThreads.addComment.not_stuck {td : TypeDecls} {gs : Globals}
    {threads comment sid : Value}
    (hDeclares : Model.Declares td gs)
    (hThreadsWF : CommentThreads.WellFormed td threads)
    (hComment : comment.HasType td (.struct "Comment"))
    (hBackendId : comment.field? "backendId" = some (.option (some sid))) :
    ¬Stuck td (CommentThreads.addComment.callEnv gs [threads, comment])
      CommentThreads.addComment.body := by
  have hd := hDeclares.toDeclaresTypes
  obtain ⟨fvs, nodes, sids, roots, rfl, hnF, hsF, hrF, hnodes, hsids, hroots⟩ :=
    CommentThreads.hashmapFields hd hThreadsWF.hasType
  obtain ⟨ref, hrefF, hrefTy⟩ := Comment.hasType_ref hd hComment
  obtain ⟨locv, hlocF, hlocvTy⟩ := Comment.hasType_location hd hComment
  obtain ⟨loc, -, hlocTy, hlocApply⟩ := CommentLocation.asThreadLocation.apply_exists hDeclares hlocvTy
  have hsidTy := Comment.hasType_backendId hd hComment hBackendId
  have hnodeTy := nodeValue_hasType (children := []) hd hrefTy (by simp)
  obtain ⟨nodes1, _, herase1, hnodes1, -, -⟩ := hnodes.put hd.keyTyCommentRef hrefTy hnodeTy
  obtain ⟨sids1, -, herases, -⟩ := hsids.put hd.keyTyServerId hsidTy hrefTy
  show ¬Stuck td _ (.let_ _ _ _)
  -- the four `let`s before the match on `parent` all have values
  refine Stuck.not_let_of_yields
    (.structNew (.cons "value" (.structGet (.varRef (by yields_lookup)) hrefF)
      (.cons "children" .lnil .nil))) ?_
  refine Stuck.not_let_of_yields
    (.hashmapPut (.structGet (.varRef (by yields_lookup)) hnF)
      (.structGet (.varRef (by yields_lookup)) hrefF) (.varRef (by yields_lookup)) herase1) ?_
  refine Stuck.not_let_of_yields
    (.app_global (by yields_lookup using hDeclares.asThreadLocation) (by yields_lookup)
      (.cons (.structGet (.varRef (by yields_lookup)) hlocF) .nil) (by exact hlocApply)) ?_
  refine Stuck.not_let_of_yields
    (.optionMatch_some (.structGet (.varRef (by yields_lookup)) hBackendId)
      (.varRef (by yields_lookup))) ?_
  obtain ⟨rootsE, hrerase, -⟩ := KeyValues.erase?_of_keyTy hd.keyTyThreadLocation hroots.keys hlocTy
  rcases Comment.parent_cases hd hComment with hparentF | ⟨pid, hparentF⟩
  · -- a root comment: no `unreachable` is left, so the branch has a value
    cases hfr : (KeyValues.lookup? roots loc).join with
    | none =>
      exact Eval.not_stuck (Eval.Yields.optionMatch_none
        (.structGet (.varRef (by yields_lookup)) hparentF)
        (.let_ (.optionMatch_none
            (.hashmapGet (.structGet (.varRef (by yields_lookup)) hrF) (.varRef (by yields_lookup))
              (by rw [hroots.lookup loc hlocTy, hfr]))
            (.hashmapPut (.structGet (.varRef (by yields_lookup)) hrF) (.varRef (by yields_lookup))
              (.lcons (.structGet (.varRef (by yields_lookup)) hrefF) .lnil) hrerase))
          (.structUpdate (.varRef (by yields_lookup))
            (.cons "commentTreeNodes" (.varRef (by yields_lookup))
              (.cons "serverCommentIds"
                (.hashmapPut (.structGet (.varRef (by yields_lookup)) hsF)
                  (.varRef (by yields_lookup)) (.structGet (.varRef (by yields_lookup)) hrefF)
                  herases)
                (.cons "locationRoots" (.varRef (by yields_lookup)) .nil))))))
    | some w =>
      obtain ⟨refs, rfl, -⟩ := Value.eq_list_of_hasType (hroots.valueHasType hlocTy hfr)
      exact Eval.not_stuck (Eval.Yields.optionMatch_none
        (.structGet (.varRef (by yields_lookup)) hparentF)
        (.let_ (.optionMatch_some
            (.hashmapGet (.structGet (.varRef (by yields_lookup)) hrF) (.varRef (by yields_lookup))
              (by rw [hroots.lookup loc hlocTy, hfr]))
            (.hashmapPut (.structGet (.varRef (by yields_lookup)) hrF) (.varRef (by yields_lookup))
              (.lcons (.structGet (.varRef (by yields_lookup)) hrefF) (.varRef (by yields_lookup)))
              hrerase))
          (.structUpdate (.varRef (by yields_lookup))
            (.cons "commentTreeNodes" (.varRef (by yields_lookup))
              (.cons "serverCommentIds"
                (.hashmapPut (.structGet (.varRef (by yields_lookup)) hsF)
                  (.varRef (by yields_lookup)) (.structGet (.varRef (by yields_lookup)) hrefF)
                  herases)
                (.cons "locationRoots" (.varRef (by yields_lookup)) .nil))))))
  · -- a reply: either a lookup misses and an `unreachable` is reached, or the branch has a value
    have hpidTy := Comment.hasType_parent hd hComment hparentF
    refine Stuck.not_optionMatch_of_yields_some
      (.structGet (.varRef (by yields_lookup)) hparentF) ?_
    obtain ⟨o1, ho1⟩ := KeyValues.lookup?_of_keyTy hd.keyTyServerId hsids.keys hpidTy
    refine Stuck.not_let_optionMatch_unreachable
      (.hashmapGet (.structGet (.varRef (by yields_lookup)) hsF) (.varRef (by yields_lookup)) ho1)
      fun pref hpref => ?_
    have hprefTy : pref.HasType td (.struct "CommentRef") :=
      hsids.valueHasType hpidTy (by simp [ho1, hpref])
    obtain ⟨o2, ho2⟩ := KeyValues.lookup?_of_keyTy hd.keyTyCommentRef hnodes.keys hprefTy
    refine Stuck.not_let_optionMatch_unreachable
      (.hashmapGet (.structGet (.varRef (by yields_lookup)) hnF) (.varRef (by yields_lookup)) ho2)
      fun pnode hpnode => ?_
    have hpnodeTy : pnode.HasType td (.struct "CommentThread") :=
      hnodes.valueHasType hprefTy (by simp [ho2, hpnode])
    obtain ⟨pv, hpv, -⟩ := Value.hasType_field hpnodeTy hd.commentThread
      (f := "value") (t := .struct "CommentRef") rfl
    obtain ⟨chv, hch, hchTy⟩ := Value.hasType_field hpnodeTy hd.commentThread
      (f := "children") (t := .list (.struct "CommentRef")) rfl
    obtain ⟨chs, rfl, -⟩ := Value.eq_list_of_hasType hchTy
    obtain ⟨nodes2, herase2, -⟩ := KeyValues.erase?_of_keyTy hd.keyTyCommentRef hnodes1.keys hprefTy
    exact Eval.not_stuck (Eval.Yields.let_
      (.structNew (.cons "value" (.structGet (.varRef (by yields_lookup)) hpv)
        (.cons "children" (.lcons (.structGet (.varRef (by yields_lookup)) hrefF)
          (.structGet (.varRef (by yields_lookup)) hch)) .nil)))
      (.structUpdate (.varRef (by yields_lookup))
        (.cons "commentTreeNodes"
          (.hashmapPut (.varRef (by yields_lookup)) (.varRef (by yields_lookup))
            (.varRef (by yields_lookup)) herase2)
          (.cons "serverCommentIds"
            (.hashmapPut (.structGet (.varRef (by yields_lookup)) hsF)
              (.varRef (by yields_lookup)) (.structGet (.varRef (by yields_lookup)) hrefF) herases)
            (.cons "locationRoots" (.structGet (.varRef (by yields_lookup)) hrF) .nil)))))

/-- A node is read out of a pool exactly where its map models one. -/
theorem CommentThreads.node?_iff_models {td : TypeDecls} {threads : Value} {nodes : KeyValues}
    {fn : Value → Option Value} (hd : Model.DeclaresTypes td)
    (hF : threads.field? "commentTreeNodes" = some (.hashmap nodes))
    (hn : KeyValues.Models td (.struct "CommentRef") (.struct "CommentThread") nodes fn)
    (r n : Value) :
    CommentThreads.node? threads r = some n ↔ r.HasType td (.struct "CommentRef") ∧ fn r = some n := by
  simp only [CommentThreads.node?, Value.lookupField?, hF]
  constructor
  · intro h
    have hl : KeyValues.lookup? nodes r = some (some n) := by
      simpa [Option.join_eq_some_iff] using h
    have hr := KeyValues.keyHasType_of_lookup? (CommentRef.eq_of_beq? hd) hn.keys hl
    rw [hn.lookup r hr] at hl
    exact ⟨hr, Option.some.inj hl⟩
  · rintro ⟨hr, hf⟩
    rw [hn.lookup r hr, hf]
    rfl

/-- And a server id's ref out of its map. -/
theorem CommentThreads.serverRef?_iff_models {td : TypeDecls} {threads : Value} {sids : KeyValues}
    {fs : Value → Option Value} (hd : Model.DeclaresTypes td)
    (hF : threads.field? "serverCommentIds" = some (.hashmap sids))
    (hs : KeyValues.Models td (.struct "ServerId") (.struct "CommentRef") sids fs)
    (s r : Value) :
    CommentThreads.serverRef? threads s = some r ↔ s.HasType td (.struct "ServerId") ∧ fs s = some r := by
  simp only [CommentThreads.serverRef?, Value.lookupField?, hF]
  constructor
  · intro h
    have hl : KeyValues.lookup? sids s = some (some r) := by
      simpa [Option.join_eq_some_iff] using h
    have hsTy := KeyValues.keyHasType_of_lookup? (ServerId.eq_of_beq? hd) hs.keys hl
    rw [hs.lookup s hsTy] at hl
    exact ⟨hsTy, Option.some.inj hl⟩
  · rintro ⟨hsTy, hf⟩
    rw [hs.lookup s hsTy, hf]
    rfl

/-- Putting a fresh ref on the front of the bucket a lookup found keeps the roots duplicate-free. -/
theorem KeyValues.listItems_put_cons_nodup {roots rootsE : KeyValues} {loc ref : Value}
    {existing : List Value} (herase : KeyValues.erase? roots loc = some rootsE)
    (hex : existing = [] ∨ KeyValues.lookup? roots loc = some (some (.list existing)))
    (hnd : (KeyValues.listItems roots).Nodup) (hfresh : ref ∉ KeyValues.listItems roots) :
    (KeyValues.listItems ((loc, .list (ref :: existing)) :: rootsE)).Nodup := by
  obtain ⟨dropped, hperm, -, hkeep⟩ := KeyValues.erase?_perm herase
  have hpermI : List.Perm (KeyValues.listItems roots)
      (KeyValues.listItems rootsE ++ KeyValues.listItems dropped) := by
    unfold KeyValues.listItems
    rw [← List.flatMap_append]
    exact (hperm.flatMap_right _).symm
  -- what is kept, with the bucket found, is a sublist of the old items up to order
  have hsub : List.Sublist (KeyValues.listItems rootsE ++ existing)
      (KeyValues.listItems rootsE ++ KeyValues.listItems dropped) := by
    rcases hex with rfl | hl
    · simp
    · obtain ⟨k', hmem, hb⟩ := KeyValues.beq_of_lookup? hl
      have hmem' := hperm.symm.mem_iff.mp hmem
      rcases List.mem_append.mp hmem' with h | h
      · cases (hkeep _ h).symm.trans hb
      · obtain ⟨d1, d2, rfl⟩ := List.append_of_mem h
        refine List.Sublist.append (List.Sublist.refl _) ?_
        simp only [KeyValues.listItems, List.flatMap_append, List.flatMap_cons]
        exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
  have hnd' := (hsub.nodup (hpermI.nodup hnd))
  have hfresh' : ref ∉ KeyValues.listItems rootsE ++ existing := fun h =>
    hfresh (hpermI.symm.mem_iff.mp (hsub.subset h))
  simp only [KeyValues.listItems, List.flatMap_cons]
  refine List.nodup_cons.mpr ⟨fun h => hfresh' ?_, ?_⟩
  · exact List.perm_append_comm.mem_iff.mp h
  · exact (List.perm_append_comm.nodup_iff).mp hnd'

/-- A pool that gains only a childless node at a fresh `ref`, with `ref` added as a child of at most
the node at `pref?`, is well formed if the old one was. -/
theorem CommentThreads.WellFormed.extend {td : TypeDecls} {T T' ref : Value} {pref? : Option Value}
    (hWF : CommentThreads.WellFormed td T)
    (hTy : T'.HasType td (.struct "CommentThreads"))
    (hFresh : CommentThreads.node? T ref = none)
    (hLeaf : CommentThreads.node? T' ref = some (nodeValue ref []))
    (hOld : ∀ r n, CommentThreads.node? T r = some n → ∃ n', CommentThreads.node? T' r = some n')
    (hNew : ∀ r n', CommentThreads.node? T' r = some n' → r ≠ ref →
      ∃ n chs, CommentThreads.node? T r = some n ∧ n'.field? "value" = n.field? "value" ∧
        n.field? "children" = some (.list chs) ∧
        (n'.field? "children" = some (.list chs) ∨
          (pref? = some r ∧ n'.field? "children" = some (.list (ref :: chs)))))
    (hRoots : ∀ kvs, T'.field? "locationRoots" = some (.hashmap kvs) →
      (KeyValues.listItems kvs).Nodup)
    (hSids : ∀ s r, CommentThreads.serverRef? T' s = some r →
      r = ref ∨ CommentThreads.serverRef? T s = some r) :
    CommentThreads.WellFormed td T' := by
  have hLeafV : (nodeValue ref []).field? "value" = some ref := by
    simp [nodeValue, Value.field?, List.lookup]
  have hLeafC : (nodeValue ref []).field? "children" = some (.list []) := by
    simp [nodeValue, Value.field?, List.lookup]
  -- a child of a node of the new pool is an old child of the old node, or `ref` under `pref?`
  have hmem : ∀ r n' chs' c, CommentThreads.node? T' r = some n' →
      n'.field? "children" = some (.list chs') → c ∈ chs' →
      ∃ n chs, CommentThreads.node? T r = some n ∧ n.field? "children" = some (.list chs) ∧
        (c ∈ chs ∨ (pref? = some r ∧ c = ref)) := by
    intro r n' chs' c hn' hch hc
    by_cases hr : r = ref
    · subst hr
      rw [hLeaf] at hn'
      cases hn'
      rw [hLeafC] at hch
      cases hch
      cases hc
    · obtain ⟨n, chs, hn, -, hchs, hor⟩ := hNew r n' hn' hr
      refine ⟨n, chs, hn, hchs, ?_⟩
      rcases hor with h | ⟨hp, h⟩
      · rw [hch] at h
        cases h
        exact .inl hc
      · rw [hch] at h
        cases h
        rcases List.mem_cons.mp hc with rfl | hc
        · exact .inr ⟨hp, rfl⟩
        · exact .inl hc
  have hRootKey : ∀ r n', CommentThreads.node? T' r = some n' → n'.field? "value" = some r := by
    intro r n' hn'
    by_cases hr : r = ref
    · subst hr
      rw [hLeaf] at hn'
      cases hn'
      exact hLeafV
    · obtain ⟨n, _, hn, hv, -⟩ := hNew r n' hn' hr
      rw [hv]
      exact hWF.rootMatchesKey r n hn
  -- an old child is never `ref`, which has no old node
  have hOldChild : ∀ r n chs, CommentThreads.node? T r = some n →
      n.field? "children" = some (.list chs) → ref ∉ chs := by
    intro r n chs hn hchs hc
    obtain ⟨m, hm⟩ := hWF.childrenRegistered r n chs ref hn hchs hc
    rw [hFresh] at hm
    cases hm
  have hLeafAcc : Acc (CommentThreads.ChildEdge T') (nodeValue ref []) := by
    constructor
    rintro y ⟨pr, chs, cr, hpr, hch, hcr, -⟩
    rw [hLeafC] at hch
    cases hch
    cases hcr
  have hAcc : ∀ n, Acc (CommentThreads.ChildEdge T) n → ∀ r n', CommentThreads.node? T r = some n →
      CommentThreads.node? T' r = some n' → Acc (CommentThreads.ChildEdge T') n' := by
    intro n hacc
    induction hacc with
    | intro n _ ih =>
      intro r n' hn hn'
      constructor
      rintro y ⟨pr, chs', cr, hpr, hch, hcr, hy⟩
      obtain rfl : pr = r := by
        have h1 := hRootKey pr n' hpr
        rw [hRootKey r n' hn'] at h1
        exact (Option.some.inj h1).symm
      obtain ⟨n0, chs, hn0, hchs, hc | ⟨-, rfl⟩⟩ := hmem pr n' chs' cr hpr hch hcr
      · rw [hn] at hn0
        cases hn0
        obtain ⟨m, hm⟩ := hWF.childrenRegistered pr n chs cr hn hchs hc
        exact ih m ⟨pr, chs, cr, hn, hchs, hc, hm⟩ cr y hm hy
      · rw [hLeaf] at hy
        cases hy
        exact hLeafAcc
  refine ⟨hTy, hRootKey, fun r n' chs' c hn' hch hc => ?_, ⟨fun x => Acc.intro x fun y hy => ?_⟩,
    fun r n' chs' hn' hch => ?_, ?_, hRoots, fun s r hs => ?_⟩
  · -- childrenRegistered
    obtain ⟨n, chs, hn, hchs, hc | ⟨-, rfl⟩⟩ := hmem r n' chs' c hn' hch hc
    · obtain ⟨m, hm⟩ := hWF.childrenRegistered r n chs c hn hchs hc
      exact hOld c m hm
    · exact ⟨_, hLeaf⟩
  · -- childEdgeWf
    obtain ⟨pr, chs', cr, hpr, hch, hcr, hy'⟩ := hy
    by_cases hr : pr = ref
    · subst hr
      rw [hLeaf] at hpr
      cases hpr
      rw [hLeafC] at hch
      cases hch
      cases hcr
    · obtain ⟨n, -, hn, -⟩ := hNew pr x hpr hr
      exact (hAcc n (hWF.childEdgeWf.apply n) pr x hn hpr).inv ⟨pr, chs', cr, hpr, hch, hcr, hy'⟩
  · -- childrenNodup
    by_cases hr : r = ref
    · subst hr
      rw [hLeaf] at hn'
      cases hn'
      rw [hLeafC] at hch
      cases hch
      exact List.nodup_nil
    · obtain ⟨n, chs, hn, -, hchs, hor⟩ := hNew r n' hn' hr
      have hnd := hWF.childrenNodup r n chs hn hchs
      rcases hor with h | ⟨-, h⟩
      · rw [hch] at h
        cases h
        exact hnd
      · rw [hch] at h
        cases h
        exact List.nodup_cons.mpr ⟨hOldChild r n chs hn hchs, hnd⟩
  · -- uniqueParent
    intro r₁ n₁ chs₁ r₂ n₂ chs₂ c h₁ hch₁ hc₁ h₂ hch₂ hc₂
    obtain ⟨m₁, os₁, hm₁, hos₁, ho₁⟩ := hmem _ _ _ _ h₁ hch₁ hc₁
    obtain ⟨m₂, os₂, hm₂, hos₂, ho₂⟩ := hmem _ _ _ _ h₂ hch₂ hc₂
    rcases ho₁ with ho₁ | ⟨hp₁, rfl⟩ <;> rcases ho₂ with ho₂ | ⟨hp₂, hc⟩
    · exact hWF.uniqueParent r₁ m₁ os₁ r₂ m₂ os₂ c hm₁ hos₁ ho₁ hm₂ hos₂ ho₂
    · exact absurd (hc ▸ ho₁) (hOldChild _ _ _ hm₁ hos₁)
    · exact absurd ho₂ (hOldChild _ _ _ hm₂ hos₂)
    · exact Option.some.inj (hp₁.symm.trans hp₂)
  · -- serverIdsRegistered
    rcases hSids s r hs with rfl | hs
    · exact ⟨_, hLeaf⟩
    · obtain ⟨n, hn⟩ := hWF.serverIdsRegistered s r hs
      exact hOld r n hn

/-- `comment` is new to `threads`: its ref has no node and is no thread root. -/
def CommentThreads.Fresh (threads comment : Value) : Prop :=
  ∀ ref, comment.field? "ref" = some ref → CommentThreads.node? threads ref = none ∧
    ∀ kvs, threads.field? "locationRoots" = some (.hashmap kvs) → ref ∉ KeyValues.listItems kvs

/-- What adding the comment with ref `ref` to `threads` did to its nodes and roots, giving `v`: `ref`
has a node, every old node is still there, and every node and root is `ref` or was there before. -/
def CommentThreads.Extends (threads ref v : Value) : Prop :=
  (∃ n, CommentThreads.node? v ref = some n) ∧
  (∀ r n, CommentThreads.node? threads r = some n → ∃ n', CommentThreads.node? v r = some n') ∧
  (∀ r n, CommentThreads.node? v r = some n →
    r = ref ∨ ∃ n0, CommentThreads.node? threads r = some n0) ∧
  (∀ kvs, v.field? "locationRoots" = some (.hashmap kvs) → ∀ r ∈ KeyValues.listItems kvs,
    r = ref ∨ ∃ kvs0, threads.field? "locationRoots" = some (.hashmap kvs0) ∧
      r ∈ KeyValues.listItems kvs0)

/-- A call to `addComment` has a value: a well-formed pool, a comment with a server id, and — for a
reply — a parent whose server id the pool has registered.  The value extends the pool, and is a
well-formed pool when the comment is new to it.

`hBackendId` rules out the first `unreachable`, `hParent` the second, and
`hThreadsWF.serverIdsRegistered` the third. -/
theorem CommentThreads.addComment.apply_wellFormed {td : TypeDecls} {gs : Globals}
    {threads comment sid : Value}
    (hDeclares : Model.Declares td gs)
    (hThreadsWF : CommentThreads.WellFormed td threads)
    (hComment : comment.HasType td (.struct "Comment"))
    (hBackendId : comment.field? "backendId" = some (.option (some sid)))
    (hParent : ∀ pid, comment.field? "parent" = some (.option (some pid)) →
      ∃ ref, CommentThreads.serverRef? threads pid = some ref) :
    ∃ v, CommentThreads.addComment.Apply td gs [threads, comment] v ∧
      (∀ ref, comment.field? "ref" = some ref → CommentThreads.Extends threads ref v) ∧
      (CommentThreads.Fresh threads comment → CommentThreads.WellFormed td v) := by
  have hd := hDeclares.toDeclaresTypes
  have hargs : ArgsHaveType td CommentThreads.addComment.parameters [threads, comment] :=
    .cons "commentThreads" hThreadsWF.hasType (.cons "comment" hComment .nil)
  obtain ⟨fvs, nodes, sids, roots, rfl, hnF, hsF, hrF, hnodes, hsids, hroots⟩ :=
    CommentThreads.hashmapFields hd hThreadsWF.hasType
  obtain ⟨ref, hrefF, hrefTy⟩ := Comment.hasType_ref hd hComment
  obtain ⟨locv, hlocF, hlocvTy⟩ := Comment.hasType_location hd hComment
  obtain ⟨loc, -, hlocTy, hlocApply⟩ := CommentLocation.asThreadLocation.apply_exists hDeclares hlocvTy
  have hsidTy := Comment.hasType_backendId hd hComment hBackendId
  have hnodeTy := nodeValue_hasType (children := []) hd hrefTy (by simp)
  obtain ⟨nodes1, fn1, herase1, hnodes1, hfn1ref, hfn1⟩ :=
    hnodes.put hd.keyTyCommentRef hrefTy hnodeTy
  obtain ⟨sids1, fs1, herases, hsids1, hfs1sid, hfs1⟩ := hsids.put hd.keyTyServerId hsidTy hrefTy
  obtain ⟨rootsE, hrerase, hrmem, -⟩ :=
    KeyValues.erase?_of_keyTy hd.keyTyThreadLocation hroots.keys hlocTy
  -- the pool the body builds, read off its three maps
  have hnL : fvs.lookup "commentTreeNodes" = some (.hashmap nodes) := hnF
  have hsL : fvs.lookup "serverCommentIds" = some (.hashmap sids) := hsF
  have hrL : fvs.lookup "locationRoots" = some (.hashmap roots) := hrF
  have hTyOf : ∀ N S R,
      (Value.hashmap N).HasType td (.hashmap (.struct "CommentRef") (.struct "CommentThread")) →
      (Value.hashmap S).HasType td (.hashmap (.struct "ServerId") (.struct "CommentRef")) →
      (Value.hashmap R).HasType td (.hashmap (.ind "ThreadLocation") (.list (.struct "CommentRef"))) →
      (Value.struct "CommentThreads" (FieldValues.update fvs [("commentTreeNodes", .hashmap N),
        ("serverCommentIds", .hashmap S), ("locationRoots", .hashmap R)])).HasType td
        (.struct "CommentThreads") := by
    intro N S R hN hS hR
    refine Value.hasType_struct_update hd.commentThreads hThreadsWF.hasType fun f t w hft hw => ?_
    by_cases h1 : f = "commentTreeNodes"
    · subst h1
      simp [List.lookup] at hw
      subst hw
      simp [CommentThreads] at hft
      subst hft
      exact hN
    by_cases h2 : f = "serverCommentIds"
    · subst h2
      simp [List.lookup] at hw
      subst hw
      simp [CommentThreads, List.lookup] at hft
      subst hft
      exact hS
    by_cases h3 : f = "locationRoots"
    · subst h3
      simp [List.lookup] at hw
      subst hw
      simp [CommentThreads, List.lookup] at hft
      subst hft
      exact hR
    have h1' : (f == "commentTreeNodes") = false := by simpa using h1
    have h2' : (f == "serverCommentIds") = false := by simpa using h2
    have h3' : (f == "locationRoots") = false := by simpa using h3
    simp [List.lookup, h1', h2', h3'] at hw
  have hOldNode := CommentThreads.node?_iff_models hd hnF hnodes
  have hOldSid := CommentThreads.serverRef?_iff_models hd hsF hsids
  have hFieldsOf : ∀ N S R, (Value.struct "CommentThreads" (FieldValues.update fvs
      [("commentTreeNodes", .hashmap N), ("serverCommentIds", .hashmap S),
        ("locationRoots", .hashmap R)])).field? "commentTreeNodes" = some (.hashmap N) ∧
      (Value.struct "CommentThreads" (FieldValues.update fvs
      [("commentTreeNodes", .hashmap N), ("serverCommentIds", .hashmap S),
        ("locationRoots", .hashmap R)])).field? "serverCommentIds" = some (.hashmap S) ∧
      (Value.struct "CommentThreads" (FieldValues.update fvs
      [("commentTreeNodes", .hashmap N), ("serverCommentIds", .hashmap S),
        ("locationRoots", .hashmap R)])).field? "locationRoots" = some (.hashmap R) := by
    intro N S R
    simp [Value.field?, List.lookup, hnL, hsL, hrL]
  -- the new server ids resolve to the comment's ref or as they did
  have hSidsOf : ∀ T', T'.field? "serverCommentIds" = some (.hashmap ((sid, ref) :: sids1)) →
      ∀ s r, CommentThreads.serverRef? T' s = some r →
        r = ref ∨ CommentThreads.serverRef? (.struct "CommentThreads" fvs) s = some r := by
    intro T' hF s r h
    obtain ⟨hsTy, hf⟩ := (CommentThreads.serverRef?_iff_models hd hF hsids1 s r).mp h
    by_cases hs : s = sid
    · subst hs
      exact .inl (Option.some.inj (hf.symm.trans hfs1sid))
    · exact .inr ((hOldSid s r).mpr ⟨hsTy, (hfs1 s hs) ▸ hf⟩)
  -- an old node's children, as a list
  have hChildren : ∀ r n, (KeyValues.lookup? nodes r).join = some n → r.HasType td (.struct "CommentRef") →
      ∃ chs, n.field? "children" = some (.list chs) := by
    intro r n hn hr
    obtain ⟨chv, hch, hchTy⟩ := Value.hasType_field (hnodes.valueHasType hr hn) hd.commentThread
      (f := "children") (t := .list (.struct "CommentRef")) rfl
    obtain ⟨chs, rfl, -⟩ := Value.eq_list_of_hasType hchTy
    exact ⟨chs, hch⟩
  rcases Comment.parent_cases hd hComment with hparentF | ⟨pid, hparentF⟩
  · -- a root comment: its ref goes on the front of the bucket at its location
    obtain ⟨existing, hold⟩ : ∃ existing, (existing = [] ∧
        (KeyValues.lookup? roots loc).join = none) ∨
        (KeyValues.lookup? roots loc).join = some (.list existing) := by
      cases hfr : (KeyValues.lookup? roots loc).join with
      | none => exact ⟨[], .inl ⟨rfl, rfl⟩⟩
      | some w =>
        obtain ⟨refs, rfl, -⟩ := Value.eq_list_of_hasType (hroots.valueHasType hlocTy hfr)
        exact ⟨refs, .inr rfl⟩
    refine ⟨.struct "CommentThreads" (FieldValues.update fvs
      [("commentTreeNodes", .hashmap ((ref, nodeValue ref []) :: nodes1)),
        ("serverCommentIds", .hashmap ((sid, ref) :: sids1)),
        ("locationRoots", .hashmap ((loc, .list (ref :: existing)) :: rootsE))]),
      .EApply _ hargs ?_, fun ref' hr' => ?_, fun hFresh => ?_⟩
    show Eval.Yields td _ (.let_ _ _ _) _
    refine .let_ (.structNew (.cons "value" (.structGet (.varRef (by yields_lookup)) hrefF)
      (.cons "children" .lnil .nil))) ?_
    refine .let_ (.hashmapPut (.structGet (.varRef (by yields_lookup)) hnF)
      (.structGet (.varRef (by yields_lookup)) hrefF) (.varRef (by yields_lookup)) herase1) ?_
    refine .let_ (.app_global (by yields_lookup using hDeclares.asThreadLocation) (by yields_lookup)
      (.cons (.structGet (.varRef (by yields_lookup)) hlocF) .nil) (by exact hlocApply)) ?_
    refine .let_ (.optionMatch_some (.structGet (.varRef (by yields_lookup)) hBackendId)
      (.varRef (by yields_lookup))) ?_
    refine Eval.Yields.optionMatch_none (.structGet (.varRef (by yields_lookup)) hparentF) ?_
    refine .let_ (w := .hashmap ((loc, .list (ref :: existing)) :: rootsE)) ?_ ?_
    · rcases hold with ⟨rfl, hfr⟩ | hfr
      · exact .optionMatch_none
          (.hashmapGet (.structGet (.varRef (by yields_lookup)) hrF) (.varRef (by yields_lookup))
            (by rw [hroots.lookup loc hlocTy, hfr]))
          (.hashmapPut (.structGet (.varRef (by yields_lookup)) hrF) (.varRef (by yields_lookup))
            (.lcons (.structGet (.varRef (by yields_lookup)) hrefF) .lnil) hrerase)
      · exact .optionMatch_some
          (.hashmapGet (.structGet (.varRef (by yields_lookup)) hrF) (.varRef (by yields_lookup))
            (by rw [hroots.lookup loc hlocTy, hfr]))
          (.hashmapPut (.structGet (.varRef (by yields_lookup)) hrF) (.varRef (by yields_lookup))
            (.lcons (.structGet (.varRef (by yields_lookup)) hrefF) (.varRef (by yields_lookup)))
            hrerase)
    · exact .structUpdate (.varRef (by yields_lookup))
        (.cons "commentTreeNodes" (.varRef (by yields_lookup))
          (.cons "serverCommentIds"
            (.hashmapPut (.structGet (.varRef (by yields_lookup)) hsF)
              (.varRef (by yields_lookup)) (.structGet (.varRef (by yields_lookup)) hrefF) herases)
            (.cons "locationRoots" (.varRef (by yields_lookup)) .nil)))
    · -- the new root extends the pool
      obtain rfl : ref = ref' := Option.some.inj (hrefF.symm.trans hr')
      obtain ⟨hNF, -, hRF⟩ := hFieldsOf ((ref, nodeValue ref []) :: nodes1)
        ((sid, ref) :: sids1) ((loc, .list (ref :: existing)) :: rootsE)
      have hNewNode := CommentThreads.node?_iff_models hd hNF hnodes1
      refine ⟨⟨_, (hNewNode _ _).mpr ⟨hrefTy, hfn1ref⟩⟩, fun r n h => ?_, fun r n h => ?_,
        fun kvs hk r hr => ?_⟩
      · obtain ⟨hrT, hf0⟩ := (hOldNode r n).mp h
        by_cases hne : r = ref
        · subst hne
          exact ⟨_, (hNewNode _ _).mpr ⟨hrefTy, hfn1ref⟩⟩
        · exact ⟨n, (hNewNode r n).mpr ⟨hrT, (hfn1 r hne).trans hf0⟩⟩
      · obtain ⟨hrT, hf1⟩ := (hNewNode r n).mp h
        by_cases hne : r = ref
        · exact .inl hne
        · exact .inr ⟨n, (hOldNode r n).mpr ⟨hrT, (hfn1 r hne).symm.trans hf1⟩⟩
      · rw [hRF] at hk
        cases hk
        simp only [KeyValues.listItems, List.flatMap_cons, List.mem_append, List.mem_cons] at hr
        refine hr.elim (fun h => h.elim .inl fun h => .inr ⟨roots, hrF, ?_⟩)
          fun h => .inr ⟨roots, hrF, ?_⟩
        · rcases hold with ⟨rfl, -⟩ | hfr
          · simp at h
          · have hl : KeyValues.lookup? roots loc = some (some (.list existing)) := by
              simpa [Option.join_eq_some_iff] using hfr
            obtain ⟨k', hmem⟩ := KeyValues.mem_of_lookup? hl
            exact List.mem_flatMap.mpr ⟨_, hmem, by simpa using h⟩
        · obtain ⟨p, hp, hrp⟩ := List.mem_flatMap.mp h
          exact List.mem_flatMap.mpr ⟨p, hrmem p hp, hrp⟩
    · -- a new root: a childless node, a server id, and the ref on the front of its bucket
      obtain ⟨hfresh, hrfresh⟩ := hFresh ref hrefF
      obtain ⟨hNF, hSF, hRF⟩ := hFieldsOf ((ref, nodeValue ref []) :: nodes1)
        ((sid, ref) :: sids1) ((loc, .list (ref :: existing)) :: rootsE)
      have hNewNode := CommentThreads.node?_iff_models hd hNF hnodes1
      have hexTy : ∀ w ∈ existing, w.HasType td (.struct "CommentRef") := by
        rcases hold with ⟨rfl, -⟩ | hfr
        · simp
        · obtain ⟨vs, hvs, hall⟩ := Value.eq_list_of_hasType (hroots.valueHasType hlocTy hfr)
          cases hvs
          exact hall
      have hrootsTy : (Value.hashmap ((loc, .list (ref :: existing)) :: rootsE)).HasType td
          (.hashmap (.ind "ThreadLocation") (.list (.struct "CommentRef"))) := by
        refine .hashmap (fun p hp => ?_) (fun p hp => ?_)
        · rcases List.mem_cons.mp hp with rfl | hp
          · exact hlocTy
          · exact hroots.keys p (hrmem p hp)
        · rcases List.mem_cons.mp hp with rfl | hp
          · exact .list fun w hw => by
              rcases List.mem_cons.mp hw with rfl | hw
              · exact hrefTy
              · exact hexTy w hw
          · exact hroots.values p (hrmem p hp)
      refine CommentThreads.WellFormed.extend (pref? := none) hThreadsWF
        (hTyOf _ _ _ hnodes1.hashmapHasType hsids1.hashmapHasType hrootsTy) hfresh
        ((hNewNode _ _).mpr ⟨hrefTy, hfn1ref⟩) ?_ ?_ ?_ (hSidsOf _ hSF)
      · intro r n h
        obtain ⟨hrT, hf0⟩ := (hOldNode r n).mp h
        have hne : r ≠ ref := by
          rintro rfl
          rw [hfresh] at h
          cases h
        exact ⟨n, (hNewNode r n).mpr ⟨hrT, (hfn1 r hne).trans hf0⟩⟩
      · intro r n' h hne
        obtain ⟨hrT, hf1⟩ := (hNewNode r n').mp h
        have hf0 : (KeyValues.lookup? nodes r).join = some n' := (hfn1 r hne).symm.trans hf1
        obtain ⟨chs, hchs⟩ := hChildren r n' hf0 hrT
        exact ⟨n', chs, (hOldNode r n').mpr ⟨hrT, hf0⟩, rfl, hchs, .inl hchs⟩
      · intro kvs hk
        rw [hRF] at hk
        cases hk
        refine KeyValues.listItems_put_cons_nodup hrerase ?_ (hThreadsWF.rootsNodup roots hrF)
          (hrfresh roots hrF)
        rcases hold with ⟨rfl, -⟩ | hfr
        · exact .inl rfl
        · exact .inr (by simpa [Option.join_eq_some_iff] using hfr)
  · -- a reply: the parent's server id is registered, and its ref has a node
    have hpidTy := Comment.hasType_parent hd hComment hparentF
    obtain ⟨pref, hpref⟩ := hParent pid hparentF
    obtain ⟨pnode, hpnode⟩ := hThreadsWF.serverIdsRegistered pid pref hpref
    have hfs : (KeyValues.lookup? sids pid).join = some pref := by
      simpa [CommentThreads.serverRef?, Value.lookupField?, hsF] using hpref
    have hfn : (KeyValues.lookup? nodes pref).join = some pnode := by
      simpa [CommentThreads.node?, Value.lookupField?, hnF] using hpnode
    have hprefTy : pref.HasType td (.struct "CommentRef") := hsids.valueHasType hpidTy hfs
    have hpnodeTy : pnode.HasType td (.struct "CommentThread") := hnodes.valueHasType hprefTy hfn
    obtain ⟨pv, hpv, hpvTy⟩ := Value.hasType_field hpnodeTy hd.commentThread
      (f := "value") (t := .struct "CommentRef") rfl
    obtain ⟨chv, hch, hchTy⟩ := Value.hasType_field hpnodeTy hd.commentThread
      (f := "children") (t := .list (.struct "CommentRef")) rfl
    obtain ⟨chs, rfl, hchsTy⟩ := Value.eq_list_of_hasType hchTy
    have hpnewTy := nodeValue_hasType (children := ref :: chs) hd hpvTy fun w hw => by
      rcases List.mem_cons.mp hw with rfl | hw
      · exact hrefTy
      · exact hchsTy w hw
    obtain ⟨nodes2, fn2, herase2, hnodes2, hfn2p, hfn2⟩ :=
      hnodes1.put hd.keyTyCommentRef hprefTy hpnewTy
    refine ⟨.struct "CommentThreads" (FieldValues.update fvs
      [("commentTreeNodes", .hashmap ((pref, nodeValue pv (ref :: chs)) :: nodes2)),
        ("serverCommentIds", .hashmap ((sid, ref) :: sids1)),
        ("locationRoots", .hashmap roots)]),
      .EApply _ hargs ?_, fun ref' hr' => ?_, fun hFresh => ?_⟩
    rotate_left
    · -- the reply extends the pool
      obtain rfl : ref = ref' := Option.some.inj (hrefF.symm.trans hr')
      obtain ⟨hNF, -, hRF⟩ := hFieldsOf ((pref, nodeValue pv (ref :: chs)) :: nodes2)
        ((sid, ref) :: sids1) roots
      have hNewNode := CommentThreads.node?_iff_models hd hNF hnodes2
      have hrefNode : ∃ n, CommentThreads.node? (.struct "CommentThreads" (FieldValues.update fvs
          [("commentTreeNodes", .hashmap ((pref, nodeValue pv (ref :: chs)) :: nodes2)),
            ("serverCommentIds", .hashmap ((sid, ref) :: sids1)),
            ("locationRoots", .hashmap roots)])) ref = some n := by
        by_cases hpr : ref = pref
        · subst hpr
          exact ⟨_, (hNewNode _ _).mpr ⟨hrefTy, hfn2p⟩⟩
        · exact ⟨_, (hNewNode _ _).mpr ⟨hrefTy, (hfn2 ref hpr).trans hfn1ref⟩⟩
      refine ⟨hrefNode, fun r n h => ?_, fun r n h => ?_, fun kvs hk r hr => ?_⟩
      · obtain ⟨hrT, hf0⟩ := (hOldNode r n).mp h
        by_cases hr : r = pref
        · subst hr
          exact ⟨_, (hNewNode _ _).mpr ⟨hrT, hfn2p⟩⟩
        · by_cases hne : r = ref
          · subst hne
            exact hrefNode
          · exact ⟨n, (hNewNode r n).mpr ⟨hrT, (hfn2 r hr).trans ((hfn1 r hne).trans hf0)⟩⟩
      · obtain ⟨hrT, hf2⟩ := (hNewNode r n).mp h
        by_cases hne : r = ref
        · exact .inl hne
        · by_cases hr : r = pref
          · subst hr
            exact .inr ⟨pnode, hpnode⟩
          · exact .inr ⟨n, (hOldNode r n).mpr
              ⟨hrT, (hfn1 r hne).symm.trans ((hfn2 r hr).symm.trans hf2)⟩⟩
      · rw [hRF] at hk
        cases hk
        exact .inr ⟨roots, hrF, hr⟩
    · -- a reply: a childless node, a server id, and the ref on the front of its parent's children
      obtain ⟨hfresh, -⟩ := hFresh ref hrefF
      have hpne : pref ≠ ref := by
        rintro rfl
        rw [hfresh] at hpnode
        cases hpnode
      obtain ⟨hNF, hSF, hRF⟩ := hFieldsOf ((pref, nodeValue pv (ref :: chs)) :: nodes2)
        ((sid, ref) :: sids1) roots
      have hNewNode := CommentThreads.node?_iff_models hd hNF hnodes2
      have hfn2ref : fn2 ref = some (nodeValue ref []) := (hfn2 ref (Ne.symm hpne)).trans hfn1ref
      refine CommentThreads.WellFormed.extend (pref? := some pref) hThreadsWF
        (hTyOf _ _ _ hnodes2.hashmapHasType hsids1.hashmapHasType hroots.hashmapHasType) hfresh
        ((hNewNode _ _).mpr ⟨hrefTy, hfn2ref⟩) ?_ ?_ ?_ (hSidsOf _ hSF)
      · intro r n h
        obtain ⟨hrT, hf0⟩ := (hOldNode r n).mp h
        by_cases hr : r = pref
        · subst hr
          exact ⟨_, (hNewNode _ _).mpr ⟨hrT, hfn2p⟩⟩
        · have hne : r ≠ ref := by
            rintro rfl
            rw [hfresh] at h
            cases h
          exact ⟨n, (hNewNode r n).mpr ⟨hrT, (hfn2 r hr).trans ((hfn1 r hne).trans hf0)⟩⟩
      · intro r n' h hne
        obtain ⟨hrT, hf2⟩ := (hNewNode r n').mp h
        by_cases hr : r = pref
        · subst hr
          rw [hfn2p] at hf2
          cases hf2
          refine ⟨pnode, chs, hpnode, ?_, hch, .inr ⟨rfl, ?_⟩⟩
          · rw [hpv]
            simp [nodeValue, Value.field?, List.lookup]
          · simp [nodeValue, Value.field?, List.lookup]
        · have hf0 : (KeyValues.lookup? nodes r).join = some n' :=
            (hfn1 r hne).symm.trans ((hfn2 r hr).symm.trans hf2)
          obtain ⟨chs', hchs⟩ := hChildren r n' hf0 hrT
          exact ⟨n', chs', (hOldNode r n').mpr ⟨hrT, hf0⟩, rfl, hchs, .inl hchs⟩
      · intro kvs hk
        rw [hRF] at hk
        cases hk
        exact hThreadsWF.rootsNodup roots hrF
    show Eval.Yields td _ (.let_ _ _ _) _
    refine .let_ (.structNew (.cons "value" (.structGet (.varRef (by yields_lookup)) hrefF)
      (.cons "children" .lnil .nil))) ?_
    refine .let_ (.hashmapPut (.structGet (.varRef (by yields_lookup)) hnF)
      (.structGet (.varRef (by yields_lookup)) hrefF) (.varRef (by yields_lookup)) herase1) ?_
    refine .let_ (.app_global (by yields_lookup using hDeclares.asThreadLocation) (by yields_lookup)
      (.cons (.structGet (.varRef (by yields_lookup)) hlocF) .nil) (by exact hlocApply)) ?_
    refine .let_ (.optionMatch_some (.structGet (.varRef (by yields_lookup)) hBackendId)
      (.varRef (by yields_lookup))) ?_
    refine Eval.Yields.optionMatch_some (.structGet (.varRef (by yields_lookup)) hparentF) ?_
    refine .let_ (.optionMatch_some
        (.hashmapGet (.structGet (.varRef (by yields_lookup)) hsF) (.varRef (by yields_lookup))
          (by rw [hsids.lookup pid hpidTy, hfs]))
        (.varRef (by yields_lookup))) ?_
    refine .let_ (.optionMatch_some
        (.hashmapGet (.structGet (.varRef (by yields_lookup)) hnF) (.varRef (by yields_lookup))
          (by rw [hnodes.lookup pref hprefTy, hfn]))
        (.varRef (by yields_lookup))) ?_
    refine .let_
      (.structNew (.cons "value" (.structGet (.varRef (by yields_lookup)) hpv)
        (.cons "children" (.lcons (.structGet (.varRef (by yields_lookup)) hrefF)
          (.structGet (.varRef (by yields_lookup)) hch)) .nil))) ?_
    exact .structUpdate (.varRef (by yields_lookup))
      (.cons "commentTreeNodes"
        (.hashmapPut (.varRef (by yields_lookup)) (.varRef (by yields_lookup))
          (.varRef (by yields_lookup)) herase2)
        (.cons "serverCommentIds"
          (.hashmapPut (.structGet (.varRef (by yields_lookup)) hsF)
            (.varRef (by yields_lookup)) (.structGet (.varRef (by yields_lookup)) hrefF) herases)
          (.cons "locationRoots" (.structGet (.varRef (by yields_lookup)) hrF) .nil)))

/-- A call to `addComment` has a value, under `apply_wellFormed`'s hypotheses. -/
theorem CommentThreads.addComment.apply_exists {td : TypeDecls} {gs : Globals}
    {threads comment sid : Value}
    (hDeclares : Model.Declares td gs)
    (hThreadsWF : CommentThreads.WellFormed td threads)
    (hComment : comment.HasType td (.struct "Comment"))
    (hBackendId : comment.field? "backendId" = some (.option (some sid)))
    (hParent : ∀ pid, comment.field? "parent" = some (.option (some pid)) →
      ∃ ref, CommentThreads.serverRef? threads pid = some ref) :
    ∃ v, CommentThreads.addComment.Apply td gs [threads, comment] v :=
  let ⟨v, h, _⟩ := CommentThreads.addComment.apply_wellFormed hDeclares hThreadsWF hComment
    hBackendId hParent
  ⟨v, h⟩

/-- A call to `addComment` extends the pool it was given. -/
theorem CommentThreads.addComment.extends {td : TypeDecls} {gs : Globals}
    {threads comment sid ref v : Value}
    (hDeclares : Model.Declares td gs)
    (hThreadsWF : CommentThreads.WellFormed td threads)
    (hComment : comment.HasType td (.struct "Comment"))
    (hBackendId : comment.field? "backendId" = some (.option (some sid)))
    (hParent : ∀ pid, comment.field? "parent" = some (.option (some pid)) →
      ∃ ref, CommentThreads.serverRef? threads pid = some ref)
    (hRef : comment.field? "ref" = some ref)
    (h : CommentThreads.addComment.Apply td gs [threads, comment] v) :
    CommentThreads.Extends threads ref v := by
  obtain ⟨v', h', hext, -⟩ := CommentThreads.addComment.apply_wellFormed hDeclares hThreadsWF
    hComment hBackendId hParent
  rw [h.unique h']
  exact hext ref hRef

/-- Adding a comment new to a well-formed pool gives a well-formed pool. -/
theorem CommentThreads.addComment.wellFormed {td : TypeDecls} {gs : Globals}
    {threads comment sid v : Value}
    (hDeclares : Model.Declares td gs)
    (hThreadsWF : CommentThreads.WellFormed td threads)
    (hComment : comment.HasType td (.struct "Comment"))
    (hBackendId : comment.field? "backendId" = some (.option (some sid)))
    (hParent : ∀ pid, comment.field? "parent" = some (.option (some pid)) →
      ∃ ref, CommentThreads.serverRef? threads pid = some ref)
    (hFresh : CommentThreads.Fresh threads comment)
    (h : CommentThreads.addComment.Apply td gs [threads, comment] v) :
    CommentThreads.WellFormed td v := by
  obtain ⟨v', h', -, hwf⟩ := CommentThreads.addComment.apply_wellFormed hDeclares hThreadsWF hComment
    hBackendId hParent
  rw [h.unique h']
  exact hwf hFresh

/-- `addComment` never goes wrong and always answers, under `apply_exists`'s hypotheses. -/
@[lgtm_progress, lgtm_result]
theorem CommentThreads.addComment.progress {td : TypeDecls} {gs : Globals}
    {threads comment sid : Value}
    (hDeclares : Model.Declares td gs)
    (hThreadsWF : CommentThreads.WellFormed td threads)
    (hComment : comment.HasType td (.struct "Comment"))
    (hBackendId : comment.field? "backendId" = some (.option (some sid)))
    (hParent : ∀ pid, comment.field? "parent" = some (.option (some pid)) →
      ∃ ref, CommentThreads.serverRef? threads pid = some ref) :
    ¬Stuck td (CommentThreads.addComment.callEnv gs [threads, comment])
        CommentThreads.addComment.body ∧
      ∃ v, CommentThreads.addComment.Apply td gs [threads, comment] v :=
  ⟨CommentThreads.addComment.not_stuck hDeclares hThreadsWF hComment hBackendId,
    CommentThreads.addComment.apply_exists hDeclares hThreadsWF hComment hBackendId hParent⟩

/-- `addComment` checks against the model's tables. -/
theorem CommentThreads.addComment.wellTyped :
    CommentThreads.addComment.WellTyped modelProgram.typeDecls modelProgram.globals :=
  modelProgram.wellTyped "CommentThreads.addComment" _ rfl

/-- Whatever `addComment` returns is a `CommentThreads`, under any well-typed globals holding it. -/
theorem CommentThreads.addComment.apply_hasType {td : TypeDecls} {gs : Globals}
    {args : List Value} {v : Value} (hWellTyped : Globals.WellTyped td gs)
    (hAddComment : gs.lookup "CommentThreads.addComment" = some CommentThreads.addComment)
    (h : CommentThreads.addComment.Apply td gs args v) :
    v.HasType td (.struct "CommentThreads") :=
  h.hasType hWellTyped (hWellTyped _ _ hAddComment)

/-- And under the model's own tables, with nothing left to assume. -/
theorem CommentThreads.addComment.apply_hasType_modelProgram {args : List Value} {v : Value}
    (h : CommentThreads.addComment.Apply modelProgram.typeDecls modelProgram.globals args v) :
    v.HasType modelProgram.typeDecls (.struct "CommentThreads") :=
  h.hasType modelProgram.wellTyped CommentThreads.addComment.wellTyped

end
