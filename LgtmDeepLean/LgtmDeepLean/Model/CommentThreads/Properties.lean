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

end
