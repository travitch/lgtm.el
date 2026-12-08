module

public import LgtmDeepLean.Model.Basic.WellFormed
public import LgtmDeepLean.Model.CommentThreads.Properties.Sorted
public import LgtmDeepLean.Model.Program

/-! # No comment appears twice in a linearized thread

`CommentThreads.WellFormed` makes the pool a forest: `childEdgeWf` rules out cycles, and
`childrenNodup` with `uniqueParent` rule out a node being reached twice.  So the run `linearize`
returns for one child of a node shares no comment with its own head or with a sibling's run, and
the list it returns is duplicate-free; `CommentManager.WellFormed.refMatchesKey` turns that into the
refs of those comments being duplicate-free.

`Relation.TransGen (CommentThreads.ChildEdge threads) m n` reads "`m` is strictly below `n`". -/

@[expose] public section

open Relation

namespace CommentThreads.Forest

variable {td : TypeDecls} {threads : Value}

/-- A node has at most one parent. -/
theorem edge_functional (hWF : CommentThreads.WellFormed td threads) {c p₁ p₂ : Value}
    (h₁ : CommentThreads.ChildEdge threads c p₁) (h₂ : CommentThreads.ChildEdge threads c p₂) :
    p₁ = p₂ := by
  obtain ⟨pr₁, chs₁, cr₁, hp₁, hch₁, hmem₁, hc₁⟩ := h₁
  obtain ⟨pr₂, chs₂, cr₂, hp₂, hch₂, hmem₂, hc₂⟩ := h₂
  obtain rfl : cr₁ = cr₂ := Option.some.inj
    ((hWF.rootMatchesKey _ _ hc₁).symm.trans (hWF.rootMatchesKey _ _ hc₂))
  obtain rfl : pr₁ = pr₂ := hWF.uniqueParent _ _ _ _ _ _ _ hp₁ hch₁ hmem₁ hp₂ hch₂ hmem₂
  exact Option.some.inj (hp₁.symm.trans hp₂)

theorem not_transGen_self (hWF : CommentThreads.WellFormed td threads) (a : Value) :
    ¬TransGen (CommentThreads.ChildEdge threads) a a := by
  induction (WellFounded.transGen hWF.childEdgeWf).apply a with
  | intro x _ ih => exact fun h => ih x h h

/-- The first step down from `n` towards `m`. -/
theorem transGen_head {r : Value → Value → Prop} {m b : Value} (h : TransGen r m b) :
    ∃ p, r m p ∧ (p = b ∨ TransGen r p b) := by
  induction h with
  | single h => exact ⟨_, h, Or.inl rfl⟩
  | tail _ hxb ih =>
    obtain ⟨p, hmp, hp⟩ := ih
    refine ⟨p, hmp, Or.inr ?_⟩
    rcases hp with rfl | hp
    · exact .single hxb
    · exact hp.tail hxb

/-- Two nodes above one node are comparable, since each node has at most one parent. -/
theorem comparable (hWF : CommentThreads.WellFormed td threads) {m a b : Value}
    (ha : TransGen (CommentThreads.ChildEdge threads) m a)
    (hb : TransGen (CommentThreads.ChildEdge threads) m b) :
    a = b ∨ TransGen (CommentThreads.ChildEdge threads) a b ∨
      TransGen (CommentThreads.ChildEdge threads) b a := by
  induction ha with
  | single hma =>
    obtain ⟨p, hmp, hp⟩ := transGen_head hb
    obtain rfl := edge_functional hWF hmp hma
    exact hp.imp id Or.inl
  | @tail x a _ hxa ih =>
    rcases ih with rfl | hxb | hbx
    · exact Or.inr (Or.inr (.single hxa))
    · obtain ⟨p, hxp, hp⟩ := transGen_head hxb
      obtain rfl := edge_functional hWF hxp hxa
      exact hp.imp id Or.inl
    · exact Or.inr (Or.inr (hbx.tail hxa))

/-- A ref of the thread rooted at a registered node `n` has a node, and it is `n` or below it. -/
theorem hasRef_below (hWF : CommentThreads.WellFormed td threads) {n r : Value}
    (h : CommentThread.HasRef threads n r) (hreg : ∃ k, CommentThreads.node? threads k = some n) :
    ∃ m, CommentThreads.node? threads r = some m ∧
      (m = n ∨ TransGen (CommentThreads.ChildEdge threads) m n) := by
  induction h with
  | @root thread ref hvalue =>
    obtain ⟨k, hk⟩ := hreg
    obtain rfl : ref = k := Option.some.inj (hvalue.symm.trans (hWF.rootMatchesKey _ _ hk))
    exact ⟨thread, hk, Or.inl rfl⟩
  | @child thread childRef childNode ref childRefs hchildField hmem hchildNode _ ih =>
    obtain ⟨k, hk⟩ := hreg
    have hedge : CommentThreads.ChildEdge threads childNode thread :=
      ⟨k, childRefs, childRef, hk, hchildField, hmem, hchildNode⟩
    obtain ⟨m, hm, hbelow⟩ := ih ⟨childRef, hchildNode⟩
    refine ⟨m, hm, Or.inr ?_⟩
    rcases hbelow with rfl | hbelow
    · exact .single hedge
    · exact hbelow.tail hedge

/-- A node's own ref is not a ref of the thread rooted at one of its children. -/
theorem not_hasRef_parent (hWF : CommentThreads.WellFormed td threads) {k t x n : Value}
    {chs : List Value} (hk : CommentThreads.node? threads k = some t)
    (hch : t.field? "children" = some (.list chs)) (hx : x ∈ chs)
    (hn : CommentThreads.node? threads x = some n) (h : CommentThread.HasRef threads n k) :
    False := by
  have hedge : CommentThreads.ChildEdge threads n t := ⟨k, chs, x, hk, hch, hx, hn⟩
  obtain ⟨m, hm, hbelow⟩ := hasRef_below hWF h ⟨x, hn⟩
  obtain rfl : m = t := Option.some.inj (hm.symm.trans hk)
  rcases hbelow with rfl | hbelow
  · exact not_transGen_self hWF _ (.single hedge)
  · exact not_transGen_self hWF _ (hbelow.tail hedge)

/-- Two children of one node: neither is strictly below the other. -/
theorem not_transGen_sibling (hWF : CommentThreads.WellFormed td threads) {n₁ n₂ t : Value}
    (h₁ : CommentThreads.ChildEdge threads n₁ t) (h₂ : CommentThreads.ChildEdge threads n₂ t)
    (h : TransGen (CommentThreads.ChildEdge threads) n₁ n₂) : False := by
  obtain ⟨p, hp, hpn⟩ := transGen_head h
  obtain rfl := edge_functional hWF hp h₁
  rcases hpn with rfl | hpn
  · exact not_transGen_self hWF _ (.single h₂)
  · exact not_transGen_self hWF _ (hpn.tail h₂)

/-- The threads rooted at two different children of one node share no ref. -/
theorem siblings_disjoint (hWF : CommentThreads.WellFormed td threads) {k t x₁ x₂ n₁ n₂ r : Value}
    {chs : List Value} (hk : CommentThreads.node? threads k = some t)
    (hch : t.field? "children" = some (.list chs)) (hx₁ : x₁ ∈ chs) (hx₂ : x₂ ∈ chs)
    (hne : x₁ ≠ x₂)
    (hn₁ : CommentThreads.node? threads x₁ = some n₁) (hn₂ : CommentThreads.node? threads x₂ = some n₂)
    (hr₁ : CommentThread.HasRef threads n₁ r) (hr₂ : CommentThread.HasRef threads n₂ r) : False := by
  have he₁ : CommentThreads.ChildEdge threads n₁ t := ⟨k, chs, x₁, hk, hch, hx₁, hn₁⟩
  have he₂ : CommentThreads.ChildEdge threads n₂ t := ⟨k, chs, x₂, hk, hch, hx₂, hn₂⟩
  have hsame : n₁ ≠ n₂ := fun heq => hne (Option.some.inj
    ((hWF.rootMatchesKey _ _ hn₁).symm.trans (heq ▸ hWF.rootMatchesKey _ _ hn₂)))
  obtain ⟨m, hm, hb₁⟩ := hasRef_below hWF hr₁ ⟨x₁, hn₁⟩
  obtain ⟨m', hm', hb₂⟩ := hasRef_below hWF hr₂ ⟨x₂, hn₂⟩
  obtain rfl : m' = m := Option.some.inj (hm'.symm.trans hm)
  rcases hb₁ with rfl | hb₁ <;> rcases hb₂ with rfl | hb₂
  · exact hsame rfl
  · exact not_transGen_sibling hWF he₁ he₂ hb₂
  · exact not_transGen_sibling hWF he₂ he₁ hb₁
  · rcases comparable hWF hb₁ hb₂ with heq | h | h
    · exact hsame heq
    · exact not_transGen_sibling hWF he₁ he₂ h
    · exact not_transGen_sibling hWF he₂ he₁ h

end CommentThreads.Forest

open CommentThreads.Forest in
/-- A call to `linearize` on a registered node answers with a duplicate-free list, every comment of
which is the one the manager has under a ref of the thread.

By induction on `childEdgeWf`.  The head is not in a child's run because a node's own ref is not a
ref below it (`not_hasRef_parent`), and two children's runs are disjoint because the threads below
two siblings are (`siblings_disjoint`) and the sort runs over a duplicate-free list of children. -/
theorem CommentThread.linearize_nodup_sound {td : TypeDecls} {gs : Globals}
    {threads manager : Value}
    (hDeclares : Model.Declares td gs)
    (hThreadsWF : CommentThreads.WellFormed td threads)
    (hManagerWF : CommentManager.WellFormed td manager) :
    ∀ thread k comments, CommentThreads.node? threads k = some thread →
      CommentThread.linearize.Apply td gs [threads, manager, thread] (.list comments) →
      comments.Nodup ∧ ∀ c ∈ comments, ∃ r, CommentThread.HasRef threads thread r ∧
        CommentManager.get? manager r = some c := by
  intro thread
  induction thread using WellFounded.induction hThreadsWF.childEdgeWf with
  | _ t ih =>
  intro k comments hk h
  obtain ⟨root, c, childRefs, cmp, lists, hroot, hget, hchildren, rfl, hlen, hpairs⟩ :=
    CommentThread.linearize.apply_inv_shape hDeclares h
  obtain rfl : root = k := Option.some.inj (hroot.symm.trans (hThreadsWF.rootMatchesKey _ _ hk))
  -- What the induction hypothesis says of each child's run.
  have hrun : ∀ p ∈ (Value.sortWith cmp childRefs).zip lists, ∃ node,
      CommentThreads.node? threads p.1 = some node ∧ p.1 ∈ childRefs ∧ p.2.Nodup ∧
      ∀ c ∈ p.2, ∃ r, CommentThread.HasRef threads node r ∧
        CommentManager.get? manager r = some c := by
    intro p hp
    obtain ⟨node, hnode, happly⟩ := hpairs p hp
    have hmem : p.1 ∈ childRefs := Value.mem_sortWith.mp (List.of_mem_zip hp).1
    exact ⟨node, hnode, hmem,
      ih node ⟨root, childRefs, p.1, hk, hchildren, hmem, hnode⟩ p.1 p.2 hnode happly⟩
  have hlists : lists = ((Value.sortWith cmp childRefs).zip lists).map Prod.snd :=
    (List.map_snd_zip (by omega)).symm
  have hrefs : Value.sortWith cmp childRefs =
      ((Value.sortWith cmp childRefs).zip lists).map Prod.fst :=
    (List.map_fst_zip (by omega)).symm
  -- A comment the manager has under two refs is under one.
  have hsameRef : ∀ {r r' x}, CommentManager.get? manager r = some x →
      CommentManager.get? manager r' = some x → r = r' := fun h h' =>
    Option.some.inj ((hManagerWF.refMatchesKey _ _ h).symm.trans (hManagerWF.refMatchesKey _ _ h'))
  -- The comments of the flattened runs are each of some child's thread.
  have hflat : ∀ x ∈ lists.flatten, ∃ p ∈ (Value.sortWith cmp childRefs).zip lists, ∃ node r,
      CommentThreads.node? threads p.1 = some node ∧ p.1 ∈ childRefs ∧
      CommentThread.HasRef threads node r ∧ CommentManager.get? manager r = some x := by
    intro x hx
    obtain ⟨l, hl, hxl⟩ := List.mem_flatten.mp hx
    rw [hlists] at hl
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hl
    obtain ⟨node, hnode, hmem, -, hsound⟩ := hrun p hp
    obtain ⟨r, hr, hgr⟩ := hsound x hxl
    exact ⟨p, hp, node, r, hnode, hmem, hr, hgr⟩
  refine ⟨List.nodup_cons.mpr ⟨fun hc => ?_, ?_⟩, fun x hx => ?_⟩
  · -- the head is not below itself
    obtain ⟨p, -, node, r, hnode, hmem, hr, hgr⟩ := hflat c hc
    obtain rfl : r = root := hsameRef hgr hget
    exact not_hasRef_parent hThreadsWF hk hchildren hmem hnode hr
  · -- each run is duplicate-free, and two runs are disjoint
    rw [List.nodup_iff_pairwise_ne, List.pairwise_flatten]
    refine ⟨fun l hl => ?_, ?_⟩
    · rw [hlists] at hl
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hl
      obtain ⟨-, -, -, hnd, -⟩ := hrun p hp
      exact List.nodup_iff_pairwise_ne.mp hnd
    · have hnd : (Value.sortWith cmp childRefs).Nodup :=
        Value.sortWith_perm.nodup_iff.mpr (hThreadsWF.childrenNodup _ _ _ hk hchildren)
      rw [hrefs, List.nodup_iff_pairwise_ne, List.pairwise_map] at hnd
      rw [hlists, List.pairwise_map]
      refine hnd.imp_of_mem fun {p q} hp hq hpq x hx y hy hxy => ?_
      subst hxy
      obtain ⟨n₁, hn₁, hm₁, -, hs₁⟩ := hrun p hp
      obtain ⟨n₂, hn₂, hm₂, -, hs₂⟩ := hrun q hq
      obtain ⟨r₁, hr₁, hg₁⟩ := hs₁ x hx
      obtain ⟨r₂, hr₂, hg₂⟩ := hs₂ x hy
      obtain rfl : r₁ = r₂ := hsameRef hg₁ hg₂
      exact siblings_disjoint hThreadsWF hk hchildren hm₁ hm₂ hpq hn₁ hn₂ hr₁ hr₂
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨root, .root hroot, hget⟩
    · obtain ⟨p, -, node, r, hnode, hmem, hr, hgr⟩ := hflat x hx
      exact ⟨r, .child hchildren hmem hnode hr, hgr⟩

/-- No ref appears twice in a linearized thread: the refs of the comments a call to `linearize` on a
registered node answers with are duplicate-free.

Two comments of the list with one ref are the comment the manager has under that ref
(`refMatchesKey`), so a repeated ref would be a repeated comment. -/
theorem CommentThread.linearize_refsNodup {td : TypeDecls} {gs : Globals}
    {threads manager thread rootRef : Value} {comments refs : List Value}
    (hDeclares : Model.Declares td gs)
    (hThreadsWF : CommentThreads.WellFormed td threads)
    (hManagerWF : CommentManager.WellFormed td manager)
    (hNode : CommentThreads.node? threads rootRef = some thread)
    (h : CommentThread.linearize.Apply td gs [threads, manager, thread] (.list comments))
    (hlen : comments.length = refs.length)
    (hrefs : ∀ p ∈ comments.zip refs, p.1.field? "ref" = some p.2) :
    refs.Nodup := by
  obtain ⟨hnd, hsound⟩ :=
    CommentThread.linearize_nodup_sound hDeclares hThreadsWF hManagerWF thread rootRef comments
      hNode h
  have hcs : comments = (comments.zip refs).map Prod.fst := (List.map_fst_zip (by omega)).symm
  have hrs : refs = (comments.zip refs).map Prod.snd := (List.map_snd_zip (by omega)).symm
  rw [hcs, List.nodup_iff_pairwise_ne, List.pairwise_map] at hnd
  rw [hrs, List.nodup_iff_pairwise_ne, List.pairwise_map]
  refine hnd.imp_of_mem fun {p q} hp hq hpq heq => hpq ?_
  obtain ⟨r₁, -, hg₁⟩ := hsound p.1 (List.of_mem_zip hp).1
  obtain ⟨r₂, -, hg₂⟩ := hsound q.1 (List.of_mem_zip hq).1
  obtain rfl : r₁ = p.2 := Option.some.inj
    ((hManagerWF.refMatchesKey _ _ hg₁).symm.trans (hrefs p hp))
  obtain rfl : r₂ = q.2 := Option.some.inj
    ((hManagerWF.refMatchesKey _ _ hg₂).symm.trans (hrefs q hq))
  rw [heq] at hg₁
  exact Option.some.inj (hg₁.symm.trans hg₂)

/-! # No thread appears twice in `toThreadsOrdered`

Every stage of `toThreadsOrdered` rearranges the roots `locationRoots` records and nothing else: each
location's refs become its comments, which `sortThreadLists` sorts and replaces by their nodes, and
`asAlist` sorts the groups by location.  So the roots of the threads it returns are a permutation of
`KeyValues.listItems` of that map, which `CommentThreads.WellFormed.rootsNodup` says is
duplicate-free. -/

/-- Two lists related pointwise along their zip are related once mapped. -/
theorem map_eq_map_of_zip {α β γ : Type} {l₁ : List α} {l₂ : List β} {f : α → γ}
    {g : β → γ} (hlen : l₁.length = l₂.length) (h : ∀ p ∈ l₁.zip l₂, f p.1 = g p.2) :
    l₁.map f = l₂.map g := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp_all
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons b l₂ =>
      simp only [List.map_cons, h (a, b) (by simp),
        ih (by simpa using hlen) (fun p hp => h p (by simp [hp]))]

/-- And so are their `flatMap`s, up to a permutation per element. -/
private theorem flatMap_perm_of_zip {α β γ : Type} {l₁ : List α} {l₂ : List β}
    {f : α → List γ} {g : β → List γ} (hlen : l₁.length = l₂.length)
    (h : ∀ p ∈ l₁.zip l₂, (f p.1).Perm (g p.2)) : (l₁.flatMap f).Perm (l₂.flatMap g) := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp_all
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons b l₂ =>
      simp only [List.flatMap_cons]
      exact (h (a, b) (by simp)).append
        (ih (by simpa using hlen) (fun p hp => h p (by simp [hp])))

/-- `f` mapped over the list a tuple holds second: what each stage below reads off a
`(location, list)` pair. -/
private def tupleSecondMap (f : Value → Option Value) : Value → List (Option Value)
  | .tuple tvs => match tvs[1]? with
    | some (Value.list vs) => vs.map f
    | _ => []
  | _ => []

/-- The refs a map's entries hold, read as `Map.toList` hands them over. -/
private theorem flatMap_tupleSecondMap_some (kvs : KeyValues) :
    (kvs.map fun p => Value.tuple [p.1, p.2]).flatMap (tupleSecondMap some) =
      (KeyValues.listItems kvs).map some := by
  induction kvs with
  | nil => rfl
  | cons q kvs ih =>
    obtain ⟨k, v⟩ := q
    simp only [List.map_cons, List.flatMap_cons, KeyValues.listItems, List.map_append] at ih ⊢
    rw [ih]
    cases v <;> simp [tupleSecondMap]

/-- One location's threads, read by `value`, are its root comments read by `ref`, reordered. -/
private theorem CommentThreads.asAlist.sortThreadLists.valuesPerm {td : TypeDecls} {gs : Globals}
    {threads manager loc : Value} {roots : List Value} {result : Value}
    (hThreadsWF : CommentThreads.WellFormed td threads)
    (h : CommentThreads.asAlist.sortThreadLists.Apply td gs
      [threads, manager, .tuple [loc, .list roots]] result) :
    ∃ ts, result = .tuple [loc, .list ts] ∧
      (ts.map (·.field? "value")).Perm (roots.map (·.field? "ref")) := by
  obtain ⟨-, -, hbody⟩ := h
  obtain ⟨sortedRoots, hsort, hbody⟩ := Eval.let_inv hbody
  obtain ⟨lookupFn, hlookupFn, hbody⟩ := Eval.let_inv hbody
  obtain ⟨sortedThreads, hmap, hbody⟩ := Eval.let_inv hbody
  obtain ⟨vs, ks, _cb, _cg, _ps, _keyBody, hlist, _hfun, hklen, _hkeys, rfl⟩ :=
    Eval.listSortOn_inv hsort
  obtain ⟨tvs, hscrut, hget⟩ := Eval.tupleGet_inv hlist
  have htvs := Eval.varRef_inv hscrut
  simp [lgtm_env, CommentThreads.asAlist.sortThreadLists] at htvs
  subst htvs
  obtain rfl : roots = vs := by simpa using hget
  -- each sorted comment was replaced by the node its ref resolves to
  obtain ⟨sr, ts, _cb, _cg, _ps, _mapBody, hsr, hfn, hmlen, hmev, rfl⟩ := Eval.listMap_inv hmap
  obtain rfl := Eval.lam_inv hlookupFn
  have hsrv := Eval.varRef_inv hsr
  have hfnv := Eval.varRef_inv hfn
  simp [lgtm_env, CommentThreads.asAlist.sortThreadLists] at hsrv hfnv
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hfnv
  subst hsrv
  have hnode : ∀ p ∈ ((Value.sortByKey (roots.zip ks)).map Prod.fst).zip ts,
      p.1.field? "ref" = p.2.field? "value" := by
    intro p hp
    obtain ⟨node, hscrut, hthread⟩ := Eval.optionMatch_unreachable_inv (hmev p hp)
    obtain ⟨kvs, ref, hm, hk, hlookup⟩ := Eval.hashmapGet_inv hscrut
    obtain ⟨_tn, _tfvs, ht, hcn⟩ := Eval.structGet_inv hm
    obtain ⟨_cn, _cfvs, hc, hcr⟩ := Eval.structGet_inv hk
    have hlt := Eval.varRef_inv ht
    have hlc := Eval.varRef_inv hc
    have hlth := Eval.varRef_inv hthread
    simp [lgtm_env] at hlt hlc hlth
    subst hlth
    have hnode' : CommentThreads.node? threads ref = some p.2 := by
      simp [hlt, CommentThreads.node?, Value.lookupField?, Value.field?, hcn, hlookup]
    rw [hThreadsWF.rootMatchesKey ref p.2 hnode', hlc]
    simpa [Value.field?] using hcr
  -- what comes back is the location beside those threads
  obtain ⟨rvs, rfl, hrlen, hrev⟩ := Eval.tupleNew_inv hbody
  obtain ⟨a, b, rfl⟩ := List.length_eq_two_iff.mp (by simpa using hrlen.symm)
  obtain ⟨_rtvs, hloc, hloci⟩ :=
    Eval.tupleGet_inv (hrev ((Expression.varRef "commentThreadRoots").tupleGet 0, a) (by simp))
  have hlocv := Eval.varRef_inv hloc
  have hthreadsv := Eval.varRef_inv (hrev (Expression.varRef "sortedThreads", b) (by simp))
  simp [lgtm_env, CommentThreads.asAlist.sortThreadLists] at hlocv hthreadsv
  subst hlocv
  subst hthreadsv
  obtain rfl : a = loc := by simpa using hloci.symm
  refine ⟨ts, rfl, ?_⟩
  rw [← map_eq_map_of_zip (f := (·.field? "ref")) (g := (·.field? "value")) hmlen hnode]
  have hfst : (roots.zip ks).map Prod.fst = roots := List.map_fst_zip (by omega)
  have hperm := ((Value.sortByKey_perm (vks := roots.zip ks)).map Prod.fst).map (·.field? "ref")
  rw [hfst] at hperm
  exact hperm

/-- The threads of every group `asAlist` returns, read by `value`, are the roots `locationRoots`
records, reordered. -/
private theorem CommentThreads.asAlist.valuesPerm {td : TypeDecls} {gs : Globals}
    {threads manager : Value} {groups : List Value}
    (hDeclares : Model.Declares td gs)
    (hThreadsWF : CommentThreads.WellFormed td threads)
    (hManagerWF : CommentManager.WellFormed td manager)
    (h : CommentThreads.asAlist.Apply td gs [threads, manager] (.list groups)) :
    ∃ kvs, threads.field? "locationRoots" = some (.hashmap kvs) ∧
      (groups.flatMap (tupleSecondMap (·.field? "value"))).Perm
        ((KeyValues.listItems kvs).map some) := by
  obtain ⟨-, -, hbody⟩ := h
  obtain ⟨refToComment, hrefLam, hbody⟩ := Eval.let_inv hbody
  obtain ⟨lookupCommentForRef, hlookupLam, hbody⟩ := Eval.let_inv hbody
  obtain ⟨locatedRootComments, hlrc, hbody⟩ := Eval.let_inv hbody
  obtain ⟨sortAtLocation, hsortLam, hbody⟩ := Eval.let_inv hbody
  obtain ⟨threadsSorted, htsl, hbody⟩ := Eval.let_inv hbody
  obtain rfl := Eval.lam_inv hrefLam
  obtain rfl := Eval.lam_inv hlookupLam
  obtain rfl := Eval.lam_inv hsortLam
  -- the sort by location rearranges
  obtain ⟨lts, cmp, hlts, hgroups⟩ := Eval.listSortBy_inv hbody
  have hltsv := Eval.varRef_inv hlts
  simp [lgtm_env] at hltsv
  subst hltsv
  obtain rfl : groups = Value.sortWith cmp lts := by simpa using hgroups
  -- each location's threads are what `sortThreadLists` returned on its comments
  obtain ⟨lrc, lts', _cb, _cg, _ps, _body, hlrcv, hsortFn, hslen, hsev, hlts'⟩ :=
    Eval.listMap_inv htsl
  obtain rfl : lts = lts' := by simpa using hlts'
  have hlrcvv := Eval.varRef_inv hlrcv
  have hsortFnv := Eval.varRef_inv hsortFn
  simp [lgtm_env] at hlrcvv hsortFnv
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hsortFnv
  subst hlrcvv
  -- and each location's comments were read out of the manager at the refs the map records there
  obtain ⟨entries, lrc', _cb, _cg, _ps, _body, hentries, hlookupFn, helen, hlev, hlrc'⟩ :=
    Eval.listMap_inv hlrc
  obtain rfl : lrc = lrc' := by simpa using hlrc'
  have hlookupFnv := Eval.varRef_inv hlookupFn
  simp [lgtm_env] at hlookupFnv
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hlookupFnv
  obtain ⟨kvs, hm, rfl⟩ := Eval.hashmapToList_inv hentries
  obtain ⟨_n, _fvs, hthr, hfield⟩ := Eval.structGet_inv hm
  have hthrv := Eval.varRef_inv hthr
  simp [lgtm_env, CommentThreads.asAlist] at hthrv
  have hentry : ∀ p ∈ (kvs.map fun p => Value.tuple [p.1, p.2]).zip lrc,
      tupleSecondMap some p.1 = tupleSecondMap (·.field? "ref") p.2 ∧
      ∃ locv cs, p.2 = .tuple [locv, .list cs] := by
    intro p hp
    obtain ⟨locv, hlocv, hentry⟩ := Eval.let_inv (hlev p hp)
    obtain ⟨atLoc, hatLoc, hentry⟩ := Eval.let_inv hentry
    obtain ⟨comments, hmapComments, hentry⟩ := Eval.let_inv hentry
    obtain ⟨refs, cs, _cb, _cg, _ps, _body, hrefs, hcFn, hclen, hcev, rfl⟩ :=
      Eval.listMap_inv hmapComments
    have hcFnv := Eval.varRef_inv hcFn
    simp [lgtm_env] at hcFnv
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hcFnv
    -- each comment is bound to the ref it was read at
    have hcref : ∀ q ∈ refs.zip cs, some q.1 = q.2.field? "ref" := by
      intro q hq
      obtain ⟨w, hcall, hbound⟩ := Eval.optionMatch_unreachable_inv (hcev _ hq)
      have hw := Eval.varRef_inv hbound
      simp [lgtm_env] at hw
      subst hw
      obtain ⟨vs, hvlen, hvev, happly⟩ :=
        FuncDecl.apply_of_eval_app
          (by simpa [lgtm_env, CommentThreads.asAlist] using hDeclares.get)
          (by simp [lgtm_env, CommentThreads.asAlist]) hcall
      obtain rfl : vs = [manager, q.1] := Eval.Yields.eq_of_args hvev hvlen
        (.cons (.varRef (by simp [lgtm_env, CommentThreads.asAlist]))
          (.cons (.varRef (by simp [lgtm_env, CommentThreads.asAlist])) .nil))
      exact (hManagerWF.refMatchesKey _ _ (CommentManager.get.eq_get? happly)).symm
    -- the refs are the list the map binds this location to
    have hrefsv := Eval.varRef_inv hrefs
    simp [lgtm_env] at hrefsv
    subst hrefsv
    obtain ⟨tvs, hent, hidx⟩ := Eval.tupleGet_inv hatLoc
    have hentv := Eval.varRef_inv hent
    simp [lgtm_env] at hentv
    obtain ⟨tvs', htvs', hplen, hpev⟩ := Eval.tupleNew_inv hentry
    obtain rfl : tvs' = [locv, .list cs] := Eval.Yields.eq_of_args hpev hplen
      (.cons (.varRef (by simp [lgtm_env])) (.cons (.varRef (by simp [lgtm_env])) .nil))
    refine ⟨?_, locv, cs, htvs'⟩
    rw [htvs', hentv]
    simp [tupleSecondMap, hidx,
      map_eq_map_of_zip (f := some) (g := (·.field? "ref")) hclen hcref]
  refine ⟨kvs, by simpa [hthrv, Value.field?] using hfield, ?_⟩
  refine (Value.sortWith_perm.flatMap_right _).trans ?_
  -- the threads of each group are its comments reordered
  have hlts : (lts.flatMap (tupleSecondMap (·.field? "value"))).Perm
      (lrc.flatMap (tupleSecondMap (·.field? "ref"))) := by
    refine (flatMap_perm_of_zip hslen fun p hp => ?_).symm
    obtain ⟨e, hep⟩ := exists_mem_zip_of_mem_right helen (List.of_mem_zip hp).1
    obtain ⟨-, locv, cs, hshape⟩ := hentry _ hep
    replace hshape : p.1 = .tuple [locv, .list cs] := hshape
    obtain ⟨vs, hvlen, hvev, happly⟩ :=
      FuncDecl.apply_of_eval_app
        (by simpa [lgtm_env, CommentThreads.asAlist] using hDeclares.sortThreadLists)
        (by simp [lgtm_env, CommentThreads.asAlist]) (hsev _ hp)
    obtain rfl : vs = [threads, manager, p.1] :=
      Eval.Yields.eq_of_args hvev hvlen
        (.cons (.varRef (by simp [lgtm_env, CommentThreads.asAlist]))
          (.cons (.varRef (by simp [lgtm_env, CommentThreads.asAlist]))
            (.cons (.varRef (by simp [lgtm_env, CommentThreads.asAlist])) .nil)))
    rw [hshape] at happly ⊢
    obtain ⟨ts, hts, hperm⟩ := CommentThreads.asAlist.sortThreadLists.valuesPerm hThreadsWF
      (by simpa [lgtm_env, CommentThreads.asAlist] using happly)
    rw [hts]
    simpa [tupleSecondMap] using hperm.symm
  refine hlts.trans ?_
  -- and the comments of each location are the refs the map binds it to
  exact ((flatMap_perm_of_zip helen fun p hp => .of_eq (hentry p hp).1).symm).trans
    (.of_eq (flatMap_tupleSecondMap_some kvs))

/-- The roots of the threads `toThreadsOrdered` returns are the roots `locationRoots` records,
reordered: `rootsNodup` and `value_hasType` are read off this. -/
theorem CommentThreads.toThreadsOrdered.valuesPerm {td : TypeDecls} {gs : Globals}
    {threads manager : Value} {ordered : List Value}
    (hDeclares : Model.Declares td gs)
    (hThreadsWF : CommentThreads.WellFormed td threads)
    (hManagerWF : CommentManager.WellFormed td manager)
    (h : CommentThreads.toThreadsOrdered.Apply td gs [threads, manager] (.list ordered)) :
    ∃ kvs, threads.field? "locationRoots" = some (.hashmap kvs) ∧
      (ordered.map (·.field? "value")).Perm ((KeyValues.listItems kvs).map some) := by
  obtain ⟨-, -, hbody⟩ := h
  obtain ⟨groups, tss, _cb, _cg, _ps, _body, hcall, hfn, hflen, hfev, hres⟩ :=
    Eval.listFlatMap_inv hbody
  obtain ⟨rfl, rfl, rfl, rfl⟩ : _ ∧ _ ∧ _ ∧ _ := by
    simpa [lgtm_env, Value.closure.injEq] using Eval.lam_inv hfn
  obtain rfl : ordered = tss.flatten := by simpa using hres
  -- the groups are what the call to `asAlist` returned
  obtain ⟨vs, hvlen, hvev, happly⟩ :=
    FuncDecl.apply_of_eval_app
      (by simpa [lgtm_env, CommentThreads.toThreadsOrdered] using hDeclares.asAlist)
      (by simp [lgtm_env, CommentThreads.toThreadsOrdered]) hcall
  obtain rfl : vs = [threads, manager] := Eval.Yields.eq_of_args hvev hvlen
    (.cons (.varRef (by simp [lgtm_env, CommentThreads.toThreadsOrdered]))
      (.cons (.varRef (by simp [lgtm_env, CommentThreads.toThreadsOrdered])) .nil))
  simp [lgtm_env] at happly
  obtain ⟨kvs, hfield, hperm⟩ :=
    CommentThreads.asAlist.valuesPerm hDeclares hThreadsWF hManagerWF happly
  -- each group's threads are the list run together at its position
  have hgroups : (groups.flatMap (tupleSecondMap (·.field? "value"))).Perm
      (tss.flatMap (List.map (·.field? "value"))) := by
    refine flatMap_perm_of_zip hflen fun p hp => .of_eq ?_
    obtain ⟨tvs, hscrut, hidx⟩ := Eval.tupleGet_inv (hfev _ hp)
    have htvs := Eval.varRef_inv hscrut
    simp [lgtm_env] at htvs
    rw [htvs]
    simp [tupleSecondMap, hidx]
  refine ⟨kvs, hfield, ?_⟩
  rw [List.map_flatten, ← List.flatMap_def]
  exact hgroups.symm.trans hperm

/-- No thread root appears twice in `toThreadsOrdered`: the `value`s of the threads it returns are
duplicate-free.

Stated over a list of roots read off the threads, as `CommentThread.linearize_refsNodup` is over
refs, since a search comparing `thread.value`s is what this is for. -/
theorem CommentThreads.toThreadsOrdered.rootsNodup {td : TypeDecls} {gs : Globals}
    {threads manager : Value} {ordered roots : List Value}
    (hDeclares : Model.Declares td gs)
    (hThreadsWF : CommentThreads.WellFormed td threads)
    (hManagerWF : CommentManager.WellFormed td manager)
    (h : CommentThreads.toThreadsOrdered.Apply td gs [threads, manager] (.list ordered))
    (hlen : ordered.length = roots.length)
    (hroots : ∀ p ∈ ordered.zip roots, p.1.field? "value" = some p.2) :
    roots.Nodup := by
  obtain ⟨kvs, hfield, hperm⟩ :=
    CommentThreads.toThreadsOrdered.valuesPerm hDeclares hThreadsWF hManagerWF h
  have hall : (roots.map some).Perm ((KeyValues.listItems kvs).map some) := by
    rw [← map_eq_map_of_zip (f := (·.field? "value")) (g := some) hlen hroots]
    exact hperm
  exact List.Pairwise.of_map some (fun _ _ h hab => h (congrArg some hab))
    (hall.nodup_iff.mpr ((hThreadsWF.rootsNodup kvs hfield).map some fun _ _ h heq => h (Option.some.inj heq)))

/-- Every thread `toThreadsOrdered` returns has a root, and it is a `CommentRef`: it is one of the
refs `locationRoots` records, which typing says are `CommentRef`s. -/
theorem CommentThreads.toThreadsOrdered.value_hasType {td : TypeDecls} {gs : Globals}
    {threads manager : Value} {ordered : List Value}
    (hDeclares : Model.Declares td gs)
    (hThreadsWF : CommentThreads.WellFormed td threads)
    (hManagerWF : CommentManager.WellFormed td manager)
    (h : CommentThreads.toThreadsOrdered.Apply td gs [threads, manager] (.list ordered)) :
    ∀ t ∈ ordered, ∃ r, t.field? "value" = some r ∧ r.HasType td (.struct "CommentRef") := by
  obtain ⟨kvs, hfield, hperm⟩ :=
    CommentThreads.toThreadsOrdered.valuesPerm hDeclares hThreadsWF hManagerWF h
  obtain ⟨m, hm, hmTy⟩ := Value.hasType_field hThreadsWF.hasType hDeclares.commentThreads
    (f := "locationRoots") (t := .hashmap (.ind "ThreadLocation") (.list (.struct "CommentRef"))) rfl
  obtain rfl : m = .hashmap kvs := Option.some.inj (hm.symm.trans hfield)
  intro t ht
  obtain ⟨r, hr, hrt⟩ := List.mem_map.mp
    (hperm.subset (List.mem_map_of_mem (f := (·.field? "value")) ht))
  refine ⟨r, hrt.symm, ?_⟩
  obtain ⟨p, hp, hrp⟩ := List.mem_flatMap.mp hr
  cases hmTy with
  | hashmap _ hv =>
    have hpTy := hv p hp
    obtain ⟨vs, hvs, hvsTy⟩ := Value.eq_list_of_hasType hpTy
    rw [hvs] at hrp
    exact hvsTy r hrp
end
