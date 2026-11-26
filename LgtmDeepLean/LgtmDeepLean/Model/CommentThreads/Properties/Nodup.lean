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

end
