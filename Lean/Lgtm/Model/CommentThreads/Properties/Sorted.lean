module

public import Lgtm.Lang.Eval.Yields
public import Lgtm.Lang.Progress
public import Lgtm.Lang.Value
public import Lgtm.Model.Basic.WellFormed
public import Lgtm.Model.CommentManager.Properties
public import Lgtm.Model.CommentThreads.Operations
public import Lgtm.Model.Program
meta import Lgtm.Lang.Guarantee

/-! # The order `CommentThreads.toThreadsOrdered` returns threads in

Each location's threads form a contiguous run of the result, in timestamp order.  Also: calls to
`linearize` and `linearizeWithDepth` on a registered node have a value and never go wrong.

Theorems take `Model.Declares` [ref:model_declares] and the `WellFormed` invariants, which let a
thread node's `value` resolve back to the comment whose timestamp ordered it. -/

@[expose] public section

/-! ## Sortedness

Stated over `Int`s, since `Value.cmp?` on `int`s is Lean's `≤` (`Value.le?_int`). -/

/-- Each value is at most everything after it. -/
def listIsSortedPredicate (values : List Int) : Prop :=
  match values with
  | [] => True
  | v :: rest => rest.all (fun other => decide (v ≤ other)) ∧ listIsSortedPredicate rest

theorem listIsSortedPredicate_iff_pairwise (l : List Int) :
    listIsSortedPredicate l ↔ l.Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [listIsSortedPredicate]
  | cons a l ih => simp [listIsSortedPredicate, ih]

/-- The `Int` a key carries, or junk.  Total because `List.map_mergeSort` needs a function; the junk
is unreachable since keys are `int`s (`CommentManager.timestampIsInt`). -/
private def keyInt (p : Value × Value) : Int :=
  match p.2 with
  | .int i => i
  | _ => 0

/-- A key-sort over `int` keys leaves the keys sorted.

`Value.le?` is neither transitive nor total over all values, so the comparison is transferred to
the keys' `Int`s via `List.map_mergeSort`. -/
private theorem pairwise_keyInt_sortByKey {vks : List (Value × Value)}
    (hint : ∀ p ∈ vks, ∃ i : Int, p.2 = .int i) :
    ((Value.sortByKey vks).map keyInt).Pairwise (· ≤ ·) := by
  have hagree : ∀ a ∈ vks, ∀ b ∈ vks,
      (Value.le? a.2 b.2 == some true) = decide (keyInt a ≤ keyInt b) := by
    intro a ha b hb
    obtain ⟨i, hi⟩ := hint a ha
    obtain ⟨j, hj⟩ := hint b hb
    simp [keyInt, hi, hj]
  rw [Value.sortByKey, List.map_mergeSort (s := fun a b => decide (a ≤ b)) hagree]
  have := List.pairwise_mergeSort (le := fun a b : Int => decide (a ≤ b))
    (fun a b c hab hbc => by simp only [decide_eq_true_eq] at hab hbc ⊢; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) (vks.map keyInt)
  simpa using this

/-! ## Helpers over lists -/

/-- A list splits at the first element the predicate accepts, as `Eval.listFindIndex_some_intro`
asks.  Classical, since the predicate is not assumed decidable. -/
theorem exists_first_of_mem {α : Type} {l : List α} (P : α → Prop) {x : α} (hx : x ∈ l)
    (hP : P x) : ∃ pre w post, l = pre ++ w :: post ∧ (∀ u ∈ pre, ¬P u) ∧ P w := by
  classical
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    by_cases hPa : P a
    · exact ⟨[], a, l, rfl, by simp, hPa⟩
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact absurd hP hPa
      · obtain ⟨pre, w, post, rfl, hpre, hw⟩ := ih hx'
        refine ⟨a :: pre, w, post, by simp, fun u hu => ?_, hw⟩
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact hPa
        · exact hpre u hu'

/-- A list that is one of the pieces being run together is a contiguous run of the result. -/
private theorem infix_flatten_of_mem {α : Type} {l : List α} {ls : List (List α)} (h : l ∈ ls) :
    l <:+: ls.flatten := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem h
  exact ⟨s.flatten, t.flatten, by simp⟩

/-- Converse of `List.of_mem_zip` for equal-length lists; reads a per-element `Eval` premise stated
over a zip at one element. -/
theorem exists_mem_zip_of_mem_left {α β : Type} {as : List α} {bs : List β}
    (hlen : as.length = bs.length) {a : α} (ha : a ∈ as) : ∃ b, (a, b) ∈ as.zip bs := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  have hi' : i < bs.length := by omega
  exact ⟨bs[i], List.mem_zip_of_getElem? (List.getElem?_eq_getElem hi)
    (List.getElem?_eq_getElem hi')⟩

theorem exists_mem_zip_of_mem_right {α β : Type} {as : List α} {bs : List β}
    (hlen : as.length = bs.length) {b : β} (hb : b ∈ bs) : ∃ a, (a, b) ∈ as.zip bs := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
  have hi' : i < as.length := by omega
  exact ⟨as[i], List.mem_zip_of_getElem? (List.getElem?_eq_getElem hi')
    (List.getElem?_eq_getElem hi)⟩

/-- Turns a pointwise existential into a list of witnesses zipped with the input, the form of the
per-element premise of `Eval` rules.  Needed when constructing derivations. -/
theorem exists_zip_of_forall_exists {α β : Type} {l : List α} {P : α → β → Prop}
    (h : ∀ x ∈ l, ∃ y, P x y) : ∃ ys, l.length = ys.length ∧ ∀ p ∈ l.zip ys, P p.1 p.2 := by
  induction l with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons x xs ih =>
    obtain ⟨y, hy⟩ := h x (by simp)
    obtain ⟨ys, hlen, hall⟩ := ih fun x' hx' => h x' (by simp [hx'])
    refine ⟨y :: ys, by simpa using hlen, fun p hp => ?_⟩
    rcases (by simpa using hp : p = (x, y) ∨ p ∈ xs.zip ys) with rfl | hp'
    · exact hy
    · exact hall p hp'


/-! ## Comparing two comment refs

`Value.beq?` is partial, and comparability of a type does not in general imply it answers (see
`Progress.lean`).  For `CommentRef` it does, since its only field is a `string`. -/

/-- A value typed as a `CommentRef` is one field holding one string.  Unlike
`Value.eq_struct_of_hasType`, this also rules out a duplicate binding, which would make
`Value.beq?` fail. -/
private theorem CommentRef.eq_of_hasType {td : TypeDecls} {v : Value}
    (hd : td.ss.lookup "CommentRef" = some CommentRef)
    (hv : v.HasType td (.struct "CommentRef")) :
    ∃ s : String, v = .struct "CommentRef" [("id", .string s)] := by
  obtain ⟨fvs, rfl⟩ := Value.eq_struct_of_hasType hv
  obtain ⟨sd, hsd, hnames, htys, -⟩ := Value.hasType_struct_iff.mp hv
  clear hv
  obtain rfl : sd = CommentRef := Option.some.inj (hsd.symm.trans hd)
  have hfst : fvs.map Prod.fst = ["id"] := List.perm_singleton.mp hnames
  obtain ⟨⟨f, w⟩, rfl⟩ := List.length_eq_one_iff.mp (by simpa using congrArg List.length hfst)
  obtain rfl : f = "id" := by simpa using hfst
  obtain ⟨s, rfl⟩ := Value.hasType_string_iff.mp (htys "id" .string w rfl rfl)
  exact ⟨s, rfl⟩

/-- Comparing two `CommentRef`s answers, and the answer is whether they are equal. -/
theorem CommentRef.beq?_eq_some {td : TypeDecls} {a b : Value}
    (hd : td.ss.lookup "CommentRef" = some CommentRef)
    (ha : a.HasType td (.struct "CommentRef")) (hb : b.HasType td (.struct "CommentRef")) :
    ∃ x, Value.beq? a b = some x ∧ (x = true ↔ a = b) := by
  obtain ⟨s, rfl⟩ := CommentRef.eq_of_hasType hd ha
  obtain ⟨t, rfl⟩ := CommentRef.eq_of_hasType hd hb
  refine ⟨s == t, by simp [Value.beq?, Value.beqFields?, FieldValues.extract?], ?_⟩
  simp

/-! ## Every location's threads

`asAlist` passes each location's root comments to `sortThreadLists`, then sorts the results by
location.  That sort only permutes, so every group is a `sortThreadLists` result. -/

theorem CommentThreads.asAlist.sortThreadLists_apply_of_mem {td : TypeDecls} {gs : Globals}
    {threads manager : Value} {groups : List Value}
    (hDeclares : Model.Declares td gs)
    (h : CommentThreads.asAlist.Apply td gs [threads, manager] (.list groups)) :
    ∀ group ∈ groups, ∃ loc roots, CommentManager.ContainsComments manager roots ∧
      CommentThreads.asAlist.sortThreadLists.Apply td gs
        [threads, manager, .tuple [loc, .list roots]] group := by
  obtain ⟨-, -, hbody⟩ := h
  obtain ⟨refToComment, hrefLam, hbody⟩ := Eval.let_inv hbody
  obtain ⟨lookupCommentForRef, hlookupLam, hbody⟩ := Eval.let_inv hbody
  obtain ⟨locatedRootComments, hlrc, hbody⟩ := Eval.let_inv hbody
  obtain ⟨sortAtLocation, hsortLam, hbody⟩ := Eval.let_inv hbody
  obtain ⟨threadsSorted, htsl, hbody⟩ := Eval.let_inv hbody
  obtain rfl := Eval.lam_inv hrefLam
  obtain rfl := Eval.lam_inv hlookupLam
  obtain rfl := Eval.lam_inv hsortLam
  -- The sort by location rearranges and nothing else, so a group is one of the calls' answers.
  obtain ⟨lts, cmp, hlts, hgroups⟩ := Eval.listSortBy_inv hbody
  have hltsv := Eval.varRef_inv hlts
  simp [lgtm_env] at hltsv
  subst hltsv
  obtain rfl : groups = Value.sortWith cmp lts := by simpa using hgroups
  -- The threads at each location are what the call to `sortThreadLists` returned.
  obtain ⟨lrc, lts', _cb, _cg, _ps, _body, hlrcv, hsortFn, hslen, hsev, hlts'⟩ :=
    Eval.listMap_inv htsl
  obtain rfl : lts = lts' := by simpa using hlts'
  have hlrcvv := Eval.varRef_inv hlrcv
  have hsortFnv := Eval.varRef_inv hsortFn
  simp [lgtm_env] at hlrcvv hsortFnv
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hsortFnv
  subst hlrcvv
  -- Each of those lists of root comments was read out of the manager.
  obtain ⟨entries, lrc', _cb, _cg, _ps, _body, hentries, hlookupFn, helen, hlev, hlrc'⟩ :=
    Eval.listMap_inv hlrc
  obtain rfl : lrc = lrc' := by simpa using hlrc'
  have hlookupFnv := Eval.varRef_inv hlookupFn
  simp [lgtm_env] at hlookupFnv
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hlookupFnv
  have hcomments : ∀ p ∈ entries.zip lrc, ∃ loc roots, p.2 = .tuple [loc, .list roots] ∧
      CommentManager.ContainsComments manager roots := by
    intro p hp
    obtain ⟨locv, hlocv, hentry⟩ := Eval.let_inv (hlev p hp)
    obtain ⟨atLoc, hatLoc, hentry⟩ := Eval.let_inv hentry
    obtain ⟨comments, hmapComments, hentry⟩ := Eval.let_inv hentry
    -- the comments at this location, one per ref, each read out of the manager
    obtain ⟨refs, cs, _cb, _cg, _ps, _body, hrefs, hcFn, hclen, hcev, rfl⟩ :=
      Eval.listMap_inv hmapComments
    have hcFnv := Eval.varRef_inv hcFn
    simp [lgtm_env] at hcFnv
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hcFnv
    have hmanagerComments : CommentManager.ContainsComments manager cs := by
      intro c hc
      obtain ⟨ref, hpair⟩ := exists_mem_zip_of_mem_right hclen hc
      obtain ⟨w, hcall, hbound⟩ := Eval.optionMatch_unreachable_inv (hcev _ hpair)
      have hw := Eval.varRef_inv hbound
      simp [lgtm_env] at hw
      subst hw
      obtain ⟨vs, hvlen, hvev, happly⟩ :=
        FuncDecl.apply_of_eval_app
          (by simpa [lgtm_env, CommentThreads.asAlist] using hDeclares.get)
          (by simp [lgtm_env, CommentThreads.asAlist]) hcall
      obtain rfl : vs = [manager, ref] := Eval.Yields.eq_of_args hvev hvlen
        (.cons (.varRef (by simp [lgtm_env, CommentThreads.asAlist]))
          (.cons (.varRef (by simp [lgtm_env, CommentThreads.asAlist])) .nil))
      exact ⟨ref, CommentManager.get.eq_get? happly⟩
    -- and the pair this location contributes is that location beside them
    obtain ⟨tvs, htvs, htlen, htev⟩ := Eval.tupleNew_inv hentry
    obtain rfl : tvs = [locv, .list cs] := Eval.Yields.eq_of_args htev htlen
      (.cons (.varRef (by simp [lgtm_env])) (.cons (.varRef (by simp [lgtm_env])) .nil))
    exact ⟨locv, cs, htvs, hmanagerComments⟩
  -- The group, its location, and the comments it came from.
  intro group hgroup
  obtain ⟨entry, hpair⟩ :=
    exists_mem_zip_of_mem_right hslen (Value.mem_sortWith.mp hgroup)
  obtain ⟨locatedThreads, hlpair⟩ := exists_mem_zip_of_mem_right helen (List.of_mem_zip hpair).1
  obtain ⟨loc, roots, rfl, hroots⟩ := hcomments _ hlpair
  obtain ⟨vs, hvlen, hvev, happly⟩ :=
    FuncDecl.apply_of_eval_app
      (by simpa [lgtm_env, CommentThreads.asAlist] using hDeclares.sortThreadLists)
      (by simp [lgtm_env, CommentThreads.asAlist]) (hsev _ hpair)
  obtain rfl : vs = [threads, manager, .tuple [loc, .list roots]] :=
    Eval.Yields.eq_of_args hvev hvlen
      (.cons (.varRef (by simp [lgtm_env, CommentThreads.asAlist]))
        (.cons (.varRef (by simp [lgtm_env, CommentThreads.asAlist]))
          (.cons (.varRef (by simp [lgtm_env, CommentThreads.asAlist])) .nil)))
  exact ⟨loc, roots, hroots, by simpa [lgtm_env, CommentThreads.asAlist] using happly⟩


/-! ## One location's threads

`sortThreadLists` sorts a location's root comments by timestamp, then replaces each by its thread
node.  Well-formedness of `threads` maps a node back to its ref, and of `manager` maps the ref back
to the comment whose timestamp was the key. -/

theorem CommentThreads.asAlist.sortThreadLists.isSortedByTimestamp {td : TypeDecls} {gs : Globals}
    {threads manager loc : Value} {roots : List Value} {result : Value}
    (hDeclares : Model.DeclaresTypes td)
    (hThreadsWF : CommentThreads.WellFormed td threads)
    (hManagerWF : CommentManager.WellFormed td manager)
    (hroots : CommentManager.ContainsComments manager roots)
    (h : CommentThreads.asAlist.sortThreadLists.Apply td gs
      [threads, manager, .tuple [loc, .list roots]] result) :
    ∃ ts stamps, result = .tuple [loc, .list ts] ∧ ts.length = stamps.length ∧
      (∀ p ∈ ts.zip stamps, CommentManager.rootTimestamp? manager p.1 = some p.2) ∧
      listIsSortedPredicate stamps := by
  obtain ⟨-, -, hbody⟩ := h
  obtain ⟨sortedRoots, hsort, hbody⟩ := Eval.let_inv hbody
  obtain ⟨lookupFn, hlookupFn, hbody⟩ := Eval.let_inv hbody
  obtain ⟨sortedThreads, hmap, hbody⟩ := Eval.let_inv hbody
  -- The list being sorted is the location's root comments.
  obtain ⟨vs, ks, _cb, _cg, _ps, _keyBody, hlist, hfun, hklen, hkeys, rfl⟩ :=
    Eval.listSortOn_inv hsort
  obtain ⟨tvs, hscrut, hget⟩ := Eval.tupleGet_inv hlist
  have htvs := Eval.varRef_inv hscrut
  simp [lgtm_env, CommentThreads.asAlist.sortThreadLists] at htvs
  subst htvs
  obtain rfl : roots = vs := by simpa using hget
  -- Each key is the timestamp its comment records, so each key is an `int`.
  obtain ⟨rfl, rfl, rfl, rfl⟩ : _ ∧ _ ∧ _ ∧ _ := by
    simpa [lgtm_env, Value.closure.injEq] using Eval.lam_inv hfun
  have hkeyField : ∀ p ∈ roots.zip ks, p.1.field? "createdTimestamp" = some p.2 := by
    intro p hp
    obtain ⟨_n, _fvs, hc, hf⟩ := Eval.structGet_inv (hkeys p hp)
    have hlc := Eval.varRef_inv hc
    simp [lgtm_env] at hlc
    rw [hlc]
    simpa [Value.field?] using hf
  have hkeyInt : ∀ p ∈ roots.zip ks, ∃ i : Int, p.2 = .int i := by
    intro p hp
    obtain ⟨ref, href⟩ := hroots p.1 (List.of_mem_zip hp).1
    obtain ⟨i, hi⟩ := CommentManager.timestampIsInt hDeclares hManagerWF href
    exact ⟨i, by simpa using (hkeyField p hp).symm.trans hi⟩
  -- Each sorted comment was replaced by the node its ref resolves to.
  obtain ⟨sr, ts, _cb, _cg, _ps, _mapBody, hsr, hfn, hmlen, hmev, rfl⟩ := Eval.listMap_inv hmap
  obtain rfl := Eval.lam_inv hlookupFn
  have hsrv := Eval.varRef_inv hsr
  have hfnv := Eval.varRef_inv hfn
  simp [lgtm_env, CommentThreads.asAlist.sortThreadLists] at hsrv hfnv
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hfnv
  subst hsrv
  have hnode : ∀ p ∈ ((Value.sortByKey (roots.zip ks)).map Prod.fst).zip ts,
      ∃ ref, p.1.field? "ref" = some ref ∧ CommentThreads.node? threads ref = some p.2 := by
    intro p hp
    obtain ⟨node, hscrut, hthread⟩ := Eval.optionMatch_unreachable_inv (hmev p hp)
    obtain ⟨kvs, ref, hm, hk, hlookup⟩ := Eval.hashmapGet_inv hscrut
    obtain ⟨_tn, _tfvs, ht, hcn⟩ := Eval.structGet_inv hm
    obtain ⟨_cn, _cfvs, hc, hcr⟩ := Eval.structGet_inv hk
    have hlt := Eval.varRef_inv ht
    have hlc := Eval.varRef_inv hc
    have hlth := Eval.varRef_inv hthread
    simp [lgtm_env] at hlt hlc hlth
    subst hlt
    subst hlth
    exact ⟨ref, by rw [hlc]; simpa [Value.field?] using hcr,
      by simp [CommentThreads.node?, Value.lookupField?, Value.field?, hcn, hlookup]⟩
  -- What comes back is the location beside those threads.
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
  -- The threads are as many as the sorted pairs, and the key of each pair is its thread's timestamp.
  refine ⟨ts, (Value.sortByKey (roots.zip ks)).map keyInt, rfl, by simpa using hmlen.symm,
    fun p hp => ?_, (listIsSortedPredicate_iff_pairwise _).mpr (pairwise_keyInt_sortByKey hkeyInt)⟩
  obtain ⟨thread, stamp⟩ := p
  obtain ⟨i, hpi⟩ := List.mem_iff_getElem?.mp hp
  obtain ⟨hti, hsi⟩ := List.getElem?_zip_eq_some.mp hpi
  obtain ⟨c, key, hq, rfl⟩ : ∃ c key, (Value.sortByKey (roots.zip ks))[i]? = some (c, key) ∧
      keyInt (c, key) = stamp := by simpa using hsi
  obtain ⟨ref, href, hnoderef⟩ := hnode (c, thread) (List.mem_zip_of_getElem? (by simp [hq]) hti)
  -- The node names the ref it is bound to, and that ref names the comment the key was read off.
  have hmem : (c, key) ∈ roots.zip ks := Value.mem_sortByKey.mp (List.mem_of_getElem? hq)
  have hget : CommentManager.get? manager ref = some c := by
    obtain ⟨ref', href'⟩ := hroots c (List.of_mem_zip hmem).1
    obtain rfl : ref' = ref := by
      simpa [href] using (hManagerWF.refMatchesKey ref' c href').symm
    exact href'
  obtain ⟨i', hi'⟩ := CommentManager.timestampIsInt hDeclares hManagerWF hget
  obtain rfl : key = .int i' := by simpa using (hkeyField (c, key) hmem).symm.trans hi'
  simp [CommentManager.rootTimestamp?, hThreadsWF.rootMatchesKey ref thread hnoderef, hget, hi',
    keyInt]

/-- Every group `asAlist` produces is a location's threads in timestamp order. -/
theorem CommentThreads.asAlist.threadLocationsSortedByTimestamp {td : TypeDecls} {gs : Globals}
    {threads manager : Value} {groups : List Value}
    (hDeclares : Model.Declares td gs)
    (hThreadsWF : CommentThreads.WellFormed td threads)
    (hManagerWF : CommentManager.WellFormed td manager)
    (h : CommentThreads.asAlist.Apply td gs [threads, manager] (.list groups)) :
    ∀ group ∈ groups, ∃ loc ts stamps, group = .tuple [loc, .list ts] ∧
      ts.length = stamps.length ∧
      (∀ p ∈ ts.zip stamps, CommentManager.rootTimestamp? manager p.1 = some p.2) ∧
      listIsSortedPredicate stamps := by
  intro group hgroup
  obtain ⟨loc, roots, hroots, happly⟩ :=
    CommentThreads.asAlist.sortThreadLists_apply_of_mem hDeclares h group hgroup
  obtain ⟨ts, stamps, hgeq, hlen, hstamps, hsorted⟩ :=
    CommentThreads.asAlist.sortThreadLists.isSortedByTimestamp hDeclares.toDeclaresTypes
      hThreadsWF hManagerWF
      hroots happly
  exact ⟨loc, ts, stamps, hgeq, hlen, hstamps, hsorted⟩

/-! ## The whole list

`toThreadsOrdered` concatenates the groups, so each group is a contiguous, sorted run of the
result. -/

theorem CommentThreads.toThreadsOrdered.groupsAreSorted {td : TypeDecls} {gs : Globals}
    {threads manager : Value} {ordered : List Value}
    (hDeclares : Model.Declares td gs)
    (hThreadsWF : CommentThreads.WellFormed td threads)
    (hManagerWF : CommentManager.WellFormed td manager)
    (h : CommentThreads.toThreadsOrdered.Apply td gs [threads, manager] (.list ordered)) :
    ∃ groups, CommentThreads.asAlist.Apply td gs [threads, manager] (.list groups) ∧
      ∀ group ∈ groups, ∃ loc ts stamps, group = .tuple [loc, .list ts] ∧
        ts.IsInfix ordered ∧ ts.length = stamps.length ∧
        (∀ p ∈ ts.zip stamps, CommentManager.rootTimestamp? manager p.1 = some p.2) ∧
        listIsSortedPredicate stamps := by
  obtain ⟨-, -, hbody⟩ := h
  obtain ⟨groups, tss, _cb, _cg, _ps, _body, hcall, hfn, hflen, hfev, hres⟩ :=
    Eval.listFlatMap_inv hbody
  obtain ⟨rfl, rfl, rfl, rfl⟩ : _ ∧ _ ∧ _ ∧ _ := by
    simpa [lgtm_env, Value.closure.injEq] using Eval.lam_inv hfn
  obtain rfl : ordered = tss.flatten := by simpa using hres
  -- The groups are what the call to `asAlist` returned.
  obtain ⟨vs, hvlen, hvev, happly⟩ :=
    FuncDecl.apply_of_eval_app
      (by simpa [lgtm_env, CommentThreads.toThreadsOrdered] using hDeclares.asAlist)
      (by simp [lgtm_env, CommentThreads.toThreadsOrdered]) hcall
  obtain rfl : vs = [threads, manager] := Eval.Yields.eq_of_args hvev hvlen
    (.cons (.varRef (by simp [lgtm_env, CommentThreads.toThreadsOrdered]))
      (.cons (.varRef (by simp [lgtm_env, CommentThreads.toThreadsOrdered])) .nil))
  simp [lgtm_env] at happly
  refine ⟨groups, happly, fun group hgroup => ?_⟩
  obtain ⟨loc, ts, stamps, rfl, hlen, hstamps, hsorted⟩ :=
    CommentThreads.asAlist.threadLocationsSortedByTimestamp hDeclares
      hThreadsWF hManagerWF happly group hgroup
  -- And the group's own threads are one of the lists being run together.
  obtain ⟨l, hpair⟩ := exists_mem_zip_of_mem_left hflen hgroup
  obtain ⟨tvs, hscrut, hidx⟩ := Eval.tupleGet_inv (hfev _ hpair)
  have htvs := Eval.varRef_inv hscrut
  simp [lgtm_env] at htvs
  subst htvs
  obtain rfl : ts = l := by simpa using hidx
  exact ⟨loc, ts, stamps, rfl, infix_flatten_of_mem (List.of_mem_zip hpair).2, hlen, hstamps,
    hsorted⟩

/-! ## The model's own table

The theorem above instantiated at `modelProgram` [ref:model_declares]. -/

theorem CommentThreads.toThreadsOrdered.groupsAreSorted_modelProgram {threads manager : Value}
    {ordered : List Value}
    (hThreadsWF : CommentThreads.WellFormed modelProgram.typeDecls threads)
    (hManagerWF : CommentManager.WellFormed modelProgram.typeDecls manager)
    (h : modelProgram.Apply "CommentThreads.toThreadsOrdered" [threads, manager] (.list ordered)) :
    ∃ groups,
      CommentThreads.asAlist.Apply modelProgram.typeDecls modelProgram.globals [threads, manager]
        (.list groups) ∧
      ∀ group ∈ groups, ∃ loc ts stamps, group = .tuple [loc, .list ts] ∧
        ts.IsInfix ordered ∧ ts.length = stamps.length ∧
        (∀ p ∈ ts.zip stamps, CommentManager.rootTimestamp? manager p.1 = some p.2) ∧
        listIsSortedPredicate stamps := by
  obtain ⟨d, hd, happly⟩ := h
  obtain rfl : CommentThreads.toThreadsOrdered = d := by
    simpa using (show modelProgram.lookup "CommentThreads.toThreadsOrdered" =
      some CommentThreads.toThreadsOrdered from rfl).symm.trans hd
  exact CommentThreads.toThreadsOrdered.groupsAreSorted Model.declares_modelProgram
    hThreadsWF hManagerWF happly

/-- Inversion of a `linearize` call: the node's comment, then one run per child (in some sorted
order), each the result of the recursive call. -/
theorem CommentThread.linearize.apply_inv_shape {td : TypeDecls} {gs : Globals}
    {threads manager thread : Value} {comments : List Value}
    (hDeclares : Model.Declares td gs)
    (h : CommentThread.linearize.Apply td gs
      [threads, manager, thread] (.list comments)) :
    ∃ root c childRefs cmp lists, thread.field? "value" = some root ∧
      CommentManager.get? manager root = some c ∧
      thread.field? "children" = some (.list childRefs) ∧
      comments = c :: lists.flatten ∧
      (Value.sortWith cmp childRefs).length = lists.length ∧
      ∀ p ∈ (Value.sortWith cmp childRefs).zip lists, ∃ node,
        CommentThreads.node? threads p.1 = some node ∧
        CommentThread.linearize.Apply td gs [threads, manager, node] (.list p.2) := by
  obtain ⟨-, -, hbody⟩ := h
  obtain ⟨expectComment, hexpectLam, hbody⟩ := Eval.let_inv hbody
  obtain ⟨comparisonFunction, hcmpLam, hbody⟩ := Eval.let_inv hbody
  obtain ⟨sortedChildren, hsort, hbody⟩ := Eval.let_inv hbody
  obtain rfl := Eval.lam_inv hexpectLam
  obtain rfl := Eval.lam_inv hcmpLam
  cases hbody with
  | ECons _ _ hhead htail =>
    -- The head of the list is the thread's own comment, read out of the manager.
    cases hhead with
    | @EApp _env _cb _cg _ps _lbody argVals v _ _ hf hlen hargs _ hcbody =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ : _ ∧ _ ∧ _ ∧ _ := by
        simpa [lgtm_env, Value.closure.injEq] using Eval.varRef_inv hf
      obtain ⟨root, rfl⟩ := List.length_eq_one_iff.mp (by simpa using hlen.symm)
      obtain ⟨_tn, _tfvs, hthreadRef, hvalue⟩ :=
        Eval.structGet_inv
          (hargs ((Expression.varRef "thread").structGet "value", root) (by simp))
      have hthreadEq := Eval.varRef_inv hthreadRef
      simp [lgtm_env, CommentThread.linearize] at hthreadEq
      have hrootField : thread.field? "value" = some root := by
        rw [hthreadEq]; simpa [Value.field?] using hvalue
      -- The comment that ref names is the one the manager has under it.
      obtain ⟨c, hcall, hbound⟩ := Eval.optionMatch_unreachable_inv hcbody
      have hcv := Eval.varRef_inv hbound
      simp [lgtm_env] at hcv
      subst hcv
      obtain ⟨vs, hvlen, hvev, hgetApply⟩ :=
        FuncDecl.apply_of_eval_app
          (by simpa [lgtm_env, CommentThread.linearize] using hDeclares.get)
          (by simp [lgtm_env, CommentThread.linearize]) hcall
      obtain rfl : vs = [manager, root] := Eval.Yields.eq_of_args hvev hvlen
        (.cons (.varRef (by simp [lgtm_env, CommentThread.linearize]))
          (.cons (.varRef (by simp [lgtm_env, CommentThread.linearize])) .nil))
      -- The rest of the list is one run per child, each the list that child's own call returned.
      obtain ⟨refs, lists, _fcb, _fcg, _fps, _fbody, hrefs, hfn, hflen, hfev, hlists⟩ :=
        Eval.listFlatMap_inv htail
      simp only [Value.list.injEq] at hlists
      subst hlists
      have hrefsv := Eval.varRef_inv hrefs
      simp [lgtm_env] at hrefsv
      obtain ⟨childRefs, cmp, hchildren, hsorted⟩ := Eval.listSortBy_inv hsort
      subst hrefsv
      obtain rfl : refs = Value.sortWith cmp childRefs := by simpa using hsorted
      obtain ⟨_cn, _cfvs, hthreadRef', hchildField⟩ := Eval.structGet_inv hchildren
      have hthreadEq' := Eval.varRef_inv hthreadRef'
      simp [lgtm_env, CommentThread.linearize] at hthreadEq'
      obtain ⟨rfl, rfl, rfl, rfl⟩ : _ ∧ _ ∧ _ ∧ _ := by
        simpa [lgtm_env, Value.closure.injEq] using Eval.lam_inv hfn
      refine ⟨root, c, childRefs, cmp, lists, hrootField, CommentManager.get.eq_get? hgetApply,
        by rw [hthreadEq']; simpa [Value.field?] using hchildField, rfl, hflen,
        fun ⟨r, cs⟩ hpair => ?_⟩
      obtain ⟨node, hscrut, hreccall⟩ := Eval.optionMatch_unreachable_inv (hfev _ hpair)
      obtain ⟨kvs, vk, hm, hk, hlookup⟩ := Eval.hashmapGet_inv hscrut
      obtain ⟨_nn, _nfvs, hthreadsRef, hnodes⟩ := Eval.structGet_inv hm
      have hthreadsEq := Eval.varRef_inv hthreadsRef
      have hvk := Eval.varRef_inv hk
      simp [lgtm_env, CommentThread.linearize] at hthreadsEq hvk
      subst hvk
      have hnode : CommentThreads.node? threads r = some node := by
        rw [hthreadsEq]
        simp [CommentThreads.node?, Value.lookupField?, Value.field?, hnodes, hlookup]
      -- And that run is what the recursive call on the child's node returned.
      obtain ⟨rvs, hrvlen, hrvev, hrapply⟩ :=
        FuncDecl.apply_of_eval_app
          (by simpa [lgtm_env, CommentThread.linearize] using hDeclares.linearize)
          (by simp [lgtm_env, CommentThread.linearize]) hreccall
      obtain rfl : rvs = [threads, manager, node] := Eval.Yields.eq_of_args hrvev hrvlen
        (.cons (.varRef (by simp [lgtm_env, CommentThread.linearize]))
          (.cons (.varRef (by simp [lgtm_env, CommentThread.linearize]))
            (.cons (.varRef (by simp [lgtm_env, CommentThread.linearize])) .nil)))
      exact ⟨node, hnode, hrapply⟩

/-- Like the above, but forgetting the order of the runs (via `Value.mem_sortWith`). -/
theorem CommentThread.linearize.apply_inv {td : TypeDecls} {gs : Globals}
    {threads manager thread : Value} {comments : List Value}
    (hDeclares : Model.Declares td gs)
    (h : CommentThread.linearize.Apply td gs
      [threads, manager, thread] (.list comments)) :
    ∃ root c childRefs, thread.field? "value" = some root ∧
      CommentManager.get? manager root = some c ∧ c ∈ comments ∧
      thread.field? "children" = some (.list childRefs) ∧
      ∀ r ∈ childRefs, ∃ node cs, CommentThreads.node? threads r = some node ∧
        CommentThread.linearize.Apply td gs
          [threads, manager, node] (.list cs) ∧ ∀ x ∈ cs, x ∈ comments := by
  obtain ⟨root, c, childRefs, cmp, lists, hroot, hget, hchildren, rfl, hlen, hpairs⟩ :=
    CommentThread.linearize.apply_inv_shape hDeclares h
  refine ⟨root, c, childRefs, hroot, hget, by simp, hchildren, fun r hr => ?_⟩
  obtain ⟨cs, hpair⟩ := exists_mem_zip_of_mem_left hlen (Value.mem_sortWith.mpr hr)
  obtain ⟨node, hnode, happly⟩ := hpairs _ hpair
  exact ⟨node, cs, hnode, happly, fun x hx =>
    List.mem_cons_of_mem _ (List.mem_flatten.mpr ⟨cs, (List.of_mem_zip hpair).2, hx⟩)⟩

/-! ## Existence: a call to `linearize` on a registered, well-founded thread pool returns

Builds an `Eval` derivation.  Termination relies on `childrenRegistered` (no dangling refs) and
`childEdgeWf` (no cycles). -/

/-- The comparison `linearize`'s sort uses: timestamp order, with junk `false` for uncovered refs.
Total because `Eval.listSortBy_intro` needs a `Value → Value → Bool`; `NodesCovered` makes the junk
unreachable. -/
private def refLe (manager a b : Value) : Bool :=
  match (CommentManager.get? manager a).bind (fun c => c.field? "createdTimestamp"),
      (CommentManager.get? manager b).bind (fun c => c.field? "createdTimestamp") with
  | some (.int i), some (.int j) => decide (i ≤ j)
  | _, _ => false

/-- `refLe` on refs whose comments have `int` timestamps. -/
private theorem refLe_eq_decide {manager a b ca cb : Value} {i j : Int}
    (ha : CommentManager.get? manager a = some ca)
    (hi : ca.field? "createdTimestamp" = some (.int i))
    (hb : CommentManager.get? manager b = some cb)
    (hj : cb.field? "createdTimestamp" = some (.int j)) :
    refLe manager a b = decide (i ≤ j) := by
  simp [refLe, ha, hb, hi, hj]

/-- A call to `linearize`'s `expectComment` closure at a ref the manager covers.  `callerEnv` and
`argE` abstract over the call sites. -/
private theorem CommentThread.linearize.apply_expectComment {td : TypeDecls} {gs : Globals}
    {threads manager thread : Value} {callerEnv : Env} {argE : Expression} {ref ca : Value}
    (hGet : gs.lookup "CommentManager.get" = some CommentManager.get)
    (hManager : manager.HasType td (.struct "CommentManager"))
    (hrefHasType : ref.HasType td (.struct "CommentRef"))
    (hcGet : CommentManager.get? manager ref = some ca)
    (hcallerLookup : callerEnv.lookup "expectComment" =
      some ((CommentThread.linearize.callEnv gs [threads, manager, thread]).closure
        [("ref", Ty.struct "CommentRef")]
        (.optionMatch (.app (.varRef "CommentManager.get") [.varRef "manager", .varRef "ref"])
          (.unreachable (.struct "Comment") "Comments are required to be present in the manager")
          "c" (.varRef "c"))))
    (hargE : Eval.Yields td callerEnv argE ref) :
    Eval.Yields td callerEnv (.app (.varRef "expectComment") [argE]) ca := by
  refine Eval.Yields.app_closure hcallerLookup (.cons hargE .nil) (.cons "ref" hrefHasType .nil) ?_
  exact .optionMatch_some
    (.app_global hGet (by yields_lookup)
      (.cons (.varRef (by yields_lookup)) (.cons (.varRef (by yields_lookup)) .nil))
      (CommentManager.get.apply_of_get? hManager hrefHasType hcGet))
    (.varRef (by yields_lookup))

/-- `comparisonFunction`'s body at two covered refs evaluates to `refLe manager a b`. -/
private theorem CommentThread.linearize.apply_comparisonFunction_body {td : TypeDecls}
    {gs : Globals} {threads manager thread : Value} {a b ca cb : Value} {i j : Int} {env1 : Env}
    (hGet : gs.lookup "CommentManager.get" = some CommentManager.get)
    (hManager : manager.HasType td (.struct "CommentManager"))
    (ha : a.HasType td (.struct "CommentRef")) (hb : b.HasType td (.struct "CommentRef"))
    (hcaGet : CommentManager.get? manager a = some ca)
    (hcbGet : CommentManager.get? manager b = some cb)
    (hcai : ca.field? "createdTimestamp" = some (.int i))
    (hcbj : cb.field? "createdTimestamp" = some (.int j))
    (hexpect : env1.lookup "expectComment" =
      some ((CommentThread.linearize.callEnv gs [threads, manager, thread]).closure
        [("ref", Ty.struct "CommentRef")]
        (.optionMatch (.app (.varRef "CommentManager.get") [.varRef "manager", .varRef "ref"])
          (.unreachable (.struct "Comment") "Comments are required to be present in the manager")
          "c" (.varRef "c")))) :
    Eval td (Env.extend env1 [("a", Ty.struct "CommentRef"), ("b", Ty.struct "CommentRef")] [a, b])
      (.le (.structGet (.app (.varRef "expectComment") [.varRef "a"]) "createdTimestamp")
        (.structGet (.app (.varRef "expectComment") [.varRef "b"]) "createdTimestamp"))
      (.bool (decide (i ≤ j))) := by
  have hshift : (Env.extend env1 [("a", Ty.struct "CommentRef"), ("b", Ty.struct "CommentRef")]
      [a, b]).lookup "expectComment" = env1.lookup "expectComment" := by yields_lookup
  exact Eval.Yields.le
    (.structGet (CommentThread.linearize.apply_expectComment (threads := threads)
      (thread := thread) hGet hManager ha hcaGet (hshift.trans hexpect)
      (.varRef (by yields_lookup))) hcai)
    (.structGet (CommentThread.linearize.apply_expectComment (threads := threads)
      (thread := thread) hGet hManager hb hcbGet (hshift.trans hexpect)
      (.varRef (by yields_lookup))) hcbj)
    (by simp)

/-- Splits `CommentThreads.node?` into the two premises `Eval.hashmapGet_intro` asks for: the map,
and `KeyValues.lookup?`'s answer. -/
private theorem CommentThreads.lookup?_of_node? {threads ref node : Value} {kvs : KeyValues}
    (hfield : threads.field? "commentTreeNodes" = some (.hashmap kvs))
    (h : CommentThreads.node? threads ref = some node) :
    KeyValues.lookup? kvs ref = some (some node) := by
  simp only [CommentThreads.node?, Value.lookupField?, hfield] at h
  simpa [Option.join_eq_some_iff] using h

/-- The per-child body of `linearize`'s flat map, at a registered child ref, returns the recursive
call's result.  The environment is abstracted by `Env.Describes`, whose `unshadowed` clause ensures
the recursive call resolves `linearize` through the globals. -/
private theorem CommentThread.linearize.eval_childBody {td : TypeDecls} {gs : Globals}
    {manager node r : Value} {cs : List Value} {env : Env} {thfvs : FieldValues} {kvs : KeyValues}
    (hLinearize : gs.lookup "CommentThread.linearize" = some CommentThread.linearize)
    (hEnv : Env.Describes env gs
      [("threads", .struct "CommentThreads" thfvs), ("manager", manager), ("childRef", r)]
      ["CommentThread.linearize"])
    (hnodes : thfvs.lookup "commentTreeNodes" = some (.hashmap kvs))
    (hlookup : KeyValues.lookup? kvs r = some (some node))
    (happly : CommentThread.linearize.Apply td gs
      [.struct "CommentThreads" thfvs, manager, node] (.list cs)) :
    Eval.Yields td env
      (.optionMatch
        (.prim (.builtin .hashmapGet) []
            [.structGet (.varRef "threads") "commentTreeNodes", .varRef "childRef"])
        (.unreachable (.list (.struct "Comment"))
          "All comments must have an entry in commentTreeNodes")
        "childThread"
        (.app (.varRef "CommentThread.linearize")
          [.varRef "threads", .varRef "manager", .varRef "childThread"]))
      (.list cs) := by
  have hthreads := hEnv.lookup (x := "threads") (v := .struct "CommentThreads" thfvs) (by simp)
  have hmanager := hEnv.lookup (x := "manager") (v := manager) (by simp)
  have hchildRef := hEnv.lookup (x := "childRef") (v := r) (by simp)
  refine Eval.Yields.optionMatch_some
    (.hashmapGet (.structGet (.varRef hthreads) hnodes) (.varRef hchildRef) hlookup) ?_
  exact .app_global (by simpa [hEnv.globals] using hLinearize) (hEnv.unshadowed _ (by simp))
    (.cons (.varRef (by yields_lookup [hthreads])) (.cons (.varRef (by yields_lookup [hmanager]))
      (.cons (.varRef (by yields_lookup)) .nil)))
    (by simpa [hEnv.globals] using happly)

/-- A call to `linearize` on a registered node has a value.

By induction on `childEdgeWf`, over registered nodes; `childrenRegistered` keeps children
registered, avoiding the `unreachable` on a missing child.  `NodesCovered` keeps `expectComment` off
its `unreachable`, and `CommentManager.WellFormed` gives `int` timestamps for `refLe`. -/
@[lgtm_result]
theorem CommentThread.linearize.apply_exists {td : TypeDecls} {gs : Globals}
    {threads manager thread ref : Value}
    (hDeclares : Model.Declares td gs)
    (hThreadsWF : CommentThreads.WellFormed td threads)
    (hManagerWF : CommentManager.WellFormed td manager)
    (hCovered : CommentThreads.NodesCovered manager threads)
    (hNode : CommentThreads.node? threads ref = some thread) :
    ∃ cs, CommentThread.linearize.Apply td gs [threads, manager, thread] (.list cs) := by
  -- Destructure the pool and its node map.
  obtain ⟨thfvs, rfl⟩ := Value.eq_struct_of_hasType hThreadsWF.hasType
  obtain ⟨mv, hmfield, hmty⟩ :=
    Value.hasType_field hThreadsWF.hasType hDeclares.commentThreads
      (f := "commentTreeNodes") (t := .hashmap (.struct "CommentRef") (.struct "CommentThread")) rfl
  obtain ⟨kvs, rfl⟩ := Value.eq_hashmap_of_hasType hmty
  have hnodes : thfvs.lookup "commentTreeNodes" = some (.hashmap kvs) := by
    simpa [Value.field?] using hmfield
  refine WellFounded.induction hThreadsWF.childEdgeWf
    (C := fun t => (∃ r, CommentThreads.node? (.struct "CommentThreads" thfvs) r = some t) →
      ∃ cs, CommentThread.linearize.Apply td gs
        [.struct "CommentThreads" thfvs, manager, t] (.list cs))
    thread (fun t ih hreg => ?_) ⟨ref, hNode⟩
  obtain ⟨tref, htref⟩ := hreg
  have ht : t.HasType td (.struct "CommentThread") :=
    CommentThreads.hasType_node? hDeclares.toDeclaresTypes hThreadsWF htref
  obtain ⟨tfvs, rfl⟩ := Value.eq_struct_of_hasType ht
  -- The node names the ref it is registered under, and the manager has a comment for that ref.
  have hrootField : (Value.struct "CommentThread" tfvs).field? "value" = some tref :=
    hThreadsWF.rootMatchesKey _ _ htref
  have hrootTy : tref.HasType td (.struct "CommentRef") := by
    obtain ⟨rootv, hrootField', hrootTy⟩ :=
      Value.hasType_field ht hDeclares.commentThread (f := "value") (t := .struct "CommentRef") rfl
    obtain rfl : rootv = tref := Option.some.inj (hrootField'.symm.trans hrootField)
    exact hrootTy
  obtain ⟨rootComment, hrootGet⟩ := hCovered tref _ htref
  -- The children, every one of them registered and so every one of them covered.
  obtain ⟨chv, hchField, hchTy⟩ :=
    Value.hasType_field ht hDeclares.commentThread (f := "children")
      (t := .list (.struct "CommentRef")) rfl
  obtain ⟨childRefs, rfl, hchildTy⟩ := Value.eq_list_of_hasType hchTy
  have hchildNode : ∀ r ∈ childRefs, ∃ node,
      CommentThreads.node? (.struct "CommentThreads" thfvs) r = some node := fun r hr =>
    hThreadsWF.childrenRegistered tref _ childRefs r htref hchField hr
  have hchildStamp : ∀ r ∈ childRefs, ∃ c i, CommentManager.get? manager r = some c ∧
      c.field? "createdTimestamp" = some (.int i) := by
    intro r hr
    obtain ⟨node, hnode⟩ := hchildNode r hr
    obtain ⟨c, hc⟩ := hCovered r node hnode
    obtain ⟨i, hi⟩ := CommentManager.timestampIsInt hDeclares.toDeclaresTypes hManagerWF hc
    exact ⟨c, i, hc, hi⟩
  -- One list per child from the recursive call, chosen before the environment is built so that
  -- `exists_zip_of_forall_exists` can collect them.
  have hchild : ∀ r ∈ childRefs, ∃ cs, ∀ env : Env,
      Env.Describes env gs
        [("threads", .struct "CommentThreads" thfvs), ("manager", manager), ("childRef", r)]
        ["CommentThread.linearize"] →
      Eval.Yields td env
        (.optionMatch
          (.prim (.builtin .hashmapGet) []
              [.structGet (.varRef "threads") "commentTreeNodes", .varRef "childRef"])
          (.unreachable (.list (.struct "Comment"))
            "All comments must have an entry in commentTreeNodes")
          "childThread"
          (.app (.varRef "CommentThread.linearize")
            [.varRef "threads", .varRef "manager", .varRef "childThread"]))
        (.list cs) := by
    intro r hr
    obtain ⟨node, hnode⟩ := hchildNode r hr
    obtain ⟨cs, hcs⟩ := ih node ⟨tref, childRefs, r, htref, hchField, hr, hnode⟩ ⟨r, hnode⟩
    exact ⟨cs, fun env hEnv =>
      CommentThread.linearize.eval_childBody hDeclares.linearize hEnv hnodes
        (CommentThreads.lookup?_of_node? hmfield hnode) hcs⟩
  obtain ⟨vss, hvlen, hvev⟩ :=
    exists_zip_of_forall_exists (l := Value.sortWith (refLe manager) childRefs)
      fun r hr => hchild r (Value.mem_sortWith.mp hr)
  refine ⟨rootComment :: vss.flatten,
    .EApply _ (.cons "threads" hThreadsWF.hasType
      (.cons "manager" hManagerWF.hasType (.cons "thread" ht .nil))) ?_⟩
  -- `expectComment`, `comparisonFunction`, and the children in the order the sort puts them.
  refine Eval.Yields.let_ .lam ?_
  refine .let_ .lam ?_
  refine .let_ (.listSortBy (cmp := refLe manager)
    (.structGet (.varRef (by yields_lookup)) hchField) (.varRef rfl) ?cmp) ?_
  case cmp =>
    intro a ha b hb
    obtain ⟨ca, i, hcaGet, hcai⟩ := hchildStamp a ha
    obtain ⟨cb, j, hcbGet, hcbj⟩ := hchildStamp b hb
    refine ⟨.cons "a" (hchildTy a ha) (.cons "b" (hchildTy b hb) .nil), ?_⟩
    rw [refLe_eq_decide hcaGet hcai hcbGet hcbj]
    exact CommentThread.linearize.apply_comparisonFunction_body
      (threads := .struct "CommentThreads" thfvs) (thread := .struct "CommentThread" tfvs)
      hDeclares.get hManagerWF.hasType (hchildTy a ha) (hchildTy b hb) hcaGet hcbGet hcai hcbj
      (by yields_lookup)
  -- The thread's own comment, and then one run per child.
  refine .listCons
    (CommentThread.linearize.apply_expectComment
      (threads := .struct "CommentThreads" thfvs) (thread := .struct "CommentThread" tfvs)
      hDeclares.get hManagerWF.hasType hrootTy hrootGet (by yields_lookup)
      (.structGet (.varRef (by yields_lookup)) hrootField)) ?_
  exact .listFlatMap (.varRef (by yields_lookup)) .lam hvlen fun p hp =>
    ⟨.cons "childRef" (hchildTy p.1 (Value.mem_sortWith.mp (List.of_mem_zip hp).1)) .nil,
      hvev p hp _ (by constructor <;> yields_lookup [CommentThread.linearize])⟩

theorem CommentThread.linearize_hasAllThreadComments {td : TypeDecls} {gs : Globals}
    {threads manager thread : Value} {comments : List Value}
    (hDeclares : Model.Declares td gs)
    (h : CommentThread.linearize.Apply td gs [threads, manager, thread] (.list comments)) :
    ∀ ref, CommentThread.HasRef threads thread ref →
      ∃ c, CommentManager.get? manager ref = some c ∧ c ∈ comments := by
  intro ref hhas
  induction hhas generalizing comments with
  | root hvalue => grind [CommentThread.linearize.apply_inv]
  | child hchildField hchildMem hchildNode hrest ih =>
    grind [CommentThread.linearize.apply_inv]

theorem CommentThread.linearize_hasAllThreadComments_modelProgram
    (threads manager thread : Value) (comments : List Value)
    (h : modelProgram.Apply "CommentThread.linearize" [threads, manager, thread] (.list comments)) :
    ∀ ref, CommentThread.HasRef threads thread ref →
      ∃ c, CommentManager.get? manager ref = some c ∧ c ∈ comments := by
  obtain ⟨d, hd, happly⟩ := h
  obtain rfl : CommentThread.linearize = d := by
    simpa using (show modelProgram.lookup "CommentThread.linearize" =
      some CommentThread.linearize from rfl).symm.trans hd
  exact CommentThread.linearize_hasAllThreadComments Model.declares_modelProgram happly

/-! ## Going wrong

Corollaries of the existence results via `Eval.not_stuck`. -/

/-- A call to `linearize` on a registered node never goes wrong. -/
@[lgtm_progress]
theorem CommentThread.linearize.not_stuck_body {td : TypeDecls} {gs : Globals}
    {threads manager thread ref : Value}
    (hDeclares : Model.Declares td gs)
    (hThreadsWF : CommentThreads.WellFormed td threads)
    (hManagerWF : CommentManager.WellFormed td manager)
    (hCovered : CommentThreads.NodesCovered manager threads)
    (hNode : CommentThreads.node? threads ref = some thread) :
    ¬Stuck td (CommentThread.linearize.callEnv gs [threads, manager, thread])
      CommentThread.linearize.body := by
  obtain ⟨cs, happly⟩ :=
    CommentThread.linearize.apply_exists hDeclares hThreadsWF hManagerWF hCovered hNode
  cases happly with
  | EApply _ _ hbody => exact Eval.not_stuck hbody

/-! ## `linearizeWithDepth`

As for `linearize`, with the depth carried through the induction. -/

/-- `CommentThread.linearize.apply_expectComment` for `linearizeWithDepth`'s closure. -/
private theorem CommentThread.linearizeWithDepth.apply_expectComment {td : TypeDecls}
    {gs : Globals} {threads manager depth thread : Value} {callerEnv : Env} {argE : Expression}
    {ref ca : Value}
    (hGet : gs.lookup "CommentManager.get" = some CommentManager.get)
    (hManager : manager.HasType td (.struct "CommentManager"))
    (hrefHasType : ref.HasType td (.struct "CommentRef"))
    (hcGet : CommentManager.get? manager ref = some ca)
    (hcallerLookup : callerEnv.lookup "expectComment" =
      some ((CommentThread.linearizeWithDepth.callEnv gs [threads, manager, depth, thread]).closure
        [("ref", Ty.struct "CommentRef")]
        (.optionMatch (.app (.varRef "CommentManager.get") [.varRef "manager", .varRef "ref"])
          (.unreachable (.struct "Comment") "Comments are required to be present in the manager")
          "c" (.varRef "c"))))
    (hargE : Eval.Yields td callerEnv argE ref) :
    Eval.Yields td callerEnv (.app (.varRef "expectComment") [argE]) ca := by
  refine Eval.Yields.app_closure hcallerLookup (.cons hargE .nil) (.cons "ref" hrefHasType .nil) ?_
  exact .optionMatch_some
    (.app_global hGet (by yields_lookup)
      (.cons (.varRef (by yields_lookup)) (.cons (.varRef (by yields_lookup)) .nil))
      (CommentManager.get.apply_of_get? hManager hrefHasType hcGet))
    (.varRef (by yields_lookup))

/-- `CommentThread.linearize.apply_comparisonFunction_body` for `linearizeWithDepth`. -/
private theorem CommentThread.linearizeWithDepth.apply_comparisonFunction_body {td : TypeDecls}
    {gs : Globals} {threads manager depth thread : Value} {a b ca cb : Value} {i j : Int}
    {env1 : Env}
    (hGet : gs.lookup "CommentManager.get" = some CommentManager.get)
    (hManager : manager.HasType td (.struct "CommentManager"))
    (ha : a.HasType td (.struct "CommentRef")) (hb : b.HasType td (.struct "CommentRef"))
    (hcaGet : CommentManager.get? manager a = some ca)
    (hcbGet : CommentManager.get? manager b = some cb)
    (hcai : ca.field? "createdTimestamp" = some (.int i))
    (hcbj : cb.field? "createdTimestamp" = some (.int j))
    (hexpect : env1.lookup "expectComment" =
      some ((CommentThread.linearizeWithDepth.callEnv gs [threads, manager, depth, thread]).closure
        [("ref", Ty.struct "CommentRef")]
        (.optionMatch (.app (.varRef "CommentManager.get") [.varRef "manager", .varRef "ref"])
          (.unreachable (.struct "Comment") "Comments are required to be present in the manager")
          "c" (.varRef "c")))) :
    Eval td (Env.extend env1 [("a", Ty.struct "CommentRef"), ("b", Ty.struct "CommentRef")] [a, b])
      (.le (.structGet (.app (.varRef "expectComment") [.varRef "a"]) "createdTimestamp")
        (.structGet (.app (.varRef "expectComment") [.varRef "b"]) "createdTimestamp"))
      (.bool (decide (i ≤ j))) := by
  have hshift : (Env.extend env1 [("a", Ty.struct "CommentRef"), ("b", Ty.struct "CommentRef")]
      [a, b]).lookup "expectComment" = env1.lookup "expectComment" := by yields_lookup
  exact Eval.Yields.le
    (.structGet (CommentThread.linearizeWithDepth.apply_expectComment (threads := threads)
      (depth := depth) (thread := thread) hGet hManager ha hcaGet (hshift.trans hexpect)
      (.varRef (by yields_lookup))) hcai)
    (.structGet (CommentThread.linearizeWithDepth.apply_expectComment (threads := threads)
      (depth := depth) (thread := thread) hGet hManager hb hcbGet (hshift.trans hexpect)
      (.varRef (by yields_lookup))) hcbj)
    (by simp)

/-- `CommentThread.linearize.eval_childBody` for `linearizeWithDepth`, recursing at depth + 1. -/
private theorem CommentThread.linearizeWithDepth.eval_childBody {td : TypeDecls} {gs : Globals}
    {manager node r : Value} {d : Int} {cs : List Value} {env : Env} {thfvs : FieldValues}
    {kvs : KeyValues}
    (hLinearize : gs.lookup "CommentThread.linearizeWithDepth" =
      some CommentThread.linearizeWithDepth)
    (hEnv : Env.Describes env gs
      [("threads", .struct "CommentThreads" thfvs), ("manager", manager), ("depth", .int d),
        ("childRef", r)]
      ["CommentThread.linearizeWithDepth"])
    (hnodes : thfvs.lookup "commentTreeNodes" = some (.hashmap kvs))
    (hlookup : KeyValues.lookup? kvs r = some (some node))
    (happly : CommentThread.linearizeWithDepth.Apply td gs
      [.struct "CommentThreads" thfvs, manager, .int (d + 1), node] (.list cs)) :
    Eval.Yields td env
      (.optionMatch
        (.prim (.builtin .hashmapGet) []
            [.structGet (.varRef "threads") "commentTreeNodes", .varRef "childRef"])
        (.unreachable (.list (.tuple [.int, .struct "Comment"]))
          "All comments must have an entry in commentTreeNodes")
        "childThread"
        (.app (.varRef "CommentThread.linearizeWithDepth")
          [.varRef "threads", .varRef "manager", .plus (.varRef "depth") (.intLit 1),
            .varRef "childThread"]))
      (.list cs) := by
  have hthreads := hEnv.lookup (x := "threads") (v := .struct "CommentThreads" thfvs) (by simp)
  have hmanager := hEnv.lookup (x := "manager") (v := manager) (by simp)
  have hdepth := hEnv.lookup (x := "depth") (v := .int d) (by simp)
  have hchildRef := hEnv.lookup (x := "childRef") (v := r) (by simp)
  refine Eval.Yields.optionMatch_some
    (.hashmapGet (.structGet (.varRef hthreads) hnodes) (.varRef hchildRef) hlookup) ?_
  exact .app_global (by simpa [hEnv.globals] using hLinearize) (hEnv.unshadowed _ (by simp))
    (.cons (.varRef (by yields_lookup [hthreads])) (.cons (.varRef (by yields_lookup [hmanager]))
      (.cons (.plus (.varRef (by yields_lookup [hdepth])) .intLit)
        (.cons (.varRef (by yields_lookup)) .nil))))
    (by simpa [hEnv.globals] using happly)

/-- `CommentThread.linearize.apply_exists` for `linearizeWithDepth`, at any depth. -/
@[lgtm_result]
theorem CommentThread.linearizeWithDepth.apply_exists {td : TypeDecls} {gs : Globals}
    {threads manager depth thread ref : Value}
    (hDeclares : Model.Declares td gs)
    (hThreadsWF : CommentThreads.WellFormed td threads)
    (hManagerWF : CommentManager.WellFormed td manager)
    (hCovered : CommentThreads.NodesCovered manager threads)
    (hDepth : depth.HasType td .int)
    (hNode : CommentThreads.node? threads ref = some thread) :
    ∃ cs, CommentThread.linearizeWithDepth.Apply td gs [threads, manager, depth, thread]
      (.list cs) := by
  obtain ⟨d0, rfl⟩ := Value.hasType_int_iff.mp hDepth
  obtain ⟨thfvs, rfl⟩ := Value.eq_struct_of_hasType hThreadsWF.hasType
  obtain ⟨mv, hmfield, hmty⟩ :=
    Value.hasType_field hThreadsWF.hasType hDeclares.commentThreads
      (f := "commentTreeNodes") (t := .hashmap (.struct "CommentRef") (.struct "CommentThread")) rfl
  obtain ⟨kvs, rfl⟩ := Value.eq_hashmap_of_hasType hmty
  have hnodes : thfvs.lookup "commentTreeNodes" = some (.hashmap kvs) := by
    simpa [Value.field?] using hmfield
  refine WellFounded.induction hThreadsWF.childEdgeWf
    (C := fun t => (∃ r, CommentThreads.node? (.struct "CommentThreads" thfvs) r = some t) →
      ∀ d : Int, ∃ cs, CommentThread.linearizeWithDepth.Apply td gs
        [.struct "CommentThreads" thfvs, manager, .int d, t] (.list cs))
    thread (fun t ih hreg d => ?_) ⟨ref, hNode⟩ d0
  obtain ⟨tref, htref⟩ := hreg
  have ht : t.HasType td (.struct "CommentThread") :=
    CommentThreads.hasType_node? hDeclares.toDeclaresTypes hThreadsWF htref
  obtain ⟨tfvs, rfl⟩ := Value.eq_struct_of_hasType ht
  have hrootField : (Value.struct "CommentThread" tfvs).field? "value" = some tref :=
    hThreadsWF.rootMatchesKey _ _ htref
  have hrootTy : tref.HasType td (.struct "CommentRef") := by
    obtain ⟨rootv, hrootField', hrootTy⟩ :=
      Value.hasType_field ht hDeclares.commentThread (f := "value") (t := .struct "CommentRef") rfl
    obtain rfl : rootv = tref := Option.some.inj (hrootField'.symm.trans hrootField)
    exact hrootTy
  obtain ⟨rootComment, hrootGet⟩ := hCovered tref _ htref
  obtain ⟨chv, hchField, hchTy⟩ :=
    Value.hasType_field ht hDeclares.commentThread (f := "children")
      (t := .list (.struct "CommentRef")) rfl
  obtain ⟨childRefs, rfl, hchildTy⟩ := Value.eq_list_of_hasType hchTy
  have hchildNode : ∀ r ∈ childRefs, ∃ node,
      CommentThreads.node? (.struct "CommentThreads" thfvs) r = some node := fun r hr =>
    hThreadsWF.childrenRegistered tref _ childRefs r htref hchField hr
  have hchildStamp : ∀ r ∈ childRefs, ∃ c i, CommentManager.get? manager r = some c ∧
      c.field? "createdTimestamp" = some (.int i) := by
    intro r hr
    obtain ⟨node, hnode⟩ := hchildNode r hr
    obtain ⟨c, hc⟩ := hCovered r node hnode
    obtain ⟨i, hi⟩ := CommentManager.timestampIsInt hDeclares.toDeclaresTypes hManagerWF hc
    exact ⟨c, i, hc, hi⟩
  -- One list per child, each the answer to the recursive call one level deeper.
  have hchild : ∀ r ∈ childRefs, ∃ cs, ∀ env : Env,
      Env.Describes env gs
        [("threads", .struct "CommentThreads" thfvs), ("manager", manager), ("depth", .int d),
          ("childRef", r)]
        ["CommentThread.linearizeWithDepth"] →
      Eval.Yields td env
        (.optionMatch
          (.prim (.builtin .hashmapGet) []
              [.structGet (.varRef "threads") "commentTreeNodes", .varRef "childRef"])
          (.unreachable (.list (.tuple [.int, .struct "Comment"]))
            "All comments must have an entry in commentTreeNodes")
          "childThread"
          (.app (.varRef "CommentThread.linearizeWithDepth")
            [.varRef "threads", .varRef "manager", .plus (.varRef "depth") (.intLit 1),
              .varRef "childThread"]))
        (.list cs) := by
    intro r hr
    obtain ⟨node, hnode⟩ := hchildNode r hr
    obtain ⟨cs, hcs⟩ := ih node ⟨tref, childRefs, r, htref, hchField, hr, hnode⟩ ⟨r, hnode⟩ (d + 1)
    exact ⟨cs, fun env hEnv =>
      CommentThread.linearizeWithDepth.eval_childBody hDeclares.linearizeWithDepth hEnv hnodes
        (CommentThreads.lookup?_of_node? hmfield hnode) hcs⟩
  obtain ⟨vss, hvlen, hvev⟩ :=
    exists_zip_of_forall_exists (l := Value.sortWith (refLe manager) childRefs)
      fun r hr => hchild r (Value.mem_sortWith.mp hr)
  refine ⟨.tuple [.int d, rootComment] :: vss.flatten,
    .EApply _ (.cons "threads" hThreadsWF.hasType
      (.cons "manager" hManagerWF.hasType (.cons "depth" (.int d) (.cons "thread" ht .nil)))) ?_⟩
  refine Eval.Yields.let_ .lam ?_
  refine .let_ .lam ?_
  refine .let_ (.listSortBy (cmp := refLe manager)
    (.structGet (.varRef (by yields_lookup)) hchField) (.varRef rfl) ?cmp) ?_
  case cmp =>
    intro a ha b hb
    obtain ⟨ca, i, hcaGet, hcai⟩ := hchildStamp a ha
    obtain ⟨cb, j, hcbGet, hcbj⟩ := hchildStamp b hb
    refine ⟨.cons "a" (hchildTy a ha) (.cons "b" (hchildTy b hb) .nil), ?_⟩
    rw [refLe_eq_decide hcaGet hcai hcbGet hcbj]
    exact CommentThread.linearizeWithDepth.apply_comparisonFunction_body
      (threads := .struct "CommentThreads" thfvs) (depth := .int d)
      (thread := .struct "CommentThread" tfvs)
      hDeclares.get hManagerWF.hasType (hchildTy a ha) (hchildTy b hb) hcaGet hcbGet hcai hcbj
      (by yields_lookup)
  refine .listCons (.tupleNew (.cons (.varRef (by yields_lookup))
    (.cons (CommentThread.linearizeWithDepth.apply_expectComment
      (threads := .struct "CommentThreads" thfvs) (depth := .int d)
      (thread := .struct "CommentThread" tfvs)
      hDeclares.get hManagerWF.hasType hrootTy hrootGet (by yields_lookup)
      (.structGet (.varRef (by yields_lookup)) hrootField)) .nil))) ?_
  exact .listFlatMap (.varRef (by yields_lookup)) .lam hvlen fun p hp =>
    ⟨.cons "childRef" (hchildTy p.1 (Value.mem_sortWith.mp (List.of_mem_zip hp).1)) .nil,
      hvev p hp _ (by constructor <;> yields_lookup [CommentThread.linearizeWithDepth])⟩

/-- A call to `linearizeWithDepth` on a registered node never goes wrong. -/
@[lgtm_progress]
theorem CommentThread.linearizeWithDepth.not_stuck_body {td : TypeDecls} {gs : Globals}
    {threads manager depth thread ref : Value}
    (hDeclares : Model.Declares td gs)
    (hThreadsWF : CommentThreads.WellFormed td threads)
    (hManagerWF : CommentManager.WellFormed td manager)
    (hCovered : CommentThreads.NodesCovered manager threads)
    (hDepth : depth.HasType td .int)
    (hNode : CommentThreads.node? threads ref = some thread) :
    ¬Stuck td (CommentThread.linearizeWithDepth.callEnv gs [threads, manager, depth, thread])
      CommentThread.linearizeWithDepth.body := by
  obtain ⟨cs, happly⟩ := CommentThread.linearizeWithDepth.apply_exists hDeclares hThreadsWF
    hManagerWF hCovered hDepth hNode
  cases happly with
  | EApply _ _ hbody => exact Eval.not_stuck hbody

end
