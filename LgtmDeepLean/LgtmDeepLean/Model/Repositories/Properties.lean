module

public import LgtmDeepLean.Lang.Eval.Yields
public import LgtmDeepLean.Lang.Progress
public import LgtmDeepLean.Model.Program
public import LgtmDeepLean.Model.Repositories.Lemmas
meta import LgtmDeepLean.Lang.Guarantee

/-! # Progress and typing for `assignCommitsToRepositoryHistories`

The one `unreachable` in the body is the read of a repository's base revision, one past the oldest
commit of the changeset found in its history.  `BaseRevisionExists` is what rules it out — the
counterpart of the shallow model's precondition of the same name: every commit of the changeset a
history contains is followed by an older one.  The rest of the hypotheses are the types of the
arguments and the tables the body is run against. -/

@[expose] public section

namespace Repositories

/-- `u` is one entry of a repository history: a commit hash beside its message. -/
def IsCommitEntry (u : Value) : Prop := ∃ h m : String, u = .tuple [.string h, .string m]

/-- Whether the history entry `u` is the commit `c`: what the body's search compares. -/
def hashIs (c : String) : Value → Bool
  | .tuple (.string h :: _) => h == c
  | _ => false

/-- Every commit of `commits` the history `arr` holds has an older commit after it. -/
def BaseFor (commits : List String) (arr : Array Value) : Prop :=
  ∀ c ∈ commits, ∀ n, arr.toList.findIdx? (hashIs c) = some n → n + 1 < arr.size

/-- A `PerRepositoryInfo` value whose history is well formed and whose every referenced index has
an older commit after it. -/
def InfoGood (commits : List String) (info : Value) : Prop :=
  ∃ refs arr, info = .struct "PerRepositoryInfo"
      [("referencedCommits", .list refs), ("repoCommits", .array arr)] ∧
    (∀ u ∈ arr.toList, IsCommitEntry u) ∧ BaseFor commits arr ∧
    ∀ r ∈ refs, ∃ n : Nat, r = .int n ∧ n + 1 < arr.size

/-- Every binding of the map is a path bound to an `InfoGood` value. -/
def MapGood (commits : List String) (kvs : KeyValues) : Prop :=
  ∀ p ∈ kvs, (∃ s : String, p.1 = .string s) ∧ InfoGood commits p.2

end Repositories

open Repositories

/-- The precondition: every commit of the changeset a history contains has a base revision. -/
def assignCommitsToRepositoryHistories.BaseRevisionExists (historyIndex commitsInChange : Value) :
    Prop :=
  ∀ entries (commits : List String), historyIndex = .list entries →
    commitsInChange = .list (commits.map .string) →
    ∀ path arr, Value.tuple [path, .array arr] ∈ entries → BaseFor commits arr

theorem Repositories.IsCommitEntry.hasType {td : TypeDecls} {u : Value} (h : IsCommitEntry u) :
    u.HasType td (.tuple [.string, .string]) := by
  obtain ⟨a, b, rfl⟩ := h
  exact .tuple rfl (by simp)

theorem Repositories.InfoGood.hasType {td : TypeDecls} {commits : List String} {info : Value}
    (hsd : td.ss.lookup "PerRepositoryInfo" = some PerRepositoryInfo) (h : InfoGood commits info) :
    info.HasType td (.struct "PerRepositoryInfo") := by
  obtain ⟨refs, arr, rfl, harr, -, hrefs⟩ := h
  refine .struct hsd (by simp [PerRepositoryInfo]) ?_
  intro f t v hf hv
  simp only [PerRepositoryInfo, List.lookup] at hf hv
  split at hf <;> simp_all
  · obtain rfl := hf
    obtain rfl := hv
    exact .list fun r hr => by obtain ⟨n, rfl, -⟩ := hrefs r hr; exact .int _
  · split at hf <;> simp_all
    obtain rfl := hf
    obtain rfl := hv
    exact .array fun u hu => (harr u (by simpa using hu)).hasType

/-- Recording index `n` of a history it is in range of keeps the info good. -/
theorem addCommitRef.apply_good {td : TypeDecls} {gs : Globals} {commits : List String}
    {refs : List Value} {arr : Array Value} {n : Nat}
    (hsd : td.ss.lookup "PerRepositoryInfo" = some PerRepositoryInfo)
    (hgood : InfoGood commits (.struct "PerRepositoryInfo"
      [("referencedCommits", .list refs), ("repoCommits", .array arr)]))
    (hn : n + 1 < arr.size) :
    addCommitRef.Apply td gs [.int n, .struct "PerRepositoryInfo"
        [("referencedCommits", .list refs), ("repoCommits", .array arr)]]
      (.struct "PerRepositoryInfo"
        [("referencedCommits", .list (.int n :: refs)), ("repoCommits", .array arr)]) ∧
    InfoGood commits (.struct "PerRepositoryInfo"
        [("referencedCommits", .list (.int n :: refs)), ("repoCommits", .array arr)]) := by
  obtain ⟨refs', arr', heq, harr, hbase, hrefs⟩ := hgood
  simp only [Value.struct.injEq, List.cons.injEq, Prod.mk.injEq, Value.list.injEq,
    Value.array.injEq, true_and, and_true] at heq
  obtain ⟨rfl, rfl⟩ := heq
  refine ⟨.EApply _ (.cons "idx" (.int _) (.cons "info"
    (InfoGood.hasType hsd ⟨_, _, rfl, harr, hbase, hrefs⟩) .nil)) ?_,
    _, _, rfl, harr, hbase, ?_⟩
  · have hupd : FieldValues.update
        [("referencedCommits", .list refs), ("repoCommits", .array arr)]
        [("referencedCommits", .list (.int n :: refs))] =
        [("referencedCommits", .list (.int n :: refs)), ("repoCommits", .array arr)] := by
      simp [FieldValues.update, List.lookup]
    rw [← hupd]
    exact Eval.Yields.structUpdate (.varRef (by yields_lookup))
      (.cons "referencedCommits" (.lcons (.varRef (by yields_lookup))
        (.structGet (.varRef (by yields_lookup)) rfl)) .nil)
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨n, rfl, hn⟩
    · exact hrefs r hr

/-- The last index of a non-empty list of indices is one of them. -/
theorem assignCommitsToRepositoryHistories.lastIndex.apply_mem {td : TypeDecls} {gs : Globals}
    (hDeclares : Model.Declares td gs) :
    ∀ (rcs : List Value) (rc : Value), (∀ r ∈ rc :: rcs, ∃ i : Int, r = .int i) →
      ∃ v, assignCommitsToRepositoryHistories.lastIndex.Apply td gs [rc, .list rcs] v ∧
        v ∈ rc :: rcs := by
  intro rcs
  induction rcs with
  | nil =>
    intro rc hints
    obtain ⟨i, rfl⟩ := hints rc List.mem_cons_self
    refine ⟨.int i, .EApply _ (.cons "idx" (.int _) (.cons "rest" (.list (by simp)) .nil)) ?_,
      List.mem_cons_self⟩
    exact Eval.Yields.listMatch_nil (.varRef (by yields_lookup)) (.varRef (by yields_lookup))
  | cons r rs ih =>
    intro rc hints
    obtain ⟨i, rfl⟩ := hints rc List.mem_cons_self
    obtain ⟨v, happly, hmem⟩ := ih r fun r' hr' => hints r' (List.mem_cons_of_mem _ hr')
    have hrest : (Value.list (r :: rs)).HasType td (.list .int) := .list fun r' hr' => by
      obtain ⟨j, rfl⟩ := hints r' (List.mem_cons_of_mem _ hr'); exact .int _
    refine ⟨v, .EApply _ (.cons "idx" (.int _) (.cons "rest" hrest .nil)) ?_,
      List.mem_cons_of_mem _ hmem⟩
    exact Eval.Yields.listMatch_cons (.varRef (by yields_lookup))
      (.app_global (by yields_lookup using hDeclares.lastIndex) (by yields_lookup)
        (.cons (.varRef (by yields_lookup)) (.cons (.varRef (by yields_lookup)) .nil))
        (by yields_lookup using happly))

theorem Repositories.findIdx?_of_first {p : Value → Bool} {vs pre post : List Value} {w : Value}
    (h : vs = pre ++ w :: post) (hpre : ∀ u ∈ pre, p u = false) (hw : p w = true) :
    vs.findIdx? p = some pre.length := by
  subst h
  induction pre with
  | nil => simp [List.findIdx?_cons, hw]
  | cons a pre ih =>
    simp [List.findIdx?_cons, hpre a List.mem_cons_self,
      ih fun u hu => hpre u (List.mem_cons_of_mem _ hu)]

theorem Repositories.MapGood.hasType {td : TypeDecls} {commits : List String} {kvs : KeyValues}
    (hsd : td.ss.lookup "PerRepositoryInfo" = some PerRepositoryInfo) (h : MapGood commits kvs) :
    (Value.hashmap kvs).HasType td (.hashmap .string (.struct "PerRepositoryInfo")) :=
  .hashmap (fun p hp => by obtain ⟨s, hs⟩ := (h p hp).1; exact hs ▸ .string s)
    (fun p hp => (h p hp).2.hasType hsd)

/-- What a search of the map finds: nothing, or a path bound to a good info. -/
def Repositories.FoundGood (commits : List String) (o : Option Value) : Prop :=
  o = none ∨ ∃ (s : String) (info : Value), o = some (.tuple [.string s, info]) ∧ InfoGood commits info

theorem Repositories.FoundGood.hasType {td : TypeDecls} {commits : List String} {o : Option Value}
    (hsd : td.ss.lookup "PerRepositoryInfo" = some PerRepositoryInfo) (h : FoundGood commits o) :
    (Value.option o).HasType td (.option (.tuple [.string, .struct "PerRepositoryInfo"])) := by
  rcases h with rfl | ⟨s, info, rfl, hinfo⟩
  · exact .optionNone
  · exact .optionSome (.tuple rfl (by simp [hinfo.hasType hsd]))

/-- A map keyed by strings can always have a string key erased. -/
theorem Repositories.erase?_string {kvs : KeyValues} (hk : ∀ p ∈ kvs, ∃ s : String, p.1 = .string s)
    (k : String) : ∃ kvs', KeyValues.erase? kvs (.string k) = some kvs' := by
  induction kvs with
  | nil => exact ⟨[], rfl⟩
  | cons p kvs ih =>
    obtain ⟨a, w⟩ := p
    obtain ⟨s, hs⟩ := hk _ List.mem_cons_self
    simp only at hs
    subst hs
    obtain ⟨r, hr⟩ := ih fun q hq => hk q (List.mem_cons_of_mem _ hq)
    cases hb : (s == k)
    · exact ⟨(.string s, w) :: r, by simp [KeyValues.erase?, Value.beq?, hb, hr]⟩
    · exact ⟨r, by simp [KeyValues.erase?, Value.beq?, hb, hr]⟩

theorem Repositories.MapGood.insert {commits : List String} {kvs kvs' : KeyValues} {k : String}
    {info : Value} (hmap : MapGood commits kvs) (hinfo : InfoGood commits info)
    (herase : KeyValues.erase? kvs (.string k) = some kvs') :
    MapGood commits ((.string k, info) :: kvs') := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact ⟨⟨k, rfl⟩, hinfo⟩
  · exact hmap p (KeyValues.mem_of_erase? herase hp)

theorem Repositories.strings_of_hasType {td : TypeDecls} {vs : List Value}
    (h : (Value.list vs).HasType td (.list .string)) : ∃ cs : List String, vs = cs.map .string := by
  cases h with
  | list hall =>
    induction vs with
    | nil => exact ⟨[], rfl⟩
    | cons v vs ih =>
      obtain ⟨cs, rfl⟩ := ih fun w hw => hall w (List.mem_cons_of_mem _ hw)
      cases hall v List.mem_cons_self with
      | string s => exact ⟨s :: cs, rfl⟩

theorem Repositories.hasType_strings {td : TypeDecls} {ws : List Value}
    (h : ∀ w ∈ ws, ∃ s : String, w = .string s) : (Value.list ws).HasType td (.list .string) :=
  .list fun w hw => by obtain ⟨s, rfl⟩ := h w hw; exact .string s

theorem Repositories.IsCommitEntry.of_hasType {td : TypeDecls} {u : Value}
    (h : u.HasType td (.tuple [.string, .string])) : IsCommitEntry u := by
  cases h with
  | @tuple vs _ hlen hall =>
    match vs, hlen with
    | [a, b], _ =>
      cases hall (a, .string) (by simp) with
      | string h =>
        cases hall (b, .string) (by simp) with
        | string m => exact ⟨h, m, rfl⟩

/-- A history entry, as typing gives it. -/
theorem Repositories.historyEntry_of_hasType {td : TypeDecls} {u : Value}
    (h : u.HasType td (.tuple [.string, .array (.tuple [.string, .string])])) :
    ∃ (p : String) (arr : Array Value), u = .tuple [.string p, .array arr] ∧
      ∀ x ∈ arr.toList, IsCommitEntry x := by
  cases h with
  | @tuple vs _ hlen hall =>
    match vs, hlen with
    | [a, b], _ =>
      cases hall (a, .string) (by simp) with
      | string p =>
        cases hall (b, .array (.tuple [.string, .string])) (by simp) with
        | array harr => exact ⟨p, _, rfl, fun x hx => IsCommitEntry.of_hasType (harr x hx)⟩

theorem Repositories.beq?_nil (ws : List Value) :
    Value.beq? (.list ws) (.list []) = some ws.isEmpty := by
  cases ws <;> rfl

theorem Repositories.gitRevision_hasType {td : TypeDecls} {h : String}
    (hgit : td.ss.lookup "GitRevision" = some GitRevision) :
    (Value.struct "GitRevision" [("hash", .string h)]).HasType td (.struct "GitRevision") := by
  refine .struct hgit (by simp [GitRevision]) ?_
  intro f t v hf hv
  simp only [GitRevision, List.lookup] at hf hv
  split at hf <;> simp_all
  obtain rfl := hf
  obtain rfl := hv
  exact .string _

theorem Repositories.repository_hasType {td : TypeDecls} {name path h : String}
    {cs : List Value} (hrepo : td.ss.lookup "Repository" = some Repository)
    (hgit : td.ss.lookup "GitRevision" = some GitRevision)
    (hcs : ∀ c ∈ cs, c.HasType td (.tuple [.struct "GitRevision", .string])) :
    (Value.struct "Repository" [("name", .string name), ("path", .string path),
      ("baseRevision", .struct "GitRevision" [("hash", .string h)]),
      ("commits", .list cs)]).HasType td (.struct "Repository") := by
  refine .struct hrepo (by simp [Repository]) ?_
  intro f t v hf hv
  simp only [Repository, List.lookup] at hf hv
  split at hf <;> simp_all
  · obtain rfl := hf; obtain rfl := hv; exact .string _
  split at hf <;> simp_all
  · obtain rfl := hf; obtain rfl := hv; exact .string _
  split at hf <;> simp_all
  · obtain rfl := hf; obtain rfl := hv; exact gitRevision_hasType hgit
  split at hf <;> simp_all
  obtain rfl := hf; obtain rfl := hv; exact .list hcs

/-- Searching a map of good infos for a commit of the changeset answers with nothing or with a good
info, and has an answer. -/
theorem assignCommitsToRepositoryHistories.findCommitRepoIndex.apply_good {td : TypeDecls}
    {gs : Globals} {commits : List String} {c : String} {kvs : KeyValues}
    (hDeclares : Model.Declares td gs) (hc : c ∈ commits) (hmap : MapGood commits kvs) :
    ∃ o, assignCommitsToRepositoryHistories.findCommitRepoIndex.Apply td gs
      [.string c, .hashmap kvs] (.option o) ∧ FoundGood commits o := by
  have hsd := hDeclares.perRepositoryInfo
  have key : ∃ v, Eval.Yields td (assignCommitsToRepositoryHistories.findCommitRepoIndex.callEnv gs
      [.string c, .hashmap kvs]) assignCommitsToRepositoryHistories.findCommitRepoIndex.body v ∧
      ∃ o, v = .option o ∧ FoundGood commits o := by
    simp only [assignCommitsToRepositoryHistories.findCommitRepoIndex]
    refine Eval.Yields.exists_listFoldl_inv _
      (Eval.Yields.hashmapToList (.varRef (by yields_lookup))) (Eval.ENone _) .lam
      ⟨none, rfl, .inl rfl⟩ ?_
    intro acc u hu ⟨o, hacc, hgo⟩
    subst hacc
    obtain ⟨⟨k, info⟩, hp, rfl⟩ := List.mem_map.mp hu
    obtain ⟨⟨s, hs⟩, hinfo⟩ := hmap _ hp
    simp only at hs
    subst hs
    have huTy : (Value.tuple [.string s, info]).HasType td
        (.tuple [.string, .struct "PerRepositoryInfo"]) :=
      .tuple rfl (by simp [hinfo.hasType hsd])
    refine ⟨.cons "found" (hgo.hasType hsd) (.cons "entry" huTy .nil), ?_⟩
    rcases hgo with rfl | ⟨s', info', rfl, hinfo'⟩
    · obtain ⟨refs, arr, rfl, harr, hbase, hrefs⟩ := hinfo
      -- The predicate's call on one history entry.
      have hcall : ∀ (env : Env) (u : Value) (b : Bool), u ∈ arr.toList → hashIs c u = b →
          env.bindings.lookup "commit" = some (.string c) →
          ArgsHaveType td [("c", .tuple [.string, .string])] [u] ∧
          Eval.Yields td (Env.extend env [("c", .tuple [.string, .string])] [u])
            (.equals (.tupleGet (.varRef "c") 0) (.varRef "commit")) (.bool b) := by
        intro env u b hu hb henv
        obtain ⟨h, m, rfl⟩ := harr u hu
        subst hb
        refine ⟨.cons "c" (IsCommitEntry.hasType ⟨h, m, rfl⟩) .nil, ?_⟩
        exact .equals (.tupleGet (.varRef (by yields_lookup)) rfl)
          (.varRef (v := .string c) (by simp [Env.extend, Env.lookup, List.lookup, henv]))
          (by simp [Value.beq?, hashIs])
      rcases Eval.Yields.first_or_none (hashIs c) arr.toList with
        ⟨pre, w, post, hsplit, hpre, hw⟩ | hall
      · have hn := hbase c hc pre.length (findIdx?_of_first hsplit hpre hw)
        obtain ⟨happ, hgood'⟩ :=
          addCommitRef.apply_good (gs := gs) hsd ⟨refs, arr, rfl, harr, hbase, hrefs⟩ hn
        refine ⟨_, ?_, _, rfl, .inr ⟨s, _, rfl, hgood'⟩⟩
        refine .optionMatch_none (.varRef (by yields_lookup))
          (.let_ (.tupleGet (.varRef (by yields_lookup)) rfl)
            (.let_ (.arrayToList (.structGet (.varRef (by yields_lookup)) rfl)) ?_))
        refine .optionMatch_some (.listFindIndex_found (pre := pre) (w := w) (post := post)
          (by rw [← hsplit]; exact .varRef (by yields_lookup)) .lam ?_ ?_ ?_) ?_
        · exact fun u hu => hcall _ u false (by rw [hsplit]; exact List.mem_append_left _ hu)
            (hpre u hu) (by yields_lookup)
        · exact .cons "c" (IsCommitEntry.hasType
            (harr w (by rw [hsplit]; exact List.mem_append_right _ List.mem_cons_self))) .nil
        · exact (hcall _ w true (by rw [hsplit]; exact List.mem_append_right _ List.mem_cons_self)
            hw (by yields_lookup)).2
        · exact Eval.ESome _ (Eval.Yields.tupleNew (.cons (.tupleGet (.varRef (by yields_lookup)) rfl)
            (.cons (.app_global (by yields_lookup using hDeclares.addCommitRef) (by yields_lookup)
              (.cons (.varRef (by yields_lookup)) (.cons (.varRef (by yields_lookup)) .nil))
              (by yields_lookup using happ)) .nil)))
      · refine ⟨_, ?_, _, rfl, .inl rfl⟩
        refine .optionMatch_none (.varRef (by yields_lookup))
          (.let_ (.tupleGet (.varRef (by yields_lookup)) rfl)
            (.let_ (.arrayToList (.structGet (.varRef (by yields_lookup)) rfl)) ?_))
        refine .optionMatch_none (.listFindIndex_notFound (.varRef (by yields_lookup)) .lam ?_)
          (Eval.ENone _)
        exact fun u hu => hcall _ u false hu (hall u hu) (by yields_lookup)
    · exact ⟨_, Eval.Yields.optionMatch_some (.varRef (by yields_lookup))
        (.varRef (by yields_lookup)), _, rfl, .inr ⟨s', info', rfl, hinfo'⟩⟩
  obtain ⟨v, hv, o, rfl, hgood⟩ := key
  exact ⟨o, .EApply _ (.cons "commit" (.string c) (.cons "perRepositoryInfo"
    (hmap.hasType hsd) .nil)) hv, hgood⟩

/-- A call has a value: the one `unreachable` — the read of a referenced repository's base
revision — is never reached, given `BaseRevisionExists`. -/
theorem assignCommitsToRepositoryHistories.apply_exists {td : TypeDecls} {gs : Globals}
    {historyIndex commitsInChange : Value}
    (hDeclares : Model.Declares td gs)
    (hHistory : historyIndex.HasType td
      (.list (.tuple [.string, .array (.tuple [.string, .string])])))
    (hCommits : commitsInChange.HasType td (.list .string))
    (hBase : BaseRevisionExists historyIndex commitsInChange) :
    ∃ v, assignCommitsToRepositoryHistories.Apply td gs [historyIndex, commitsInChange] v := by
  have hsd := hDeclares.perRepositoryInfo
  have hargs : ArgsHaveType td assignCommitsToRepositoryHistories.parameters
      [historyIndex, commitsInChange] := .cons "historyIndex" hHistory (.cons "commitsInChange" hCommits .nil)
  cases hHistory with
  | @list entries _ hentries =>
  cases hCommits with
  | @list cvs _ hcvs =>
  obtain ⟨commits, rfl⟩ := strings_of_hasType (.list hcvs : (Value.list cvs).HasType td _)
  suffices h : ∃ v, Eval.Yields td (assignCommitsToRepositoryHistories.callEnv gs
      [.list entries, .list (commits.map .string)]) assignCommitsToRepositoryHistories.body v ∧ True by
    obtain ⟨v, hv, -⟩ := h
    exact ⟨v, .EApply _ hargs hv⟩
  simp only [assignCommitsToRepositoryHistories]
  -- The map from each path to its history.
  refine Eval.Yields.exists_let_P (fun w => ∃ kvs, w = .hashmap kvs ∧ MapGood commits kvs) _ ?_ ?_
  · refine Eval.Yields.exists_listFoldl_inv _ (.varRef (by yields_lookup)) .hashmapEmpty .lam
      ⟨[], rfl, by simp [MapGood]⟩ ?_
    intro acc u hu ⟨kvs, hacc, hmap⟩
    subst hacc
    have huTy := hentries u hu
    obtain ⟨p, arr, rfl, harr⟩ := historyEntry_of_hasType huTy
    refine ⟨.cons "acc" (hmap.hasType hsd) (.cons "entry" huTy .nil), ?_⟩
    obtain ⟨kvs', herase⟩ := erase?_string (fun q hq => (hmap q hq).1) p
    exact ⟨_, .hashmapPut (.varRef (by yields_lookup)) (.tupleGet (.varRef (by yields_lookup)) rfl)
      (.structNew (.cons "referencedCommits" .lnil
        (.cons "repoCommits" (.tupleGet (.varRef (by yields_lookup)) rfl) .nil))) herase,
      _, rfl, hmap.insert ⟨[], arr, rfl, harr, hBase entries commits rfl rfl _ arr hu, by simp⟩
        herase⟩
  intro w0 _ ⟨kvs0, hw0, hmap0⟩
  subst hw0
  -- Each commit of the changeset assigned to the first repository holding it.
  refine Eval.Yields.exists_let_P (fun w => ∃ kvs ws, w = .tuple [.hashmap kvs, .list ws] ∧
    MapGood commits kvs ∧ ∀ x ∈ ws, ∃ s : String, x = .string s) _ ?_ ?_
  · refine Eval.Yields.exists_listFoldl_inv _ (.varRef (by yields_lookup))
      (.tupleNew (.cons (.varRef (by yields_lookup)) (.cons .lnil .nil))) .lam
      ⟨kvs0, [], rfl, hmap0, by simp⟩ ?_
    intro acc u hu ⟨kvs, ws, hacc, hmap, hws⟩
    subst hacc
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hu
    have hsTy : (Value.tuple [.hashmap kvs, .list ws]).HasType td
        (.tuple [.hashmap .string (.struct "PerRepositoryInfo"), .list .string]) :=
      .tuple rfl (by
        intro q hq
        simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
          or_false] at hq
        rcases hq with rfl | rfl
        · exact hmap.hasType hsd
        · exact hasType_strings hws)
    refine ⟨.cons "s" hsTy (.cons "commit" (.string c) .nil), ?_⟩
    obtain ⟨o, happ, hfound⟩ := findCommitRepoIndex.apply_good hDeclares hc hmap
    rcases hfound with rfl | ⟨s, info, rfl, hinfo⟩
    · refine ⟨_, .optionMatch_none
        (.app_global (by yields_lookup using hDeclares.findCommitRepoIndex) (by yields_lookup)
          (.cons (.varRef (by yields_lookup)) (.cons (.tupleGet (.varRef (by yields_lookup)) rfl)
            .nil)) (by yields_lookup using happ))
        (.tupleNew (.cons (.tupleGet (.varRef (by yields_lookup)) rfl)
          (.cons (.lcons (.varRef (by yields_lookup)) (.tupleGet (.varRef (by yields_lookup)) rfl))
            .nil))), kvs, _, rfl, hmap, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨c, rfl⟩
      · exact hws x hx
    · obtain ⟨kvs', herase⟩ := erase?_string (fun q hq => (hmap q hq).1) s
      exact ⟨_, .optionMatch_some
        (.app_global (by yields_lookup using hDeclares.findCommitRepoIndex) (by yields_lookup)
          (.cons (.varRef (by yields_lookup)) (.cons (.tupleGet (.varRef (by yields_lookup)) rfl)
            .nil)) (by yields_lookup using happ))
        (.tupleNew (.cons (.hashmapPut (.tupleGet (.varRef (by yields_lookup)) rfl)
            (.tupleGet (.varRef (by yields_lookup)) rfl) (.tupleGet (.varRef (by yields_lookup)) rfl)
            herase)
          (.cons (.tupleGet (.varRef (by yields_lookup)) rfl) .nil))),
        _, ws, rfl, hmap.insert hinfo herase, hws⟩
  rintro w1 _ ⟨kvs1, ws1, hw1, hmap1, -⟩
  subst hw1
  refine Eval.Yields.exists_let_P (fun w => w = .list ws1) _
    ⟨_, .tupleGet (.varRef (by yields_lookup)) rfl, rfl⟩ ?_
  rintro _ _ rfl
  -- Each repository's referenced indices sorted.
  refine Eval.Yields.exists_let_P (fun w => ∃ kvs, w = .hashmap kvs ∧ MapGood commits kvs) _ ?_ ?_
  · refine Eval.Yields.exists_hashmapMap_R (fun _ w => InfoGood commits w)
      (.tupleGet (.varRef (by yields_lookup)) rfl) .lam ?_ ?_
    · rintro ⟨k, info⟩ hp
      obtain ⟨⟨s, hs⟩, hinfo⟩ := hmap1 _ hp
      simp only at hs
      subst hs
      refine ⟨.cons "_repoPath" (.string s) (.cons "info" (hinfo.hasType hsd) .nil), ?_⟩
      obtain ⟨refs, arr, rfl, harr, hbase, hrefs⟩ := hinfo
      refine Eval.Yields.exists_structUpdate_one
        (fun u => ∃ refs', u = .list refs' ∧ refs'.Perm refs) (.varRef (by yields_lookup)) ?_ ?_
      · exact Eval.Yields.exists_listSortOn_R (fun k => ∃ i : Int, k = .int i)
          (.structGet (.varRef (by yields_lookup)) rfl) .lam
          (fun u hu => by
            obtain ⟨n, rfl, -⟩ := hrefs u hu
            exact ⟨.cons "i" (.int _) .nil, _, .varRef (by yields_lookup), _, rfl⟩)
          (fun k k' ⟨i, hi⟩ ⟨j, hj⟩ => by subst hi hj; simp [Value.cmp?])
          (fun vs' hperm => ⟨vs', rfl, hperm⟩)
      · rintro u ⟨refs', rfl, hperm⟩
        exact ⟨refs', arr, by simp [FieldValues.update, List.lookup], harr, hbase,
          fun r hr => hrefs r (hperm.mem_iff.mp hr)⟩
    · intro kvs' hq
      refine ⟨kvs', rfl, fun q hq' => ?_⟩
      obtain ⟨p, hp, hk, hgood⟩ := hq q hq'
      obtain ⟨⟨s, hs⟩, -⟩ := hmap1 p hp
      exact ⟨⟨s, hk.trans hs⟩, hgood⟩
  intro w3 _ ⟨kvs2, hw3, hmap2⟩
  subst hw3
  -- One repository per referenced history, one path per unreferenced one.
  refine Eval.Yields.exists_let_P (fun w => ∃ rs ws, w = .tuple [.list rs, .list ws] ∧
    (∀ r ∈ rs, r.HasType td (.struct "Repository")) ∧ ∀ x ∈ ws, ∃ s : String, x = .string s)
    _ ?_ ?_
  · refine Eval.Yields.exists_listFoldl_inv _ (.hashmapToList (.varRef (by yields_lookup)))
      (.tupleNew (.cons .lnil (.cons .lnil .nil))) .lam ⟨[], [], rfl, by simp, by simp⟩ ?_
    intro acc u hu ⟨rs, ws, hacc, hrs, hws⟩
    subst hacc
    obtain ⟨⟨k, info⟩, hp, rfl⟩ := List.mem_map.mp hu
    obtain ⟨⟨p, hk⟩, hinfo⟩ := hmap2 _ hp
    simp only at hk
    subst hk
    have hsTy : (Value.tuple [.list rs, .list ws]).HasType td
        (.tuple [.list (.struct "Repository"), .list .string]) :=
      .tuple rfl (by
        intro q hq
        simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
          or_false] at hq
        rcases hq with rfl | rfl
        · exact .list hrs
        · exact hasType_strings hws)
    have heTy : (Value.tuple [.string p, info]).HasType td
        (.tuple [.string, .struct "PerRepositoryInfo"]) :=
      .tuple rfl (by simp [hinfo.hasType hsd])
    refine ⟨.cons "s" hsTy (.cons "entry" heTy .nil), ?_⟩
    obtain ⟨refs, arr, rfl, harr, hbase, hrefs⟩ := hinfo
    refine Eval.Yields.exists_let_P (fun w => w = .string p) _
      ⟨_, .tupleGet (.varRef (by yields_lookup)) rfl, rfl⟩ ?_
    rintro _ _ rfl
    refine Eval.Yields.exists_let_P (fun w => w = .struct "PerRepositoryInfo"
      [("referencedCommits", .list refs), ("repoCommits", .array arr)]) _
      ⟨_, .tupleGet (.varRef (by yields_lookup)) rfl, rfl⟩ ?_
    rintro _ _ rfl
    rcases refs with _ | ⟨rc, rcs⟩
    · refine ⟨_, .listMatch_nil (.structGet (.varRef (by yields_lookup)) rfl)
        (.tupleNew (.cons (.tupleGet (.varRef (by yields_lookup)) rfl)
          (.cons (.lcons (.varRef (by yields_lookup)) (.tupleGet (.varRef (by yields_lookup)) rfl))
            .nil))), rs, _, rfl, hrs, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨p, rfl⟩
      · exact hws x hx
    obtain ⟨vl, hlast, hmem⟩ := lastIndex.apply_mem hDeclares rcs rc
      (fun r hr => by obtain ⟨n, rfl, -⟩ := hrefs r hr; exact ⟨_, rfl⟩)
    obtain ⟨n, rfl, hn⟩ := hrefs _ hmem
    obtain ⟨h, m, hw⟩ := harr arr[n + 1] (Array.getElem_mem_toList hn)
    have hidx : Value.arrayIndex? arr ((n : Int) + 1) = some (.tuple [.string h, .string m]) := by
      rw [← hw]
      simp only [Value.arrayIndex?, show ¬((n : Int) + 1 < 0) by omega, ite_false]
      simp [hn]
    refine Eval.Yields.exists_listMatch_cons_P (.structGet (.varRef (by yields_lookup)) rfl) ?_
    refine Eval.Yields.exists_let_P (fun w => w = .int n) _
      ⟨_, .app_global (by yields_lookup using hDeclares.lastIndex) (by yields_lookup)
        (.cons (.varRef (by yields_lookup)) (.cons (.varRef (by yields_lookup)) .nil))
        (by yields_lookup using hlast), rfl⟩ ?_
    rintro _ _ rfl
    refine Eval.Yields.exists_optionMatch_some_P
      (.arrayIndex (.structGet (.varRef (by yields_lookup)) rfl) (.plus (.varRef (by yields_lookup))
        .intLit) hidx) ?_
    -- The repository's name: its path's last component, or the path itself.
    have hname : ∀ env : Env, env.lookup "repoPath" = some (.string p) →
        Eval.Yields td env (.optionMatch (.filePathFileName (.varRef "repoPath"))
          (.varRef "repoPath") "n" (.varRef "n")) (.string (p.posixFileName.getD p)) := by
      intro env henv
      cases hfn : p.posixFileName with
      | none =>
        have := Eval.Yields.filePathFileName (td := td) (Eval.Yields.varRef henv)
        rw [hfn] at this
        exact .optionMatch_none this (.varRef henv)
      | some nm =>
        have := Eval.Yields.filePathFileName (td := td) (Eval.Yields.varRef henv)
        rw [hfn] at this
        exact .optionMatch_some this (.varRef rfl)
    refine Eval.Yields.exists_let_P (fun w => w = .string (p.posixFileName.getD p)) _
      ⟨_, hname _ (by yields_lookup), rfl⟩ ?_
    rintro _ _ rfl
    refine Eval.Yields.exists_let_P (fun w => ∃ cs, w = .list cs ∧
      ∀ x ∈ cs, x.HasType td (.tuple [.struct "GitRevision", .string])) _
      (Eval.Yields.exists_listMap_R (fun x => x.HasType td (.tuple [.struct "GitRevision", .string]))
        (.arrayToList (.structGet (.varRef (by yields_lookup)) rfl)) .lam ?_
        (fun vs' h => ⟨vs', rfl, h⟩)) ?_
    · intro u hu
      obtain ⟨h', m', rfl⟩ := harr u hu
      refine ⟨.cons "c" (IsCommitEntry.hasType ⟨h', m', rfl⟩) .nil, _,
        .tupleNew (.cons (.structNew (.cons "hash" (.tupleGet (.varRef (by yields_lookup)) rfl) .nil))
          (.cons (.tupleGet (.varRef (by yields_lookup)) rfl) .nil)), ?_⟩
      refine .tuple rfl ?_
      intro q hq
      simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
        or_false] at hq
      rcases hq with rfl | rfl
      · exact gitRevision_hasType hDeclares.gitRevision
      · exact .string _
    rintro _ _ ⟨cs, rfl, hcs⟩
    refine ⟨_, .let_ (.structNew (.cons "name" (.varRef (by yields_lookup))
        (.cons "path" (.varRef (by yields_lookup))
          (.cons "baseRevision" (.structNew (.cons "hash" (.tupleGet (.varRef (by yields_lookup)) rfl)
            .nil)) (.cons "commits" (.varRef (by yields_lookup)) .nil)))))
      (.tupleNew (.cons (.lcons (.varRef (by yields_lookup)) (.tupleGet (.varRef (by yields_lookup)) rfl))
        (.cons (.tupleGet (.varRef (by yields_lookup)) rfl) .nil))), _, ws, rfl, ?_, hws⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact repository_hasType hDeclares.repository hDeclares.gitRevision hcs
    · exact hrs r hr
  rintro w4 _ ⟨rs, ws2, hw4, hrs, -⟩
  subst hw4
  refine Eval.Yields.exists_let_P (fun w => w = .list rs) _
    ⟨_, .tupleGet (.varRef (by yields_lookup)) rfl, rfl⟩ ?_
  rintro _ _ rfl
  refine Eval.Yields.exists_let_P (fun w => w = .list ws2) _
    ⟨_, .tupleGet (.varRef (by yields_lookup)) rfl, rfl⟩ ?_
  rintro _ _ rfl
  -- Success when nothing is missing on either side, failure otherwise.
  cases hb : (ws1.isEmpty && ws2.isEmpty)
  · refine Eval.Yields.exists_ite_false_P (by
      rw [← hb]
      exact .boolAnd (.equals (.varRef (by yields_lookup)) .lnil (beq?_nil _)) fun _ =>
        (.equals (.varRef (by yields_lookup)) .lnil (beq?_nil _))) ?_
    exact ⟨_, .exceptError (.structNew (.cons "commitsWithoutRepository" (.varRef (by yields_lookup))
      (.cons "repositoriesWithoutCommits" (.varRef (by yields_lookup)) .nil))), trivial⟩
  · refine Eval.Yields.exists_ite_true_P (by
      rw [← hb]
      exact .boolAnd (.equals (.varRef (by yields_lookup)) .lnil (beq?_nil _)) fun _ =>
        (.equals (.varRef (by yields_lookup)) .lnil (beq?_nil _))) ?_
    refine Eval.Yields.exists_exceptOk_P (Eval.Yields.exists_listSortOn_R
      (fun k => ∃ s : String, k = .string s) (.varRef (by yields_lookup)) .lam ?_
      (fun k k' ⟨a, ha⟩ ⟨b, hb⟩ => by subst ha hb; simp [Value.cmp?]) (fun _ _ => trivial))
    intro r hr
    obtain ⟨w, hw, hwTy⟩ := Value.hasType_field (hrs r hr) hDeclares.repository
      (f := "name") (t := .string) rfl
    cases hwTy with
    | string s =>
      exact ⟨.cons "r" (hrs r hr) .nil, _, .structGet (.varRef (by yields_lookup)) hw, s, rfl⟩

/-- Whatever `assignCommitsToRepositoryHistories` returns is a list of repositories or the
errors that kept it from producing one. -/
theorem assignCommitsToRepositoryHistories.apply_hasType {td : TypeDecls} {gs : Globals}
    {args : List Value} {v : Value} (hDeclares : Model.Declares td gs)
    (hWellTyped : Globals.WellTyped td gs)
    (h : assignCommitsToRepositoryHistories.Apply td gs args v) :
    v.HasType td (.except (.struct "RepositoryErrors") (.list (.struct "Repository"))) :=
  h.hasType hWellTyped (hWellTyped _ _ hDeclares.assignCommitsToRepositoryHistories)

/-- `assignCommitsToRepositoryHistories` never goes wrong and always answers, with a value of its
declared type.

`hDeclares` resolves the three helpers the body calls and the structs it builds; `hHistory` and
`hCommits` are the arguments' types.  `hBase` is the one invariant spent, on the body's
`unreachable`: a referenced commit's base revision is the history entry after the oldest of them,
and it exists because every commit of the changeset a history holds has an older one after it. -/
@[lgtm_progress, lgtm_result]
theorem assignCommitsToRepositoryHistories.progress {td : TypeDecls} {gs : Globals}
    {historyIndex commitsInChange : Value}
    (hDeclares : Model.Declares td gs)
    (hWellTyped : Globals.WellTyped td gs)
    (hHistory : historyIndex.HasType td
      (.list (.tuple [.string, .array (.tuple [.string, .string])])))
    (hCommits : commitsInChange.HasType td (.list .string))
    (hBase : BaseRevisionExists historyIndex commitsInChange) :
    ¬Stuck td (assignCommitsToRepositoryHistories.callEnv gs [historyIndex, commitsInChange])
        assignCommitsToRepositoryHistories.body ∧
      ∃ v, assignCommitsToRepositoryHistories.Apply td gs [historyIndex, commitsInChange] v ∧
        v.HasType td (.except (.struct "RepositoryErrors") (.list (.struct "Repository"))) := by
  obtain ⟨v, happly⟩ := assignCommitsToRepositoryHistories.apply_exists hDeclares hHistory hCommits hBase
  refine ⟨?_, v, happly, apply_hasType hDeclares hWellTyped happly⟩
  cases happly with
  | EApply _ _ hbody => exact Eval.not_stuck hbody

end
