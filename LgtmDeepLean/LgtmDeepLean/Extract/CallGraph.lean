module

public import LgtmDeepLean.Lang.IR
public import LgtmDeepLean.Extract.Expr

/-! # The call graph

Functions are emitted callee-first.  Strongly connected components (mutual recursion) are found
with Tarjan's algorithm and then ordered so that each comes after everything it calls, ties and
members going in program order. -/

@[expose] public section

namespace Extract

/-- The globals `e` refers to, called or used as a value, in order of first occurrence.
`globals` are the names of the program's functions; `locals` are bound and shadow them. -/
partial def callees (globals : List String) (locals : List String) (e : Expression) :
    List String :=
  (go locals e).foldl (fun acc g => if acc.contains g then acc else acc ++ [g]) []
where
  go (locals : List String) : Expression → List String
  | .varRef x => if !locals.contains x && globals.contains x then [x] else []
  | .lam ps b => go (ps.map (·.1) ++ locals) b
  | .app f as => go locals f ++ as.flatMap (go locals)
  | .boolLit _ | .intLit _ | .stringLit _ | .optionNone _ | .lnil _ | .hashmapEmpty .. |
    .unreachable .. => []
  | .ite c a b => go locals c ++ go locals a ++ go locals b
  | .boolAnd a b | .boolOr a b | .equals a b | .lt a b | .le a b | .plus a b | .minus a b |
    .min a b | .max a b | .lcons a b | .listIndex a b | .listFilter a b | .listMap a b |
    .listFlatMap a b | .listFindIndex a b | .listSortOn a b | .listSortBy a b | .hashmapGet a b |
    .hashmapMap a b | .arrayIndex a b => go locals a ++ go locals b
  | .boolNot a | .stringLength a | .optionSome a | .exceptOk _ a | .exceptError _ a |
    .listLength a | .listReverse a | .hashmapToList a | .structGet a _ | .tupleGet a _ |
    .arrayToList a | .arrayFromList a | .filePathFileName a =>
    go locals a
  | .hashmapPut m k v | .listFoldl m k v => go locals m ++ go locals k ++ go locals v
  | .let_ y v b => go locals v ++ go (y :: locals) b
  | .structNew _ fes => fes.flatMap (go locals ·.2)
  | .structUpdate s fes => go locals s ++ fes.flatMap (go locals ·.2)
  | .indNew _ _ as => as.flatMap (go locals)
  | .tupleNew es => es.flatMap (go locals)
  | .indMatch s alts => go locals s ++ alts.flatMap fun (_, xs, b) => go (xs ++ locals) b
  | .optionMatch s n y b => go locals s ++ go locals n ++ go (y :: locals) b
  | .exceptMatch s y eb z ob => go locals s ++ go (y :: locals) eb ++ go (z :: locals) ob
  | .listMatch s n h t b => go locals s ++ go locals n ++ go (h :: t :: locals) b

/-- Each function of `p` with the functions it refers to, in program order. -/
def callGraph (p : Program) : List (String × List String) :=
  let names := p.funcDecls.map (·.name)
  p.funcDecls.map fun d =>
    let cs := callees names (d.parameters.map (·.1)) d.body
    (d.name, names.filter cs.contains)

/-- Each function of `p` with the functions that refer to it, in program order. -/
def callers (p : Program) : List (String × List String) :=
  let g := callGraph p
  g.map fun (f, _) => (f, (g.filter fun (_, cs) => cs.contains f).map (·.1))

/-- The functions extraction starts from: the public ones and the `@[lgtm, private_api]` ones. -/
def extractionRoots (p : Program) : List String :=
  (p.funcDecls.filter fun d => d.isPublic || d.isExported).map (·.name)

/-- The functions of `p` reachable from `roots` through `callGraph`, in program order. -/
def reachableFrom (p : Program) (roots : List String) : List String := Id.run do
  let g := callGraph p
  let mut seen : List String := []
  let mut todo := roots
  while true do
    match todo with
    | [] => break
    | f :: rest =>
      todo := rest
      if seen.contains f then continue
      seen := f :: seen
      todo := ((g.lookup f).getD []) ++ todo
  return (g.map (·.1)).filter seen.contains

/-- `p` with only the functions in `names`. -/
def _root_.Program.restrictTo (p : Program) (names : List String) : Program :=
  { p with funcDecls := p.funcDecls.filter (names.contains ·.name) }

structure TarjanState where
  index : Nat := 0
  indices : List (Nat × Nat) := []
  lowlinks : List (Nat × Nat) := []
  stack : List Nat := []
  sccs : List (List Nat) := []

/-- Tarjan's strongly connected components of the graph on `0..n-1` with successors `succ`. -/
partial def tarjan (n : Nat) (succ : Nat → List Nat) : List (List Nat) :=
  let rec visit (v : Nat) : StateM TarjanState Unit := do
    let s ← get
    set { s with index := s.index + 1, indices := (v, s.index) :: s.indices,
                 lowlinks := (v, s.index) :: s.lowlinks, stack := v :: s.stack }
    for w in succ v do
      let s ← get
      match s.indices.lookup w with
      | none =>
        visit w
        let s ← get
        let lw := (s.lowlinks.lookup w).getD 0
        let lv := (s.lowlinks.lookup v).getD 0
        set { s with lowlinks := (v, min lv lw) :: s.lowlinks }
      | some iw =>
        if s.stack.contains w then
          let lv := (s.lowlinks.lookup v).getD 0
          set { s with lowlinks := (v, min lv iw) :: s.lowlinks }
    let s ← get
    if s.lowlinks.lookup v == s.indices.lookup v then
      let i := s.stack.idxOf v
      let comp := s.stack.take (i + 1)
      set { s with stack := s.stack.drop (i + 1), sccs := comp :: s.sccs }
  let run : StateM TarjanState Unit := do
    for v in List.range n do
      if ((← get).indices.lookup v).isNone then visit v
  (run.run {}).2.sccs

/-- The functions of `p` in the order they are emitted: grouped into strongly connected
components, each after every component it calls, ties broken by program order and the members of
a component in program order. -/
def topoOrder (p : Program) : List (List String) := Id.run do
  let g := callGraph p
  let names := g.map (·.1)
  let n := names.length
  let succ (i : Nat) : List Nat :=
    ((g[i]?.map (·.2)).getD []).filterMap names.idxOf?
  let comps := ((tarjan n succ).map (·.mergeSort (· ≤ ·))).mergeSort fun a b => a.head! ≤ b.head!
  -- Kahn's algorithm over the condensation, choosing the ready component that comes first.
  let compOf (i : Nat) : Nat := (comps.findIdx? (·.contains i)).getD 0
  let deps : List (List Nat) := comps.map fun c =>
    ((c.flatMap succ).map compOf).filter (· != compOf c.head!)
  let mut done : List Nat := []
  let mut out : List (List String) := []
  for _ in comps do
    match (List.range comps.length).find? fun k =>
        !done.contains k && (deps[k]!).all done.contains with
    | some k =>
      done := done ++ [k]
      out := out ++ [(comps[k]!).map fun i => names[i]!]
    | none => pure ()
  return out

end Extract

end
