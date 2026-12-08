This component will extract the executable part of the LgtmLean model into elisp.
The input to the extractor is the `modelProgram` defined in Model/Program.lean.

# Basic Design

The rendering should:
1. Translate the embedded DSL values into s-expressions (represented using SExpr.lean).
2. The s-expressions render directly into strings that can be output.
3. In the result, all of the type definitions should come before any function definitions.
4. The function definitions should be sorted topologically according to the call graph.
5. All functions and types should have a `lgtm` prefix when extracted; functions and types in the public API should have a `lgtm-` prefix, while the rest should have a `lgtm--` prefix.
6. Extend the IR syntax in the Lang submodule to define an attribute or extension to the @[lgtm] decorator to let definitions be marked as public (e.g., call it public_api). Mark the fact that functions are public as a field of each declaration.
7. Each builtin operation (the Expression type) should be translated into its elisp form.  For non-trivial translations, put them in prelude.el (which already exists).
8. The extracted elisp file should syntactically insert prelude.el at the beginning.

There should be a top-level extractor function that takes the `Program` as an input and produces an s-expression value.
Another top-level function should write the s-expression to a named file (the default in the binary should be `lgtm-core-lean.el`).

When extracting docstrings, wrap them according to emacs's rules to avoid warnings.

Set the extracted file to use lexical binding.

## Unreachable

There will be special translation rules for the `unreachable` statement.  LGTM is proving that all of the `unreachable` statements are all actually unreachable through progress theorems.

1. Add an annotation that can be applied to top-level functions to mark them as the progress and guaranteed result theorems for a top-level function.
2. A top-level function can only be extracted if it has the two required theorem types.
3. Add a translation-time check that all reachable calls to `unreachable` are guarded by progress theorems
4. Extract any match that has an `unreachable` branch into just the other branch, completely discarding the unreachable branch
5. Add a flag to the translator that does extract `unreachable` as calls to elisp `error`

## Disambiguation

In the translation of the `hashmap` type to elisp, use the built-in elisp hashtable.

# Initial Functions

Initially, mark the following functions as part of the public API:
- `cancelCommentCreation`
- `completeCommentWithContent`

# Testing

Generate property tests that run in elisp to validate the translation.  Execute under `emacs -Q`.  Set up a harness to run these tests from Lean as a separate executable that is run via `lake test`.

The testing will require implementing a concrete interpreter for the DSL language.  Write and prove a soundness theorem in `Lang/Interp/Sound.lean`.

# Context / Prior Art

For context, you can examine the extractor from LgtmShallowLean, which accomplished something similar using Lean metaprogramming over the shallow embedding.  This deep embedding translator should be much simpler.


# Detailed Implementation Plan

## 0. Facts the plan rests on

- `Eval` is relational only; there is no executable evaluator yet (§6 adds one).
- The IR is typed, so the extractor can ask `Expression.infer td ctx` for the type of any subexpression.
  Representation choices that depend on a type (option boxing, comparisons, struct accessors) are made
  from it.
- `Stuck` deliberately excludes `unreachable` (`Stuck.not_unreachable`).  `¬Stuck` alone therefore
  does not rule out reaching one.  `∃ v, f.Apply td gs args v` does, because `Eval` has no rule for
  `unreachable`.  These are the two theorem types §5 requires: *progress* (`¬Stuck ... f.body`) and
  *guaranteed result* (`∃ v, f.Apply ...`).  The existing `*.progress` theorems state both as one
  conjunction.
- Elisp evaluation order is observable: configuration callbacks (`createComment`, ...) reach the
  server.  The translation keeps `Eval`'s operand order and laziness.
- Sorting is `List.mergeSort` (`Value.sortWith`, `Value.sortByKey`).  For `sortBy` with an arbitrary
  comparator, the result depends on the algorithm.
- Hashmap order is observable: `EHashmapPut` erases and conses at the front, and `EHashmapToList`
  returns that order.  `CommentThreads.toThreadsOrdered` maps over `Map.toList(...)`.

## 1. Runtime representation

| IR type | elisp |
|---|---|
| `bool` | `t` / `nil` |
| `int` | integer (bignums match `Int`) |
| `string` | string |
| `list t` | proper list |
| `tuple ts` | vector `[a b ...]` |
| `struct S` | `cl-defstruct` record with read-only slots in declaration order, a positional constructor and a keyword constructor |
| `ind I` | nullary ctor: symbol `<type-prefix>-<ctor>`; otherwise vector `[<type-prefix>-<ctor> a b ...]` |
| `except e a` | `[lgtm-except-ok v]` / `[lgtm-except-error e]` |
| `option t` | type-directed (below) |
| `hashmap k v` | `(make-hash-table :test #'equal)`, treated as immutable (every put copies) |
| `fn ...` | closure (the file uses `lexical-binding: t`), or `#'name` for a global |

**Option boxing.**  `Ty.canBeNil td t` is true for `bool`, `list _` and `option _`.  It is false for
everything else; a hashmap is a hash table, never `nil`.  `option t` is *unboxed* (`nil` / `v`) when
`¬canBeNil t`, and *boxed* (`nil` / `(list v)`) otherwise.  The rule lives in one place,
`Extract/Repr.lean`, and is used by the translator, the test value renderer and the comparator
generator.  Public signatures with a boxed option (e.g. `getRemoteConversations : ... -> option (list
...)`) get the boxing called out in their generated docstring.

**Hash table order.**  The prelude guarantees one property: `maphash` visits entries in the order
they were last *put*.  This rests on Emacs never reordering a table with no removals, and on
`copy-hash-table` keeping that order.  It is undocumented Emacs behaviour, so a dedicated property
test (§7) pins it down.  To get there:
- `lgtm--hash-map-insert` copies the table when the key is absent.
- When the key is present, `lgtm--hash-map-insert` rebuilds the table, skipping the old binding, and
  then puts the key last.  The table never sees `remhash`.
- `lgtm--hash-map-to-list` conses during `maphash`, so newest comes first.  That is exactly
  `EHashmapPut`/`EHashmapToList`.
- `lgtm--hash-map-map` keeps the order (copy, then overwrite in place).

Keys are comparable values (`Ty.comparable`), so `equal`/`sxhash-equal` over records, vectors,
strings and integers agrees with `Value.beq?`.

## 2. IR and syntax: visibility (`Lang/IR.lean`, `Lang/Syntax.lean`)

1. Add `isPublic : Bool := false` to `FuncDecl`, `StructDecl` and `InductiveDecl`.  Nothing uses
   `.mk` or anonymous constructors for these, and the `ToExpr` derivations pick the field up
   automatically.
2. Syntax `@[lgtm, public_api] def | structure | inductive ...`, spelled like `@[lgtm, forward]`
   (`"@[" &"lgtm" ", " &"public_api" "] "`, because `@[lgtm]` is a single token).  Turn the bodies of
   the existing `elab_rules` into `meta def`s taking `isPublic`, shared by both spellings.  The
   generated literal sets `isPublic := true`.  `private` (Lean visibility) is orthogonal.
3. Mark `cancelCommentCreation` and `completeCommentWithContent`.  Types are *not* public unless
   marked; `lgtm.el` today uses `lgtm--state-...` accessors, which stay valid.
4. Add tests to `Lang/Syntax/Tests.lean` (flag set, `private` combined with `public_api`).  Document
   the marker in `Syntax.md`.

## 3. Extraction infrastructure (`Extract/`)

- `SExpr.lean`: add `raw : String → SExpr` (the prelude) and `comment : String → SExpr`, plus
  `renderFile : List SExpr → String` (blank line between top-level forms).  Extend
  `escapeLispString` as §4.3 requires.
- `Names.lean`:
  - `kebab` maps `.` to `-` and camelCase to kebab (`CommentThreads.asAlist` →
    `comment-threads-as-alist`; `URLParser` → `url-parser`).
  - `globalName isPublic s` prefixes `lgtm-` or `lgtm--`.
  - Struct names give `<name>--create` for the positional constructor, `make-<name>` for the
    keyword constructor and `<name>-<field>` for accessors;
    constructor tags are `<type-name>-<ctor>`.
  - Locals are kebab-cased without a prefix.  Names that would become `t`, `nil` or a `:keyword` are
    renamed.
  - An injectivity check per namespace (globals plus tags; fields within a struct; locals within a
    scope) makes extraction fail when two IR names collide.  As implemented, the top level is
    split into elisp namespaces checked separately, prelude names included: functions (functions,
    struct constructors, predicates and accessors), variables (constants, `cl-struct-*-tags`) and
    symbols used as data (constructor and except tags, struct type names).  One combined namespace
    rejects the model: the accessor of `Comment.ref` and the struct `CommentRef` are both
    `lgtm--comment-ref`.  Locals are checked over a whole function body.
  - Fresh temporaries come from a counter (`lgtm--tN`), checked against the locals in scope.
- `Repr.lean`: `Ty.canBeNil`, `Ty.optionBoxed` (§1).
- `Options.lean`: `structure ExtractOptions where unreachableAsError : Bool := false`.

## 4. Translation

### 4.1 Expressions (`Extract/Expr.lean`)

`extractExpr : ExtractOptions → TypeDecls → Context → Scope → Expression → ExtractM SExpr`, where
`ExtractM := StateT Nat (Except String)`.  The context is extended under binders exactly as `inferE`
does.  `Scope` tracks which names are locals (they shadow globals).

Evaluation order rule: where the elisp form would evaluate operands in a different order than the
`Eval` rule, bind the non-atomic operands with `let*` first.  Atomic means a `varRef`, a literal or
a `lam`.  `ite`, `&&`, `||` and the match forms stay lazy.  An atomic local the elisp form drops (a
`structUpdate` rebinding every field, or a field given twice) is kept as `(ignore x)`, or the
byte-compiler warns about an unused variable (found by §7.4).

| Form | elisp |
|---|---|
| `lam ps b` | `(lambda (ps) b)` |
| `app (varRef g) as`, `g` a global not shadowed | `(G as...)` |
| other `app` | `(funcall f as...)` |
| `varRef` | local symbol, or `#'G` for a global used as a value |
| `let_` | `let` |
| `ite`, `boolAnd`, `boolOr`, `boolNot` | `if`, `and`, `or`, `not` |
| `equals` | `equal`.  Sound because `Ty.comparable` excludes hashmaps and fns, and records, vectors and boxed options compare structurally. |
| `lt` / `le` at `int` / `string` | `<` / `<=`, `string<` / `(not (string< b a))` |
| `lt` / `le` at option, list or tuple | `(< (CMP a b) 0)` / `(<= ...)`.  `CMP` is built from the type out of prelude combinators: `lgtm--cmp-int`, `lgtm--cmp-string`, `lgtm--cmp-option` (boxed flag), `lgtm--cmp-list`, `lgtm--cmp-tuple`.  Mirrors `Value.cmp?`. |
| `plus`, `minus`, `min`, `max` | `+`, `-`, `min`, `max` |
| `stringLength`, `listLength`, `listReverse` | `length`, `length`, `reverse` (never `nreverse`) |
| `structNew` | bind the field expressions in the written order, then call the constructor in declaration order |
| `structGet` | accessor, struct name read off the inferred type |
| `structUpdate` | bind the struct, then the new values in order, then rebuild with the constructor; untouched slots use accessors |
| `indNew` | tag symbol or `(vector 'TAG ...)` |
| `indMatch` | `pcase` with `'TAG` / `` `[TAG ,a ,b] `` patterns |
| `optionNone` / `optionSome` / `optionMatch` | `nil`; `v` or `(list v)`; `(let ((s e)) (if s (let ((x s-or-(car s))) ...) none-branch))` |
| `exceptOk` / `exceptError` / `exceptMatch` | tagged vectors; `pcase` |
| `lnil` / `lcons` / `listMatch` | `nil` / `cons` / `(let ((s e)) (if s (let ((h (car s)) (tl (cdr s))) ...) nil-branch))` |
| `listIndex` | `lgtm--list-index` (out of range or negative → none), boxed by element type |
| `listFilter`, `listMap` | `seq-filter`, `mapcar` |
| `listFlatMap` | `(apply #'append (mapcar ...))`, never `mapcan` (it is destructive) |
| `listFindIndex` | `lgtm--list-find-idx` (int, so unboxed) |
| `listSortOn` / `listSortBy` | `lgtm--sort-on` / `lgtm--sort-by`: an exact port of Lean's `List.mergeSort` (same split, same merge preference), not `sort`.  In error mode `listSortBy` is `lgtm--sort-by-checked`, which first calls the comparison on every pair as `EListSortBy` does, so one reaching `unreachable` signals (found by §7.2 property 3) |
| `hashmapEmpty` / `Put` / `Get` / `Map` / `ToList` | `(make-hash-table :test #'equal)` / `lgtm--hash-map-insert` / `gethash` with the `lgtm--hash-map-absent` sentinel, then boxed by value type / `lgtm--hash-map-map` / `lgtm--hash-map-to-list` |
| `tupleNew`, `tupleGet` | `vector`, `(aref t n)` |
| `unreachable` | §5.4 |

`prelude.el` is revised to match: order-preserving insert, merge-sort port, comparators,
`list-index`, and `(define-error 'lgtm-unreachable "lgtm: unreachable code reached")`.

### 4.2 Declarations and file layout (`Extract/Program.lean`)

- Structs: `(cl-defstruct (NAME (:constructor NAME--create (f1 ...)) (:constructor make-NAME)
  (:copier nil)) (f1 nil :read-only t) ...)`.  Extracted code uses the positional constructor; the
  keyword one is for hand-written callers.
- Inductives have no runtime definition.  Emit `(defconst NAME-constructors '(TAG ...) "...")` and a
  comment listing each constructor's data types.
- Types come in program order (structs, then inductives), before all functions.
- Functions are `(defun NAME (params) "DOC" body)`, topologically sorted (§4.4).
- File layout:
  1. `;;; lgtm-core-lean.el --- Extracted LGTM core  -*- lexical-binding: t; -*-`
  2. a "generated; do not edit" comment
  3. `(require 'cl-lib)`, `(require 'seq)`
  4. `SExpr.raw` of the prelude, embedded with `include_str "prelude.el"` (so the binary needs no
     path at run time)
  5. types
  6. functions
  7. `(provide 'lgtm-core-lean)` and the `;;; ... ends here` trailer

  Lake (4.35) does not track `include_str`, and a library's `needs = [input_file]` is awaited but
  not part of module traces, so neither rebuilds `Extract/Program.lean` on a `prelude.el` edit (and
  `touch` does not help: traces are content hashes).  `lake exe extract` therefore compares the
  embedded prelude with `LgtmDeepLean/Extract/prelude.el` when run from the package root and fails
  if they differ; remove `.lake/build/lib/lean/LgtmDeepLean/Extract/Program.trace` to rebuild.

### 4.3 Docstrings (`Extract/Docstring.lean`)

The goal is a byte-compile with no docstring warnings (enforced by §7.4):
- The first line is the first sentence of `FuncDecl.docstring`, ending in a period.  An empty
  docstring gets a generated one ("Extracted from the LGTM model function `NAME'.").
- Paragraphs are re-wrapped to ≤ 80 columns (`byte-compile-docstring-max-column`).  Fenced code
  blocks are kept verbatim; a verbatim line over 80 columns is an extraction error.
- Markdown `` `x` `` becomes `` `x' ``.  Any other `'` or `` ` `` is escaped as `\\='` / `` \\=` ``.
  `"` and `\` are escaped.
- Parameter names are mentioned upper-cased where they occur as words (checkdoc convention).
- For guarded functions (§5), append a paragraph naming the progress and result theorems and the
  hypotheses (preconditions) they assume.  It also says that behaviour outside those preconditions
  is unspecified when `unreachable` branches were dropped.

### 4.4 Call graph (`Extract/CallGraph.lean`)

- `callees : Scope → Expression → List String`: global `varRef`s that are not shadowed, whether
  called or used as a value.
- Tarjan SCCs, emitted callee-first.  Members of an SCC, and ties, follow program order, so the
  output is deterministic.  Mutual recursion through `@[lgtm, forward]` is supported.
- `callers` (the reverse graph), used by §5.3.
- As implemented, only functions reachable through `callees` from the roots (`extractionRoots`:
  the public functions; a marker for private roots would go there) are emitted and checked
  (`reachableFrom`, `Program.restrictTo`).  All types are still emitted.
  `ExtractOptions.allRoots` makes every function a root; only the test driver sets it.

### 4.5 Top-level API

- `extractProgram (opts : ExtractOptions) (g : Guarantees) (p : Program) : Except String (List
  SExpr)`.  It fails on name collisions, untypeable subexpressions, docstring violations, and §5
  violations (missing theorems, unguarded `unreachable`), considering only the functions reachable
  from the roots (§4.4).
- `writeExtraction (opts) (g) (p) (path : System.FilePath) : IO Unit`.
- Exe `extract` (`ExtractMain.lean`) is invoked as `lake exe extract [--unreachable-as-error]
  [OUT]`, where `OUT` defaults to `lgtm-core-lean.el`.  It imports `Model.Program` and
  `Extract.Guarantees` (§5.2).

## 5. `unreachable` and the guarantee annotations

### 5.1 Annotations (`Lang/Guarantee.lean`)

Two attributes go on *theorems*, because theorems come after the function, usually in another
module:
- `@[lgtm_progress]`: the conclusion contains a conjunct `¬Stuck td (FuncDecl.callEnv F gs args)
  (FuncDecl.body F)`.
- `@[lgtm_result]`: the conclusion contains a conjunct `∃ v, FuncDecl.Apply F td gs args v`.

One theorem may carry both; the existing `*.progress` theorems qualify for both.  The attribute
handler works in `MetaM`:
- `forallTelescope` the type and split `∧` in the conclusion.
- Find the conjunct and its function constant `F`.
- Check that `args` is a list of distinct bound variables with one entry per parameter of `F`, so the
  theorem quantifies over every argument.  The hypotheses are the preconditions.
- Resolve `F`'s IR name through the `lgtm` scope entries (`leanName → irName`).
- Record `(irName, role, theoremName, hypothesis types as pretty-printed strings)` in a persistent
  environment extension.

A malformed statement is an error at the attribute.  The theorems themselves are kept honest by
`lake exe checkaxioms`.  Vacuous preconditions (e.g. an unsatisfiable hypothesis) cannot be ruled
out mechanically; they are shown in the docstring for review.

Tag the existing theorems: `cancelCommentCreation.progress`, `completeCommentWithContent.progress`.

**As implemented.**
- The conjunct is matched syntactically: `F.body` as an application of `FuncDecl.body` or a
  projection, the same `F` in both places.  A body written out literally is not recognised.
- A result conjunct may be `∃ x, ... ∧ FuncDecl.Apply F td gs args w ∧ ...` with any `w` (e.g.
  `CommentThread.linearize.apply_exists` has `(.list cs)`).
- Hypotheses are the theorem's `Prop` binders, printed with no namespace open and with the
  arguments renamed to `F`'s parameter names, so the docstring upper-cases exactly the arguments.
- Modules using the attributes must `meta import LgtmDeepLean.Lang.Guarantee`; a plain import does
  not register them.
- Also tagged: `CommentThreads.nextCommentInThread.progress`, `previousCommentInThread.progress`,
  `addComment.progress` (both roles), `CommentThread.linearize.not_stuck_body` (progress) and
  `.apply_exists` (result).

### 5.2 Getting the guarantees to the extractor (`Extract/Guarantees.lean`)

`extractProgram` stays pure.  `Guarantees := List (String × GuaranteeInfo)` is produced at compile
time by a term elaborator `lgtm_guarantees%` that reads the extension.  `Extract/Guarantees.lean`
imports every `Properties` module and defines `modelGuarantees := lgtm_guarantees%`.  The `extract`
and test executables therefore never load `.olean`s at run time.

As implemented, `Extract/Guarantees.lean` has the types (`GuaranteeThm`, `GuaranteeInfo`,
`Guarantees`) and the elaborator, and `modelGuarantees` is in `Extract/ModelGuarantees.lean`, so
`Extract.Program` does not depend on the model's proofs.

### 5.3 Translation-time checks

- **Entry points** (design item 2, read as applying to every `isPublic` function): each must have
  both a progress and a result theorem, or extraction fails.
- **Coverage** (design item 3): `Covered` is the least set such that `f ∈ Covered` if `f` has both
  theorems, or if `f` is not public, has at least one caller, and every caller is `Covered`.  Because
  it is the least fixpoint, a recursive SCC cannot justify itself.  Every function whose body
  contains an `unreachable` must be `Covered`.  Soundness: a call from a covered caller happens
  inside an evaluation that caller's result theorem says produces a value, and `Eval` has no
  `unreachable` rule.
- **Escape**: a closure created inside a guarded call and invoked after it returns is not covered
  by that call's theorem.  An `unreachable` under a `lam` is therefore accepted only if no `fn` type
  occurs in the enclosing function's result type, and no `fn`-typed value is passed as an argument
  to a non-global callee (a callback).
- `unreachable` in a position other than a branch of a match or `ite` is an extraction error in
  default mode.

**As implemented** (`Extract/Coverage.lean`, `checkGuarantees`): all violations are reported at
once.  "Branch" means the branch *is* the `unreachable`.  A type "contains `fn`" looking through
struct fields and constructor arguments.  The escape rule does not follow a closure passed to a
*global* callee that hands it on to a callback.  The checks run in default mode only;
`ExtractOptions.checkGuarantees := false` turns them off for the test driver (never for `lake exe
extract`).

**Coverage, as implemented.**  Calls within a function's own SCC (self-calls included) are ignored, and
an SCC is judged as a unit.  Its *entries* are its callers outside it and its members that are
roots.  `f` is covered if it has both theorems, or it is not a root and its SCC has at least one
entry and every entry is covered.  SCCs are visited callers first, which is the least fixpoint over
the condensation, so a group with no covered entry cannot justify itself.  Sound: a call between
members happens inside an evaluation that entered the SCC through an entry, and a covered entry's
evaluation produces a value.  The checks only see the functions reachable from the roots (§4.4).

With this, the model passes (`lake exe extract` succeeds).  The functions with `unreachable`
and no covered callers (`CommentThreads.asAlist`, `rootComments`, `nextThread`, `linkReplies`, ...)
are not reachable from the public functions, so they are not extracted.  The only reachable function
containing `unreachable` is `CommentThreads.addComment`, which is guarded.

### 5.4 Translating `unreachable`

- **Default** (design item 4): a match with `unreachable` branches is translated without them.
  - `optionMatch s (unreachable) x b` → `(let ((x <unwrap s>)) b)`, where `<unwrap s>` is `s` itself
    (unboxed) or `(car s)` (boxed).
  - `listMatch s (unreachable) h tl b` → `(let* ((v s) (h (car v)) (tl (cdr v))) b)`.
  - `exceptMatch` with an unreachable error branch → `(let ((v (aref s 1))) b)`, and symmetrically
    for the other branch.
  - `indMatch`: drop the unreachable alternatives.  If one remains, destructure it without testing
    the tag; otherwise use `pcase` over the rest.
  - `ite c (unreachable) e` → `(progn c e)`, with `c` dropped if it is atomic.
  - If every branch is unreachable, the match is an error.
  - The scrutinee is always evaluated.
- **`unreachableAsError`** (design item 5): `(signal 'lgtm-unreachable (list WHY))` in place, with
  the normal branch structure kept.

On any input where `Eval` yields a value, the two modes compute the same result.  §7 relies on this.

As implemented, a dropped atomic scrutinee or condition that is a local is kept as `(ignore x)`;
other atomic ones are dropped.  A pattern binder nothing reads is not bound (or is bound `_x`).

## 6. Concrete interpreter (`Lang/Interp.lean`, `Lang/Interp/Sound.lean`)

- `inductive Outcome | value (v : Value) | stuck | unreachable (why : String) | outOfFuel`.
- `Expression.interp (fuel : Nat) (td : TypeDecls) (env : Env) : Expression → Outcome` has one case
  per `Eval` rule, applied in the rule's order.  `EListSortBy` asks about every pair, so `interp`
  evaluates the comparator on all pairs from the list (any non-value aborts) and uses that table as
  `cmp`.  `EListSortOn` and `EHashmapMap` are evaluated per element.
- `Program.interpCall (fuel) (p) (name) (args) : Outcome`.
- **Soundness** (`Lang/Interp/Sound.lean`): `interp fuel td env e = .value v → Eval td env e v`,
  and the corresponding `Program.interpCall ... = .value v → Program.Apply p name args v`.  Together
  with `Eval.Unique`, this makes `interp` *the* semantics on every input where it answers.  The proof
  is by fuel induction with one case per constructor.  Reuse the existing inversion and `Yields`
  lemmas where they fit.
- Optional, if cheap: `interp ... = .unreachable _ → ¬∃ v, Eval td env e v`.  It lets the
  error-mode tests assert that a signal is *required*, not just permitted.
- Add the interpreter case and its soundness case to `CLAUDE.md`'s "Adding a new syntactic form"
  list.

## 7. Testing (`lake test`)

### 7.1 Layout

- `lakefile.toml`: `testDriver = "extracttest"` and `[[lean_exe]] name = "extracttest"`, `root =
  "ExtractTest"`.
- `Extract/Test/ValueToElisp.lean`: `Value.toElisp : TypeDecls → Ty → Value → Except String SExpr`,
  written directly against §1 and *not* via `extractExpr`, so a symmetric translator bug cannot
  cancel itself out.  Hash tables are built by putting bindings oldest first, which makes the
  iteration order equal the `Value` order.
- `Extract/Test/Eq.lean`: `eqAt : Ty → SExpr` builds an elisp comparator from a type.
  - `equal` at leaves.
  - Hash tables are compared entry by entry, *in order* (checking §1's order claim).
  - Records are compared slot-wise.
  - `fn` positions always compare equal (`State` carries closures).
- `Extract/Test/Gen.lean`:
  - A generator over core `StdGen`, seeded from `LGTM_TEST_SEED` (fixed default), with the case
    count from `LGTM_TEST_CASES`.
  - Bounded-depth `Ty` generation, deliberately covering `option bool`, `option (list int)`,
    `option (option int)`, tuples, hashmaps, and test structs and inductives.
  - Values at a `Ty`.
  - `fn` inputs come from a `GenFn` description (constant, or a finite table with a default) that
    yields both a `Value.closure` for `interp` and an elisp lambda, independently.
- `Extract/Test/harness.el`, modelled on the shallow `test-harness.el`: per-check `condition-case`;
  FAIL/ERROR lines with the seed, the case number, the inputs (Lean `repr`), the expected and the
  actual value; totals and exit status.

### 7.2 Properties

1. **Per form.**  For each `Expression` constructor, a template function over typed parameters
   (e.g. `p (a : T) (b : T) : bool := a < b`, with `T` random).  The templates are collected into a
   test `Program` with `isPublic` set and test theorems absent, extracted with
   `unreachableAsError`.  The expected value is `interp`; random arguments are compared with
   `eqAt`.  This is the primary check of each builtin translation.
2. **Hash table order.**  Random sequences of puts (including re-puts) followed by `toList` must
   match `interp`.
3. **Model functions in error mode.**  Random arguments to every function in `modelProgram`:
   - `.value v`: elisp must return `v` under `eqAt`.
   - `.unreachable`: elisp must signal `lgtm-unreachable`.
   - `.stuck` or `.outOfFuel`: discarded, and the discard rate is reported.
4. **Model functions in default mode.**  The same inputs, keeping only the `.value` cases, since
   only there do the two modes agree (§5.4).  Random `State`s mostly fail the preconditions, so add
   trace-built inputs for coverage: start from a small well-formed state and run sequences of model
   operations through `interp`.
5. **Stretch.**  A type-directed generator of well-typed `Expression`s, to fuzz interactions between
   forms.

**As implemented (error mode; property 4 comes with §5).**
- `eqAt td t` is `(lambda (a b) (lgtm-test--eq 'DESC a b))`: `DESC` describes `t` (boxing flags
  from `Ty.optionBoxed`, structs and inductives by elisp name), and the harness walks both values
  along it.  `typeRegistry` registers slot and constructor types, so recursive types are finite.
- `GenFn` tables are keyed by parameter values (all parameters must be comparable; otherwise the
  function is constant).  Closures are rendered by parsing their body back (`ite` of `equals` /
  `&&`, literal leaves evaluated by `interp`), not from the `GenFn`.  A closure of another shape in
  an *expected* value (one `interp` built) renders as `#'ignore`.
- Templates (`Extract/Test/Templates.lean`) cover every form, the polymorphic ones in 4 random
  instances, plus comparisons, equality and sort keys at fixed boxing-sensitive types.
- Model inputs share a per-case pool of `CommentRef`s, `ServerId`s, `ModifiedFileRef`s and
  `CommentThread`s; a struct stored in a map usually holds its key in the field of the key's type;
  thread children are filtered to later ids, so threads are acyclic.
- The test modules are part of the library (so `checkaxioms` sees them); the harness is read from
  `Extract/Test/harness.el` at run time.

**Property 4, as implemented.**  Properties 3 and 4 extract the model with `allRoots`, so every
model function is tested, not only those reachable from the public ones.  Property 4's extraction
(`.lake/build/elisp-test/default-all/`, guarantee checks off) is checked on the same seed (hence the
same arguments) as property 3, keeping only the `.value` cases.  `lake exe extract`'s own
default-mode extraction goes to `.lake/build/elisp-test/default/` and is byte-compiled; if it fails
the guarantee checks, the driver reports it and fails.  Trace-built inputs are not done yet.

### 7.3 Golden tests

`Extract/Tests.lean` uses `#guard` over rendered single forms: names, boxing, `unreachable`
dropping, docstring wrapping, topological order on a small program, and coverage-check rejections.

### 7.4 Driver (`ExtractTest.lean`)

1. Write `lgtm-core-lean.el` for both modes, the test-program extraction, `checks.el` and the
   harness to `.lake/build/elisp-test/`.
2. Byte-compile each extraction under `emacs -Q --batch` with `byte-compile-error-on-warn`.  This
   catches undefined functions, free variables and docstring warnings.
3. Check that no emitted local is `special-variable-p`; a `let` of such a name would bind
   dynamically.
4. Run the checks.  `$EMACS` is honoured; a missing Emacs is a clear failure.

## 8. Order of work

1. §2 visibility, then §3 infrastructure.  Done when `lake build` and `lake exe checkaxioms` pass.
2. §4 translation in error mode only, with `#guard` golden tests.  Done when `lake exe extract
   --unreachable-as-error` byte-compiles cleanly.
3. §6 interpreter and soundness proof.
4. §7 harness, per-form and hashmap-order properties, then model properties in error mode.
5. §5 annotations, coverage checks and default-mode translation, then the default-mode properties.
6. Update `CLAUDE.md` (new-form checklist: extractor case, interpreter and soundness case,
   per-form property) and `Syntax.md`.

## 9. Open points

- §5.3 reads design item 2 ("a top-level function can only be extracted if it has the two required
  theorem types") as applying to public functions, with private ones admitted through coverage.  If
  every `FuncDecl` must carry both theorems, the coverage rule reduces to "every function is
  guarded".
- The hash table order guarantee rests on undocumented Emacs behaviour.  Property 7.2.2 detects a
  change.  The fallback is to make `toList` consumers in the model order-insensitive.
