This is the Lean model of the core LGTM logic.

# Goal

We want to have the core logic of LGTM verified to be correct, but where the code is just elisp (i.e., without calls to another language runtime or native code).

# Approach / Design

We define a restricted language that is easy to reason about and use that language to implement the model of LGTM's core.  We then write an extractor that compiles the model into elisp.

The language is a very simple ML-like language that has polymorphic primitives (but no ability for users to define polymorphic types).  It can easily be extended, but is sufficient for what LGTM needs.


## Alternative Designs

The more straightforward approach would be to just implement the logic in plain Lean and to use Lean metaprogramming to traverse the implementations and extract equivalent elisp code.  That strategy is much less code, but the extraction code is difficult to build confidence in because it is complex and depends on internal details of the Lean compiler (e.g., introduced induction principles and typeclass resolution).

# Per-Component Designs

## Modeling Language

The modeling language is a simple ML-like functional language with polymorphic primitives and a standard library.  It provides a standard library of functions that can be easily implemented by target languages.  The language implementation consists of:

1. A definition of the IR (`IR.lean`)
2. A type checker with ML-like rules (`IR.lean`)
3. A "surface" syntax for writing programs in Lean files (`Syntax.lean`)
4. Some annotations to guide extraction (`Guarantee.lean`)
5. A concrete interpreter for conformance testing (`Interp.lean`)
6. A relational semantics that provides interpretations of the language forms as Lean statements (`Eval.lean`, `Progress.lean`)

Top-level functions to be extracted are marked with the `public_api` or `private_api` annotations.

Most of the design features of the modeling language are standard.  The rest of this subsection note some of the interesting design points.

### Error Handling

Errors are handled explicitly using the `option` and `except` types.

The language provides an `unreachable` expression to mark a control flow path as impossible to reach at run-time.  Each function is required to prove that it can never execute the `unreachable` expression to be extracted.  Because they are proved to be unreachable, they are never extracted.  This allows the core to be error-free (except for explicit errors reported via `except` values).

### Opaque Values

The language provides an `opaque` type to represent data from elisp that the model never inspects, but that just needs to be passed through.

## LGTM Model

The model implements the core data model and operations of LGTM using the modeling language.

- The type definitions are in `Basic.lean`
- The invariants that all of the operations must maintain are in `Basic/WellFormed.lean`
- The operations over each type are defined in `*/Operations.lean` files; when they need private helper functions, those are defined in `*/Helpers.lean` files
- The properties each operation satisfies are defined in `*/Properties.lean` files
- Helper lemmas are concentrated in `Lemmas.lean` files

The model focuses on verifying the correctness of comment handling and file/repository handling because there are complex invariants that those features must maintain.

## Extractor

The model collects all of its definitions of types and functions into a `Program`.  The extractor compiles that `Program` to elisp, but only if the model includes proofs that the model is well-typed and error-free.  The extractor:

1. Embeds required private helper code at the top of the output file (taken from `prelude.el`)
1. Emits all of the type definitions in the `Program`
2. Emits all of the functions that are marked as part of the `public_api` and `private_api`

Functions are emitted in topological order.  That is not required, but is helpful for understanding.  Any helper functions that one of the API functions depend on are also emitted.  The extractor requires that each top-level function:

- Have a proof that it is error-free (i.e., cannot execute an `unreachable` call), denoted by the `lgtm_progress` annotation on a theorem
- Have a proof that it is well-typed according to the modeling language semantics
- If the function returns an updated state, have a proof that the resulting state is well-formed

The extractor provides implementations of the standard library functions.

The extractor emits public API functions and types with a `lgtm-` prefix, while private API functions and types are emitted with a `lgtm--` prefix to denote that they are not meant to be used by clients and are subject to change.

The extractor comes with infrastructure for concrete and property testing of extracted code.  It uses the concrete interpreter from the language definition to compare executions of extracted elisp code.
