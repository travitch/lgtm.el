module

public import Lgtm.Model.Program

/-! # The model type checks, as a theorem

`Lgtm.Model.Tests` runs the checker as a diagnostic, which leaves no proof term.  This module proves
the same fact by `rfl`: the kernel evaluates `Program.check` on the literal `modelProgram` (about two
seconds), and `Program.wellTyped_of_check` turns the result into the judgement.  No declaration is
named, so new declarations need no change here.

Every definition the checker reduces through on a successful run (`Ty.beq`, `Expression.inferE`,
`Program.check`, ...) must be exposed.  Their error-message helpers are `public` but not exposed,
since they are never reduced on success. -/

public section

-- The checker's reduction over the whole model runs deeper than the default limit.
set_option maxRecDepth 1024 in
/-- Named so that the kernel runs the checker only once. -/
theorem modelProgram.check_eq_ok : modelProgram.check = .ok () := rfl

theorem modelProgram.wellTyped : modelProgram.WellTyped :=
  Program.wellTyped_of_check modelProgram.check_eq_ok

theorem modelProgram.fieldNamesUnique : modelProgram.FieldNamesUnique :=
  Program.fieldNamesUnique_of_check modelProgram.check_eq_ok

theorem modelProgram.ctorNamesUnique : modelProgram.CtorNamesUnique :=
  Program.ctorNamesUnique_of_check modelProgram.check_eq_ok

/-! ## Preservation for calls into the model, with no typing hypothesis -/

theorem CommentThreads.toThreadsOrdered.apply_hasType {args : List Value} {v : Value}
    (h : modelProgram.Apply "CommentThreads.toThreadsOrdered" args v) :
    v.HasType modelProgram.typeDecls (.list (.struct "CommentThread")) :=
  h.hasType modelProgram.wellTyped rfl

theorem CommentManager.get.apply_hasType {args : List Value} {v : Value}
    (h : modelProgram.Apply "CommentManager.get" args v) :
    v.HasType modelProgram.typeDecls (.option (.struct "Comment")) :=
  h.hasType modelProgram.wellTyped rfl

end
