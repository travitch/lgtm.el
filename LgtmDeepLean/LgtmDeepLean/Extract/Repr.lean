module

public import LgtmDeepLean.Lang.IR

/-! # Runtime representation choices -/

@[expose] public section

/-- Whether `nil` is a value of `t` in elisp: `bool` (false), `list` (empty) and `option` (none).
A hashmap is a hash table and never `nil`; a nullary constructor is a tag symbol. -/
def Ty.canBeNil : Ty → Bool
  | .bool | .list _ | .option _ => true
  | _ => false

/-- Whether `option t` is boxed (`nil` / `(list v)`) rather than unboxed (`nil` / `v`): exactly when
`nil` would otherwise be ambiguous. -/
def Ty.optionBoxed (t : Ty) : Bool :=
  t.canBeNil

end
