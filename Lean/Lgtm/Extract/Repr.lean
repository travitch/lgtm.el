module

public import Lgtm.Lang.IR

/-! # Runtime representation choices -/

@[expose] public section

/-- Whether `nil` represents some value of `t`: false, the empty list, none, or an opaque object. -/
def Ty.canBeNil : Ty → Bool
  | .bool | .list _ | .option _ | .opaque => true
  | _ => false

/-- Whether `option t` is boxed (`nil` / `(list v)`) rather than unboxed (`nil` / `v`): exactly when
unboxed would be ambiguous. -/
def Ty.optionBoxed (t : Ty) : Bool :=
  t.canBeNil

end
