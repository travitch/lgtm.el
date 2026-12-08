module

/-! # Elisp names for IR names -/

@[expose] public section

namespace Extract

/-- Kebab-case an IR name: `.` and non-leading `_` become `-`, and a `-` goes before an uppercase
letter that follows a lowercase letter or digit, or that ends an uppercase run followed by a
lowercase letter (`URLParser` → `url-parser`, `getURL` → `get-url`).  Other characters pass
through. -/
def kebab (s : String) : String := Id.run do
  let a := s.toList.toArray
  let mut out : Array Char := #[]
  for h : i in [0:a.size] do
    let c := a[i]
    if c == '.' || (c == '_' && i > 0) then
      out := out.push '-'
    else if c.isUpper then
      let prev := if i > 0 then a[i-1]! else ' '
      let next := a[i+1]?.getD ' '
      if i > 0 && (prev.isLower || prev.isDigit || (prev.isUpper && next.isLower)) then
        out := out.push '-'
      out := out.push c.toLower
    else
      out := out.push c
  return String.ofList out.toList

/-- The elisp name of a top-level declaration: `lgtm-` for the public API, `lgtm--` otherwise. -/
def globalName (isPublic : Bool) (irName : String) : String :=
  (if isPublic then "lgtm-" else "lgtm--") ++ kebab irName

/-- The positional constructor of a struct whose elisp name is `structName`; extracted code uses it. -/
def structCtorName (structName : String) : String :=
  structName ++ "--create"

/-- The keyword constructor of a struct whose elisp name is `structName`, for hand-written callers. -/
def structKeywordCtorName (structName : String) : String :=
  "make-" ++ structName

/-- The accessor of `field` of a struct whose elisp name is `structName`. -/
def structAccessorName (structName field : String) : String :=
  structName ++ "-" ++ kebab field

/-- The tag symbol of constructor `ctor` of an inductive whose elisp name is `typeName`. -/
def ctorTagName (typeName ctor : String) : String :=
  typeName ++ "-" ++ kebab ctor

/-- Whether a kebab-cased local would be special in elisp or could clash with a global or a
temporary: `t`, `nil`, a keyword, a `_` (unused-variable) name, or one in the `lgtm-` namespace. -/
def reservedLocal (k : String) : Bool :=
  k == "t" || k == "nil" || k.startsWith ":" || k.startsWith "_" || k.startsWith "lgtm-"

/-- The elisp name of a local variable.  Reserved names get a `*` prefix, which no kebab-cased Lean
identifier starts with. -/
def localName (s : String) : String :=
  let k := kebab s
  if reservedLocal k then "*" ++ k else k

/-- The `n`th fresh temporary; locals never start with `lgtm-`, so these cannot clash with them. -/
def tempName (n : Nat) : String :=
  s!"lgtm--t{n}"

/-- Fail if two different IR names in `pairs` (IR name, elisp name) map to the same elisp name,
reporting the first such pair. -/
def checkInjective (what : String) (pairs : List (String × String)) : Except String Unit := do
  let mut seen : List (String × String) := []
  for (ir, el) in pairs do
    match seen.lookup el with
    | some ir' =>
      if ir' != ir then
        throw s!"{what}: `{ir'}` and `{ir}` both map to the elisp name `{el}`"
    | none => seen := (el, ir) :: seen

end Extract

end
