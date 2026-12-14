module

/-! # Elisp names for IR names -/

@[expose] public section

namespace Extract

/-- Kebab-case an IR name: `.` and non-leading `_` become `-`, and a `-` precedes an uppercase
letter after a lowercase letter or digit, or ending an uppercase run before a lowercase letter
(`URLParser` → `url-parser`, `getURL` → `get-url`). -/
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

/-- `lgtm-` prefix for the public API, `lgtm--` otherwise. -/
def globalName (isPublic : Bool) (irName : String) : String :=
  (if isPublic then "lgtm-" else "lgtm--") ++ kebab irName

/-- The positional constructor, used by extracted code. -/
def structCtorName (structName : String) : String :=
  structName ++ "--create"

/-- The keyword constructor, for hand-written callers. -/
def structKeywordCtorName (structName : String) : String :=
  "make-" ++ structName

def structAccessorName (structName field : String) : String :=
  structName ++ "-" ++ kebab field

def ctorTagName (typeName ctor : String) : String :=
  typeName ++ "-" ++ kebab ctor

/-- Whether a kebab-cased local is special in elisp (`t`, `nil`, a keyword), could clash with an
unused-binder name (`_`) or could clash with a global or temporary (`lgtm-`). -/
def reservedLocal (k : String) : Bool :=
  k == "t" || k == "nil" || k.startsWith ":" || k.startsWith "_" || k.startsWith "lgtm-"

/-- Reserved names get a `*` prefix, which no kebab-cased Lean identifier has. -/
def localName (s : String) : String :=
  let k := kebab s
  if reservedLocal k then "*" ++ k else k

/-- Cannot clash with a local, as no `localName` starts with `lgtm-`. -/
def tempName (n : Nat) : String :=
  s!"lgtm--t{n}"

/-- Fail on the first two distinct IR names in `pairs` (IR name, elisp name) sharing an elisp name. -/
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
