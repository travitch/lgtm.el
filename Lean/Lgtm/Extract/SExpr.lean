module

/-! # Emacs Lisp s-expressions and their rendering -/

@[expose] public section

inductive SExpr where
| number : Int → SExpr
/-- A quoted string literal -/
| string : String → SExpr
| atom : String → SExpr
/-- A Lisp application form -/
| list : List SExpr → SExpr
/-- A block introduced by a list of SExpr terms that indents by N spaces its body forms -/
| block : List SExpr → Nat → List SExpr → SExpr
/-- Text rendered verbatim (e.g. the prelude) -/
| raw : String → SExpr
/-- A comment, each line rendered as `;; line` -/
| comment : String → SExpr
deriving Inhabited

/-- Escape `s` for use inside an Emacs Lisp string literal.  Only `\` and `"` need it; newlines may
appear literally in an elisp string. -/
def escapeLispString (s : String) : String :=
  String.join (s.toList.map fun
    | '\\' => "\\\\"
    | '"' => "\\\""
    | c => c.toString)

/-- `text` as `;;` comment lines (`;;` alone for an empty line). -/
def renderComment (text : String) : String :=
  String.intercalate "\n" ((text.splitOn "\n").map fun l => if l.isEmpty then ";;" else ";; " ++ l)

/-- Render `s`, laying out every line at the absolute column `curIndent`, which accumulates as we
descend into nested `block`s (`curIndent + indent` for that block's own header/body) so indentation
compounds correctly regardless of nesting depth or what's structurally in between (a `block` nested
inside a `list` inside another `block` still lines up under its own header). -/
partial def SExpr.renderIndent (curIndent : Nat) (s : SExpr) : String :=
  match s with
  | .number n => toString n
  | .string s => "\"" ++ escapeLispString s ++ "\""
  | .atom s => s
  | .list xs => "(" ++ String.intercalate " " (xs.map (SExpr.renderIndent curIndent)) ++ ")"
  | .block header indent body =>
    let headerStr := String.intercalate " " (header.map (SExpr.renderIndent curIndent))
    let newIndent := curIndent + indent
    let indentStr := String.ofList (List.replicate newIndent ' ')
    let bodyStr := String.intercalate "\n" (body.map (fun e => indentStr ++ SExpr.renderIndent newIndent e))
    "(" ++ headerStr ++ "\n" ++ bodyStr ++ ")"
  | .raw s => s
  | .comment s => renderComment s

/-- Render an `SExpr` in the format used by emacs. -/
def SExpr.render (s : SExpr) : String := SExpr.renderIndent 0 s

/-- Render top-level forms as a file: a blank line between forms, and a trailing newline.  Trailing
newlines of a `raw` form are dropped so the spacing stays uniform. -/
def renderFile (forms : List SExpr) : String :=
  let strip (s : String) : String := String.ofList (s.toList.reverse.dropWhile (· == '\n')).reverse
  String.intercalate "\n\n" (forms.map (strip ·.render)) ++ "\n"

end
