module

/-! # Emacs Lisp s-expressions and their rendering -/

@[expose] public section

inductive SExpr where
| number : Int → SExpr
/-- A string literal. -/
| string : String → SExpr
| atom : String → SExpr
/-- `(x y ...)` on one line. -/
| list : List SExpr → SExpr
/-- `(HEADER` then each body form on its own line, indented by the given amount. -/
| block : List SExpr → Nat → List SExpr → SExpr
/-- Verbatim text. -/
| raw : String → SExpr
/-- A `;;` comment. -/
| comment : String → SExpr
deriving Inhabited

/-- Escape `s` for an elisp string literal: only `\` and `"`, as newlines may appear literally. -/
def escapeLispString (s : String) : String :=
  String.join (s.toList.map fun
    | '\\' => "\\\\"
    | '"' => "\\\""
    | c => c.toString)

/-- `text` as `;;` comment lines (`;;` alone for an empty line). -/
def renderComment (text : String) : String :=
  String.intercalate "\n" ((text.splitOn "\n").map fun l => if l.isEmpty then ";;" else ";; " ++ l)

/-- Render `s` at absolute column `curIndent`.  Each `block` adds its indent for its body, so nested
blocks line up even with `list`s in between. -/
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

def SExpr.render (s : SExpr) : String := SExpr.renderIndent 0 s

/-- Top-level forms separated by blank lines, with a trailing newline.  Trailing newlines of `raw`
forms are dropped to keep the spacing uniform. -/
def renderFile (forms : List SExpr) : String :=
  let strip (s : String) : String := String.ofList (s.toList.reverse.dropWhile (· == '\n')).reverse
  String.intercalate "\n\n" (forms.map (strip ·.render)) ++ "\n"

end
