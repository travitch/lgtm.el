module

public import LgtmDeepLean.Lang.IR
public import LgtmDeepLean.Extract.Names
public import LgtmDeepLean.Extract.Repr

/-! # Docstrings

Model docstrings are Markdown.  They are turned into elisp docstrings that byte-compile without
warnings: lines of at most 80 columns, a first line holding the first sentence, code spans quoted
`like this', other quotes escaped with `\=`, and parameters named in upper case. -/

@[expose] public section

namespace Extract

def docWidth : Nat := 80

/-- A piece of a docstring.  `sep` says whether a blank line came before it. -/
inductive DocBlock where
  | prose (sep : Bool) (text : String)
  /-- A list item: its marker (`- `, `1. `, ...) and its text. -/
  | item (sep : Bool) (marker : String) (text : String)
  /-- The lines of a fenced code block, kept verbatim. -/
  | code (sep : Bool) (lines : List String)
  deriving Inhabited, Repr

/-- The marker of a Markdown list item starting `line`, if it starts one. -/
def itemMarker (line : String) : Option String :=
  if line.startsWith "- " then some "- "
  else if line.startsWith "* " then some "* "
  else
    let digits := line.toList.takeWhile Char.isDigit
    let rest := line.toList.drop digits.length
    if !digits.isEmpty && rest.take 2 == ['.', ' '] then some (String.ofList digits ++ ". ")
    else none

/-- Split Markdown text into blocks. -/
def parseDoc (doc : String) : List DocBlock := Id.run do
  let mut out : Array DocBlock := #[]
  let mut cur : Option DocBlock := none
  let mut sep := false
  let mut inCode := false
  let mut code : Array String := #[]
  for raw in doc.splitOn "\n" do
    let line := raw.trimAscii.toString
    if inCode then
      if line.startsWith "```" then
        out := out.push (.code sep code.toList)
        inCode := false
        sep := false
      else
        code := code.push raw.trimAsciiEnd.toString
    else if line.startsWith "```" then
      if let some b := cur then out := out.push b
      cur := none
      inCode := true
      code := #[]
    else if line.isEmpty then
      if let some b := cur then out := out.push b
      cur := none
      sep := true
    else if let some m := itemMarker line then
      if let some b := cur then out := out.push b
      cur := some (.item sep m (line.drop m.length).toString)
      sep := false
    else
      match cur with
      | some (.prose s t) => cur := some (.prose s (t ++ " " ++ line))
      | some (.item s m t) => cur := some (.item s m (t ++ " " ++ line))
      | _ =>
        cur := some (.prose sep line)
        sep := false
  if let some b := cur then out := out.push b
  if inCode then out := out.push (.code sep code.toList)
  return out.toList

def isWordChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '-'

/-- Escape the characters `substitute-command-keys` or the byte-compiler would act on. -/
def escapeDocChar : Char → String
  | '\'' | '‘' | '’' => "\\='"
  | '`' => "\\=`"
  | '\\' => "\\=\\"
  | c => c.toString

/-- Inline Markdown to docstring text.  A code span becomes `x', or `X` when it is just a
parameter's name, or `g' when it names a global (`names` maps IR names to elisp names); text
already quoted elisp-style (`x') is kept; a parameter named as a word is upper-cased (`params` maps
IR names to their upper-cased elisp names).  An apostrophe inside a word needs no escape. -/
def docInline (params : List (String × String)) (s : String)
    (names : List (String × String) := []) : String := Id.run do
  let cs := s.toList.toArray
  let mut out := ""
  let mut word := ""
  let mut i := 0
  let flush (out word : String) : String :=
    out ++ (params.lookup word).getD word
  while i < cs.size do
    let c := cs[i]!
    if isWordChar c then
      word := word.push c
      i := i + 1
      continue
    out := flush out word
    word := ""
    if c == '`' then
      let rest := (cs.extract (i + 1) cs.size).toList
      match rest.findIdx? (fun c => c == '`' || c == '\'') with
      | some j =>
        let content := String.ofList (rest.take j)
        out := out ++ match params.lookup content, names.lookup content with
          | some p, _ => p
          | none, some g => "`" ++ g ++ "'"
          | none, none =>
            if rest[j]! == '`' then "`" ++ String.join (content.toList.map escapeDocChar) ++ "'"
            else "`" ++ content ++ "'"
        i := i + j + 2
      | none =>
        out := out ++ escapeDocChar c
        i := i + 1
    else if c == '\'' && i > 0 && cs[i-1]!.isAlphanum then
      out := out.push c
      i := i + 1
    else
      out := out ++ escapeDocChar c
      i := i + 1
  return flush out word

/-- Greedy word wrap of `text` to `docWidth`, the first line prefixed by `first` and the rest by
`rest`.  A line that cannot be made to fit is an error. -/
def wrapText (first rest text : String) : Except String (List String) := do
  let words := (text.splitOn " ").filter (!·.isEmpty)
  let mut lines : Array String := #[]
  let mut cur := first
  let mut empty := true
  for w in words do
    if empty then
      cur := cur ++ w
      empty := false
    else if cur.length + 1 + w.length ≤ docWidth then
      cur := cur ++ " " ++ w
    else
      lines := lines.push cur
      cur := rest ++ w
  if !empty then lines := lines.push cur
  for l in lines do
    if l.length > docWidth then
      throw s!"docstring line is over {docWidth} columns: {l}"
  return lines.toList

/-- Split prose at the end of its first sentence: the first `.` followed by a space or the end,
outside code spans.  The sentence always ends in a period. -/
def firstSentence (text : String) : String × String := Id.run do
  let cs := text.toList.toArray
  let mut inSpan := false
  for h : i in [0:cs.size] do
    let c := cs[i]
    if c == '`' then inSpan := !inSpan
    else if !inSpan && c == '.' && (i + 1 == cs.size || cs[i+1]! == ' ') then
      return (String.ofList (cs.extract 0 (i + 1)).toList,
        (String.ofList (cs.extract (i + 1) cs.size).toList).trimAscii.toString)
  let t := text.trimAscii.toString
  let t := if t.endsWith "." || t.endsWith "?" || t.endsWith "!" then t
    else if t.endsWith ":" then (t.dropEnd 1).toString ++ "."
    else t ++ "."
  return (t, "")

def renderBlock (params names : List (String × String)) : DocBlock → Except String (List String)
  | .prose _ t => wrapText "" "" (docInline params t names)
  | .item _ m t =>
    wrapText m (String.ofList (List.replicate m.length ' ')) (docInline params t names)
  | .code _ ls => ls.mapM fun l => do
    let l := "  " ++ String.join (l.toList.map escapeDocChar)
    if l.length > docWidth then throw s!"docstring code line is over {docWidth} columns: {l}"
    return l

def DocBlock.sep : DocBlock → Bool
  | .prose s _ | .item s _ _ | .code s _ => s

/-- An elisp docstring from Markdown `doc`.  `fallback` is the first line used when `doc` does not
start with prose; `params` maps parameter IR names to their upper-cased elisp names and `names`
global IR names to their elisp names; `extra` are further Markdown texts appended at the end, each
after a blank line. -/
def formatDocstring (fallback : String) (params : List (String × String)) (doc : String)
    (extra : List String := []) (names : List (String × String) := []) : Except String String := do
  let withSep : DocBlock → DocBlock
    | .prose _ t => .prose true t
    | .item _ m t => .item true m t
    | .code _ ls => .code true ls
  let own := parseDoc doc
  let extraBlocks := extra.flatMap fun x => match parseDoc x with
    | b :: bs => withSep b :: bs
    | [] => []
  let blocks := own ++ extraBlocks
  let (head, blocks) ← match own, blocks with
    | _ :: _, .prose _ t :: bs => do
      let (s, rest) := firstSentence t
      let sl ← wrapText "" "" (docInline params s names)
      let rl ← wrapText "" "" (docInline params rest names)
      pure (sl ++ rl, bs)
    | _, bs => do
      let first ← wrapText "" "" fallback
      -- Keep the blank line separating the generated line from what follows.
      pure (first, match bs with
        | .item _ m t :: bs' => .item true m t :: bs'
        | .code _ ls :: bs' => .code true ls :: bs'
        | bs => bs)
  let mut lines := head
  for b in blocks do
    let bl ← renderBlock params names b
    lines := lines ++ (if b.sep then [""] else []) ++ bl
  return String.intercalate "\n" lines

/-- Whether a boxed option occurs anywhere in `t`. -/
partial def _root_.Ty.mentionsBoxedOption : Ty → Bool
  | .option t => t.optionBoxed || t.mentionsBoxedOption
  | .except a b | .hashmap a b => a.mentionsBoxedOption || b.mentionsBoxedOption
  | .list t | .array t => t.mentionsBoxedOption
  | .tuple ts => ts.any Ty.mentionsBoxedOption
  | .fn ps r => ps.any Ty.mentionsBoxedOption || r.mentionsBoxedOption
  | _ => false

def boxedOptionNote : String :=
  "An option whose value could itself be nil (a bool, a list or an option) is boxed: \
  nil for none and (list V) for a value V.  Other options are nil or the value itself."

/-- The guarantee paragraph of a function with progress theorems `progress` and
result theorems `result`, each a name with its hypotheses.  `dropped` says whether `unreachable`
branches were dropped. -/
def guaranteeNote (progress result : List (String × List String)) (dropped : Bool) : String :=
  let names := (progress ++ result).map (·.1)
  let names := names.foldl (fun acc n => if acc.contains n then acc else acc ++ [n]) []
  let hyps := (progress ++ result).flatMap (·.2)
  let hyps := hyps.foldl (fun acc h => if acc.contains h then acc else acc ++ [h]) []
  let quote (n : String) := "`" ++ n ++ "`"
  let thms := match names with
    | [n] => s!"the theorem {quote n} proves"
    | ns => s!"the theorems {", ".intercalate (ns.map quote)} prove"
  let outside := if dropped then
      "Outside these preconditions the behaviour is unspecified: `unreachable` branches were \
      dropped."
    else "Outside them an `unreachable` branch may signal `lgtm-unreachable`."
  if hyps.isEmpty then s!"Guarantee: {thms} that it does not get stuck and returns a \
      value, for every argument."
    else s!"Guarantee: {thms} that it does not get stuck and returns a value, assuming:\n\n" ++
      "\n".intercalate (hyps.map ("- " ++ ·)) ++ "\n\nThere, td and gs are the model's types and \
      functions, and any other variable that is not a parameter stands for some value.  " ++ outside

/-- The docstring of the `defun` for `d`.  `params` are the elisp names of its parameters,
`names` maps global IR names to elisp names and `guarantee` is the guarantee paragraph, if any. -/
def funcDocstring (d : FuncDecl) (params : List String) (names : List (String × String) := [])
    (guarantee : Option String := none) : Except String String :=
  let ps := (d.parameters.map (·.1)).zip (params.map fun p => (p.dropWhile (· == '_')).toString.toUpper)
  let boxed := d.isPublic &&
    (d.parameters.any (·.2.mentionsBoxedOption) || d.resultType.mentionsBoxedOption)
  formatDocstring s!"Extracted from the LGTM model function `{d.name}'." ps d.docstring
    ((if boxed then [boxedOptionNote] else []) ++ guarantee.toList) names

end Extract

end
