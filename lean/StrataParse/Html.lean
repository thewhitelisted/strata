import StrataParse.Defs

namespace StrataParse.Model

inductive Html where
  | raw
  | comment
  | instruction
  | declaration
  | cdata
  | block
  | tag
  deriving DecidableEq, Repr

def rawTags : List String := ["pre", "script", "style", "textarea"]

def blockTags : List String :=
  ["address", "article", "aside", "base", "basefont", "blockquote", "body", "caption", "center", "col",
    "colgroup", "dd", "details", "dialog", "dir", "div", "dl", "dt", "fieldset", "figcaption", "figure",
    "footer", "form", "frame", "frameset", "h1", "h2", "h3", "h4", "h5", "h6", "head", "header", "hr",
    "html", "iframe", "legend", "li", "link", "main", "menu", "menuitem", "nav", "noframes", "ol",
    "optgroup", "option", "p", "param", "search", "section", "summary", "table", "tbody", "td", "tfoot",
    "th", "thead", "title", "tr", "track", "ul"]

def lowerAscii (c : Char) : Char := if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

def eqCi (a b : List Char) : Bool := a.map lowerAscii == b.map lowerAscii

def startsWith (s p : List Char) : Bool := s.take p.length == p

def startsWithCi (s p : List Char) : Bool := eqCi (s.take p.length) p

def containsCi : List Char → List Char → Bool
  | [], p => p.isEmpty
  | s@(_ :: r), p => startsWithCi s p || containsCi r p

def Html.endsAtBlank : Html → Bool
  | .block => true
  | .tag => true
  | _ => false

def Html.endsOn (h : Html) (line : List Char) : Bool :=
  match h with
  | .raw => ["</pre>", "</script>", "</style>", "</textarea>"].any (fun e => containsCi line e.toList)
  | .comment => containsCi line "-->".toList
  | .instruction => containsCi line "?>".toList
  | .declaration => line.contains '>'
  | .cdata => containsCi line "]]>".toList
  | .block => false
  | .tag => false

def asciiAlpha (c : Char) : Bool := ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')

def asciiDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

def nameRun (b : List Char) (i : Nat) : Nat :=
  match _h : b[i]? with
  | some c => if asciiAlpha c || asciiDigit c || c == '-' then nameRun b (i + 1) else i
  | none => i
termination_by b.length - i
decreasing_by
  have := (List.getElem?_eq_some_iff.mp _h).1
  omega

def tagName (b : List Char) (at_ : Nat) : Nat :=
  match b[at_]? with
  | some c => if asciiAlpha c then nameRun b at_ else at_
  | none => at_

def attrRun (b : List Char) (i : Nat) : Nat :=
  match _h : b[i]? with
  | some c => if asciiAlpha c || asciiDigit c || c == '_' || c == '.' || c == ':' || c == '-' then attrRun b (i + 1) else i
  | none => i
termination_by b.length - i
decreasing_by
  have := (List.getElem?_eq_some_iff.mp _h).1
  omega

def findChar (b : List Char) (q : Char) (i : Nat) : Option Nat :=
  match _h : b[i]? with
  | some c => if c == q then some i else findChar b q (i + 1)
  | none => none
termination_by b.length - i
decreasing_by
  have := (List.getElem?_eq_some_iff.mp _h).1
  omega

def unquotedRun (b : List Char) (i : Nat) : Nat :=
  match _h : b[i]? with
  | some c =>
    if c == ' ' || c == '\t' || c == '"' || c == '\'' || c == '=' || c == '<' || c == '>' || c == '`' then i
    else unquotedRun b (i + 1)
  | none => i
termination_by b.length - i
decreasing_by
  have := (List.getElem?_eq_some_iff.mp _h).1
  omega

def attributeValueEnd (b : List Char) (at_ : Nat) : Option Nat :=
  match b[at_]? with
  | none => none
  | some q =>
    if q == '"' || q == '\'' then (findChar b q (at_ + 1)).map (· + 1)
    else
      let e := unquotedRun b at_
      if at_ < e then some e else none

def closingTagEnd (b : List Char) (i : Nat) : Option Nat :=
  let i := skipSpaces b i
  if b[i]? == some '>' then some (i + 1) else none

def openTagEnd (b : List Char) (i : Nat) : Option Nat :=
  let spaced := skipSpaces b i
  match b[spaced]? with
  | some '>' => some (spaced + 1)
  | some '/' => if b[spaced + 1]? == some '>' then some (spaced + 2) else none
  | some c =>
    if i < spaced && (asciiAlpha c || c == '_' || c == ':') then
      let j := attrRun b (spaced + 1)
      let eq := skipSpaces b j
      if b[eq]? == some '=' then
        match attributeValueEnd b (skipSpaces b (eq + 1)) with
        | some k => if i < k && k ≤ b.length then openTagEnd b k else none
        | none => none
      else if i < j && j ≤ b.length then openTagEnd b j else none
    else none
  | none => none
termination_by b.length + 1 - i
decreasing_by
  all_goals (simp +zetaDelta only [Bool.and_eq_true, decide_eq_true_eq] at *; omega)

def restBlankFrom (b : List Char) (i : Nat) : Bool := (b.drop i).all spaceChar

def htmlStartAt (b : List Char) (at_ : Nat) (allowTag : Bool) : Option Html :=
  if b[at_]? != some '<' then none
  else
    let rest := b.drop (at_ + 1)
    if startsWith rest "!--".toList then some .comment
    else if startsWith rest "?".toList then some .instruction
    else if startsWith rest "![CDATA[".toList then some .cdata
    else if rest.head? == some '!' && (match rest[1]? with | some c => asciiAlpha c | none => false) then
      some .declaration
    else
      let closing := rest.head? == some '/'
      let nameStart := at_ + 1 + (if closing then 1 else 0)
      let nameEnd := tagName b nameStart
      let name := (b.drop nameStart).take (nameEnd - nameStart)
      let after := b[nameEnd]?
      let ender := match after with
        | none => true
        | some c => spaceChar c || c == '>'
      if !closing && rawTags.any (fun t => eqCi name t.toList) && ender then some .raw
      else if blockTags.any (fun t => eqCi name t.toList) &&
          (ender || (after == some '/' && b[nameEnd + 1]? == some '>')) then some .block
      else if allowTag && nameStart < nameEnd then
        let e := if closing then closingTagEnd b nameEnd else openTagEnd b nameEnd
        match e with
        | some e => if restBlankFrom b e then some .tag else none
        | none => none
      else none

end StrataParse.Model
