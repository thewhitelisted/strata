namespace StrataParse.Model

inductive Defs where
  | text
  | start
  | label (chars : Nat) (nonblank : Bool)
  | colon (newline : Bool)
  | dest
  | title (close : Char) (ownLine : Bool)
  deriving DecidableEq, Repr

def Defs.hasText : Defs → Bool
  | .start => false
  | .dest => false
  | _ => true

def maxLabel : Nat := 999

def spaceChar (c : Char) : Bool := c == ' ' || c == '\t'

def asciiPunct (c : Char) : Bool := "!\"#$%&'()*+,-./:;<=>?@[\\]^_`{|}~".toList.contains c

def skipSpaces (b : List Char) (i : Nat) : Nat :=
  match _h : b[i]? with
  | some c => if spaceChar c then skipSpaces b (i + 1) else i
  | none => i
termination_by b.length - i
decreasing_by
  have := (List.getElem?_eq_some_iff.mp _h).1
  omega

theorem skipSpaces_ge (b : List Char) (i : Nat) : i ≤ skipSpaces b i := by
  fun_induction skipSpaces b i <;> omega

def escapes (b : List Char) (i : Nat) : Bool :=
  b[i]? == some '\\' && (match b[i + 1]? with
    | some c => asciiPunct c
    | none => false)

def angleEnd (b : List Char) (i : Nat) : Option Nat :=
  match _h : b[i]? with
  | none => none
  | some '>' => some (i + 1)
  | some '<' => none
  | some _ => if escapes b i then angleEnd b (i + 2) else angleEnd b (i + 1)
termination_by b.length - i
decreasing_by
  all_goals
    have := (List.getElem?_eq_some_iff.mp _h).1
    omega

def plainEnd (b : List Char) (i depth : Nat) : Option (Nat × Nat) :=
  match _h : b[i]? with
  | none => some (i, depth)
  | some c =>
    if c.toNat ≤ 32 || c.toNat == 127 then some (i, depth)
    else if escapes b i then plainEnd b (i + 2) depth
    else if c == '(' then
      if 32 < depth + 1 then none else plainEnd b (i + 1) (depth + 1)
    else if c == ')' then
      if depth == 0 then some (i, depth) else plainEnd b (i + 1) (depth - 1)
    else plainEnd b (i + 1) depth
termination_by b.length - i
decreasing_by
  all_goals
    have := (List.getElem?_eq_some_iff.mp _h).1
    omega

def destinationEnd (b : List Char) (at_ : Nat) : Option Nat :=
  if b[at_]? == some '<' then angleEnd b (at_ + 1)
  else
    match plainEnd b at_ 0 with
    | some (i, depth) => if at_ < i && depth == 0 then some i else none
    | none => none

def titleClose : Char → Option Char
  | '"' => some '"'
  | '\'' => some '\''
  | '(' => some ')'
  | _ => none

def feedTitle (b : List Char) (i : Nat) (close : Char) (ownLine : Bool) : Defs :=
  match _h : b[i]? with
  | none => .title close ownLine
  | some c =>
    if escapes b i then feedTitle b (i + 2) close ownLine
    else if c == close then (if skipSpaces b (i + 1) == b.length then .start else .text)
    else if close == ')' && c == '(' then .text
    else feedTitle b (i + 1) close ownLine
termination_by b.length - i
decreasing_by
  all_goals
    have := (List.getElem?_eq_some_iff.mp _h).1
    omega

def feedColon (b : List Char) (i : Nat) (newline : Bool) : Defs :=
  let i := skipSpaces b i
  if i == b.length then (if newline then .text else .colon true)
  else
    match destinationEnd b i with
    | none => .text
    | some e =>
      let after := skipSpaces b e
      if after == b.length then .dest
      else if after == e then .text
      else
        match b[after]?.bind titleClose with
        | none => .text
        | some close => feedTitle b (after + 1) close false

def feedLabel (b : List Char) (i chars : Nat) (nonblank : Bool) : Defs :=
  if maxLabel < chars then .text
  else
    match _h : b[i]? with
    | none => .label (chars + 1) nonblank
    | some c =>
      if escapes b i then feedLabel b (i + 2) (chars + 2) true
      else if c == '[' then .text
      else if c == ']' then
        if !nonblank || b[i + 1]? != some ':' then .text else feedColon b (i + 2) false
      else feedLabel b (i + 1) (chars + 1) (nonblank || !spaceChar c)
termination_by b.length - i
decreasing_by
  all_goals
    have := (List.getElem?_eq_some_iff.mp _h).1
    omega

def feedStart (b : List Char) (i : Nat) : Defs :=
  if b[i]? == some '[' then feedLabel b (i + 1) 0 false else .text

def Defs.feed (d : Defs) (b : List Char) : Defs :=
  let i := skipSpaces b 0
  match d with
  | .text => .text
  | .start => feedStart b i
  | .label chars nonblank => feedLabel b i chars nonblank
  | .colon newline => feedColon b i newline
  | .dest =>
    match b[i]?.bind titleClose with
    | some close => feedTitle b (i + 1) close true
    | none => feedStart b i
  | .title close ownLine => feedTitle b i close ownLine

end StrataParse.Model
