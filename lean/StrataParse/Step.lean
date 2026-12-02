import StrataParse.Fold
import StrataParse.Html

namespace StrataParse.Model

def maxNesting : Nat := 64

inductive ListKind where
  | bullet (c : Char)
  | ordered (d : Char)
  deriving DecidableEq, Repr

inductive Container where
  | quote
  | list (k : ListKind)
  | item (width : Nat) (empty : Bool)
  deriving DecidableEq, Repr

inductive Leaf where
  | none
  | para (d : Defs)
  | fence (c : Char) (len indent : Nat)
  | math
  | html (h : Html)
  | indented
  | limit
  deriving DecidableEq, Repr

structure State where
  containers : List Container
  leaf : Leaf
  deriving DecidableEq, Repr

def State.init : State := ⟨[], .none⟩

def Leaf.isPara : Leaf → Bool
  | .para _ => true
  | _ => false

inductive Event where
  | close
  | quote (at_ : Nat)
  | list (pos : Nat) (ordered : Bool)
  | item (pos at_ stop : Nat)
  | para (at_ len : Nat)
  | paraLine (at_ len : Nat)
  | setext (level : Nat)
  | atx (at_ level start stop : Nat)
  | rule (at_ : Nat)
  | fence (at_ : Nat) (info : Option (Nat × Nat))
  | code (start len : Nat) (shallow : Bool)
  | blank
  | fenceEnd
  | indented (start len : Nat)
  | math (at_ : Nat)
  | mathLine (start stop : Nat)
  | mathEnd (at_ : Nat)
  | html (at_ : Nat)
  | htmlEnd
  | limit (at_ : Nat)
  deriving DecidableEq, Repr

structure Cur where
  pos : Nat
  col : Nat
  part : Bool

def isSpace (c : Char) : Bool := c == ' ' || c == '\t'

def nsGo : List Char → Nat → Nat → Nat × Nat
  | ' ' :: r, p, col => nsGo r (p + 1) (col + 1)
  | '\t' :: r, p, col => nsGo r (p + 1) (col + 4 - col % 4)
  | _, p, col => (p, col)

def nonspace (b : List Char) (c : Cur) : Nat × Nat := nsGo (b.drop c.pos) c.pos c.col

def indentOf (b : List Char) (c : Cur) : Nat := (nonspace b c).2 - c.col

def blankAt (b : List Char) (c : Cur) : Bool := (nonspace b c).1 == b.length

def toNonspace (b : List Char) (c : Cur) : Cur := ⟨(nonspace b c).1, (nonspace b c).2, false⟩

def advCols (b : List Char) : Nat → Cur → Cur
  | 0, c => c
  | n + 1, c =>
    match b[c.pos]? with
    | some '\t' =>
      if (c.col + 1) % 4 == 0 then advCols b n ⟨c.pos + 1, c.col + 1, false⟩
      else advCols b n ⟨c.pos, c.col + 1, true⟩
    | some _ => advCols b n ⟨c.pos + 1, c.col + 1, false⟩
    | none => c

def advBytes (c : Cur) (n : Nat) : Cur := ⟨c.pos + n, c.col + n, false⟩

def Cur.start (c : Cur) : Nat := c.pos + (if c.part then 1 else 0)

def peekSpace (b : List Char) (c : Cur) : Bool :=
  match b[c.pos]? with
  | some ch => isSpace ch
  | none => false

def runOf (s : List Char) (ch : Char) : Nat := (s.takeWhile (· == ch)).length

def restBlank (s : List Char) : Bool := s.all isSpace

def isAtx (s : List Char) : Bool :=
  let h := runOf s '#'
  1 ≤ h && h ≤ 6 && (match s[h]? with
    | some c => isSpace c
    | none => true)

def trimEnd (b : List Char) (start : Nat) : Nat → Nat
  | 0 => 0
  | e + 1 =>
    if start < e + 1 && (match b[e]? with | some c => isSpace c | none => false) then trimEnd b start e
    else e + 1

def hashEnd (b : List Char) (start : Nat) : Nat → Nat
  | 0 => 0
  | e + 1 => if start < e + 1 && b[e]? == some '#' then hashEnd b start e else e + 1

def atx (b : List Char) (at_ : Nat) : Option (Nat × Nat × Nat) :=
  let h := runOf (b.drop at_) '#'
  if !(1 ≤ h && h ≤ 6) || (match b[at_ + h]? with | some c => !isSpace c | none => false) then none
  else
    let start := skipSpaces b (at_ + h)
    let e := trimEnd b start b.length
    let closing := hashEnd b start e
    let e := if closing < e && (closing == start || (match b[closing - 1]? with
      | some c => isSpace c
      | none => false)) then closing else e
    some (h, start, trimEnd b start e)

def openFence (b : List Char) (at_ : Nat) : Option (Char × Nat × Option (Nat × Nat)) :=
  match b[at_]? with
  | some c =>
    if c == '`' || c == '~' then
      let n := runOf (b.drop at_) c
      if n < 3 then none
      else
        let start := skipSpaces b (at_ + n)
        if c == '`' && (b.drop start).contains '`' then none
        else
          let e := trimEnd b start b.length
          some (c, n, if start < e then some (start, e) else none)
    else none
  | none => none

def closingFence (s : List Char) (ch : Char) : Nat :=
  let n := runOf s ch
  if 3 ≤ n && restBlank (s.drop n) then n else 0

def setextLevel (s : List Char) : Nat := if s.head? == some '=' then 1 else 2

def isSetext (s : List Char) : Bool :=
  match s with
  | c :: _ => (c == '=' || c == '-') && restBlank (s.drop (runOf s c))
  | [] => false

def isThematic (s : List Char) : Bool :=
  match s with
  | m :: _ =>
    (m == '*' || m == '-' || m == '_') && s.all (fun c => c == m || isSpace c) &&
      3 ≤ (s.filter (· == m)).length
  | [] => false

def prevNotDollar (b : List Char) (i : Nat) : Bool := i == 0 || b[i - 1]? != some '$'

def openScan : Bool → List Char → Option Bool
  | _, [] => none
  | _, '\\' :: r => openScan (r.head? == some '$') (r.drop 1)
  | pd, '$' :: r =>
    if runOf ('$' :: r) '$' == 2 && !pd then some (restBlank r.tail)
    else openScan true (r.drop (runOf ('$' :: r) '$' - 1))
  | _, _ :: r => openScan false r
termination_by _ s => s.length
decreasing_by
  all_goals simp_wf
  all_goals omega

def closeScan : Bool → List Char → Bool
  | _, [] => false
  | _, '\\' :: r => closeScan (r.head? == some '$') (r.drop 1)
  | pd, '$' :: r =>
    if runOf ('$' :: r) '$' == 2 && !pd && restBlank r.tail then true
    else closeScan true (r.drop (runOf ('$' :: r) '$' - 1))
  | _, _ :: r => closeScan false r
termination_by _ s => s.length
decreasing_by
  all_goals simp_wf
  all_goals omega

inductive MathOpen where
  | openBlock
  | closed
  deriving DecidableEq

def mathOpen (b : List Char) (at_ : Nat) : Option MathOpen :=
  let s := b.drop at_
  if runOf s '$' == 4 && restBlank (s.drop 4) then some .closed
  else if !(runOf s '$' == 2 && prevNotDollar b at_) then none
  else
    match openScan true (s.drop 2) with
    | none => some .openBlock
    | some true => some .closed
    | some false => none

theorem runOf_pos_of_get {b : List Char} {i : Nat} (h : b[i]? = some '$') : 1 ≤ runOf (b.drop i) '$' := by
  have hl := (List.getElem?_eq_some_iff.mp h)
  rw [List.drop_eq_getElem_cons hl.1, hl.2]
  simp [runOf]

def mathCloser (b : List Char) (i : Nat) : Option Nat :=
  match _h : b[i]? with
  | none => none
  | some '\\' => mathCloser b (i + 2)
  | some '$' =>
    if runOf (b.drop i) '$' == 2 && prevNotDollar b i && restBlank (b.drop (i + 2)) then some i
    else mathCloser b (i + runOf (b.drop i) '$')
  | some _ => mathCloser b (i + 1)
termination_by b.length - i
decreasing_by
  all_goals have := (List.getElem?_eq_some_iff.mp _h).1
  all_goals try omega
  have := runOf_pos_of_get _h
  omega

def contains (s p : List Char) : Bool :=
  match s with
  | [] => p.isEmpty
  | _ :: r => startsWith s p || contains r p

structure Marker where
  kind : ListKind
  len : Nat
  width : Nat
  cur : Cur

def markerKind (s : List Char) (interrupts : Bool) : Option (ListKind × Nat) :=
  match s with
  | m :: _ =>
    if m == '-' || m == '+' || m == '*' then some (.bullet m, 0)
    else if m.isDigit then
      let digits := (s.takeWhile Char.isDigit).length
      match s[digits]? with
      | some d =>
        if digits ≤ 9 && (d == '.' || d == ')') then
          let one := s[digits - 1]? == some '1' && (s.take (digits - 1)).all (· == '0')
          if interrupts && !one then none else some (.ordered d, digits)
        else none
      | none => none
    else none
  | [] => none

def spaceScan (b : List Char) (start : Cur) : Nat → Cur → Cur
  | 0, c => c
  | n + 1, c =>
    if c.col - start.col ≤ 5 && peekSpace b c then spaceScan b start n (advCols b 1 c) else c

def markerRest (b : List Char) (start : Cur) : Cur × Nat :=
  let scan := spaceScan b start 6 start
  let spaces := scan.col - start.col
  if 5 ≤ spaces || spaces < 1 || b[scan.pos]?.isNone then
    ((if 0 < spaces then advCols b 1 start else start), 1)
  else (scan, spaces)

def markerFollows (after : List Char) (interrupts : Bool) : Bool :=
  (match after with
    | [] => true
    | c :: _ => isSpace c) && !(interrupts && restBlank after)

def listMarker (b : List Char) (c : Cur) (interrupts : Bool) : Option Marker :=
  let at_ := (nonspace b c).1
  let ind := indentOf b c
  if 4 ≤ ind then none
  else
    let s := b.drop at_
    match markerKind s interrupts with
    | none => none
    | some (kind, extra) =>
      let len := extra + 1
      let rest := markerRest b (advBytes (toNonspace b c) len)
      if markerFollows (s.drop len) interrupts then some ⟨kind, len, ind + len + rest.2, rest.1⟩
      else none

theorem nsGo_ge (l : List Char) (p col : Nat) : p ≤ (nsGo l p col).1 := by
  fun_induction nsGo l p col <;> (try simp only) <;> omega

theorem nonspace_ge (b : List Char) (c : Cur) : c.pos ≤ (nonspace b c).1 := nsGo_ge _ _ _

theorem advCols_ge (b : List Char) (n : Nat) (c : Cur) : c.pos ≤ (advCols b n c).pos := by
  fun_induction advCols b n c <;> (try simp only at *) <;> omega

theorem spaceScan_ge (b : List Char) (start : Cur) : ∀ n (c : Cur), c.pos ≤ (spaceScan b start n c).pos := by
  intro n
  induction n with
  | zero => intro c; simp [spaceScan]
  | succ n ih =>
    intro c
    unfold spaceScan
    split
    · exact Nat.le_trans (advCols_ge b 1 c) (ih _)
    · exact Nat.le_refl _

theorem markerRest_ge (b : List Char) (start : Cur) : start.pos ≤ (markerRest b start).1.pos := by
  unfold markerRest
  simp only
  split
  · split
    · exact advCols_ge b 1 start
    · exact Nat.le_refl _
  · exact spaceScan_ge b start 6 start

theorem lt_length_of_drop_head {b : List Char} {n : Nat} {x : Char} (h : (b.drop n).head? = some x) :
    n < b.length := by
  rw [List.head?_drop] at h
  exact (List.getElem?_eq_some_iff.mp h).1

theorem markerKind_nonempty {s : List Char} {i : Bool} {r : ListKind × Nat}
    (h : markerKind s i = some r) : ∃ x t, s = x :: t := by
  cases s with
  | nil => simp [markerKind] at h
  | cons x t => exact ⟨x, t, rfl⟩

theorem listMarker_cursor_gt (b : List Char) (c : Cur) (i : Bool) (m : Marker)
    (h : listMarker b c i = some m) : c.pos < m.cur.pos ∧ c.pos < b.length := by
  have hns := nonspace_ge b c
  unfold listMarker at h
  simp only at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · rename_i kind extra hk
      obtain ⟨x, t, hs⟩ := markerKind_nonempty hk
      have hlt : (nonspace b c).1 < b.length := lt_length_of_drop_head (x := x) (by rw [hs]; rfl)
      split at h
      · injection h with h
        subst h
        have := markerRest_ge b (advBytes (toNonspace b c) (extra + 1))
        simp only [advBytes, toNonspace] at this ⊢
        omega
      · simp at h

theorem quote_cursor_gt (b : List Char) (c : Cur) :
    c.pos < (if peekSpace b (advBytes (toNonspace b c) 1) then advCols b 1 (advBytes (toNonspace b c) 1)
      else advBytes (toNonspace b c) 1).pos := by
  have h := nonspace_ge b c
  have hc1 : (advBytes (toNonspace b c) 1).pos = (nonspace b c).1 + 1 := rfl
  have h2 := advCols_ge b 1 (advBytes (toNonspace b c) 1)
  generalize advBytes (toNonspace b c) 1 = c1 at hc1 h2 ⊢
  split <;> omega

structure Line where
  state : State
  matched : Nat
  unmatched : Bool

def Line.closeUnmatched (l : Line) : Line :=
  if l.unmatched then
    { state := ⟨l.state.containers.take l.matched, .none⟩, matched := l.matched, unmatched := false }
  else l

def setLastEmptyFalse : List Container → List Container
  | [] => []
  | [.item w _] => [.item w false]
  | [c] => [c]
  | c :: cs => c :: setLastEmptyFalse cs

def Line.makeRoom (cap : Nat) (l : Line) (item : Option ListKind) : Line × Bool :=
  let l := l.closeUnmatched
  let cs := l.state.containers
  let cs := match cs.getLast? with
    | some (.list k) => if some k != item then cs.dropLast else cs
    | _ => cs
  let cs := setLastEmptyFalse cs
  ({ l with state := { l.state with containers := cs } }, decide (cs.length < cap))

def Line.closeEvents (l : Line) : List Event :=
  if l.unmatched then
    (if l.state.leaf == .none then [] else [.close]) ++ List.replicate (l.state.containers.length - l.matched) .close
  else []

def Line.roomEvents (l : Line) (item : Option ListKind) : List Event :=
  l.closeEvents ++
    (match l.closeUnmatched.state.containers.getLast? with
      | some (.list k) => if some k != item then [.close] else []
      | _ => [])

def Line.setLeaf (l : Line) (leaf : Leaf) : Line := { l with state := { l.state with leaf := leaf } }

def Line.push (l : Line) (c : Container) : Line :=
  { l with state := { l.state with containers := l.state.containers ++ [c] } }

def matchContainers (b : List Char) : List Container → Cur → Nat → Cur × Nat
  | [], c, m => (c, m)
  | .quote :: rest, c, m =>
    let at_ := (nonspace b c).1
    if indentOf b c ≤ 3 && b[at_]? == some '>' then
      let c := advBytes (toNonspace b c) 1
      let c := if peekSpace b c then advCols b 1 c else c
      matchContainers b rest c (m + 1)
    else (c, m)
  | .list _ :: rest, c, m => matchContainers b rest c (m + 1)
  | .item w e :: rest, c, m =>
    if e && blankAt b c then (c, m)
    else if w ≤ indentOf b c then matchContainers b rest (advCols b w c) (m + 1)
    else if blankAt b c && !e then matchContainers b rest (toNonspace b c) (m + 1)
    else (c, m)

def quoteCursor (b : List Char) (c : Cur) : Cur :=
  if peekSpace b (advBytes (toNonspace b c) 1) then advCols b 1 (advBytes (toNonspace b c) 1)
  else advBytes (toNonspace b c) 1

def Leaf.feed (leaf : Leaf) (s : List Char) : Leaf :=
  match leaf with
  | .para d => .para (d.feed s)
  | l => l

def Leaf.hasText (leaf : Leaf) : Bool :=
  match leaf with
  | .para d => d.hasText
  | _ => false

def openBlocks (cap : Nat) (b : List Char) (lazyCandidate : Bool) (l : Line) (c : Cur)
    (maybeLazy paraTip opened : Bool) : State :=
  let at_ := (nonspace b c).1
  let ind := indentOf b c
  let blank := at_ == b.length
  let s := b.drop at_
  let limit (l : Line) : State := (l.setLeaf .limit).state
  let finish (l : Line) (c : Cur) : State :=
    let at_ := (nonspace b c).1
    let blank := at_ == b.length
    if !opened && lazyCandidate && !blank then (l.setLeaf (l.state.leaf.feed (b.drop at_))).state
    else if paraTip && !blank then (l.setLeaf (l.state.leaf.feed (b.drop at_))).state
    else
      let l := l.closeUnmatched
      if blank then l.state
      else
        let (l, ok) := l.makeRoom cap none
        if !ok then limit l else (l.setLeaf (.para (Defs.start.feed (b.drop at_)))).state
  if 4 ≤ ind then
    if !maybeLazy && !blank then
      let (l, ok) := l.makeRoom cap none
      if !ok then limit l else (l.setLeaf .indented).state
    else finish l c
  else if _hq : s.head? = some '>' then
    let (l, ok) := l.makeRoom cap none
    if !ok then limit l
    else openBlocks cap b lazyCandidate (l.push .quote) (quoteCursor b c) false false true
  else if (atx b at_).isSome then
    let (l, ok) := l.makeRoom cap none
    if !ok then limit l else l.state
  else
    match openFence b at_ with
    | some (ch, n, _) =>
      let (l, ok) := l.makeRoom cap none
      if !ok then limit l else (l.setLeaf (.fence ch n ind)).state
    | none =>
      match mathOpen b at_ with
      | some m =>
        let (l, ok) := l.makeRoom cap none
        if !ok then limit l
        else
          match m with
          | .closed => l.state
          | .openBlock => (l.setLeaf .math).state
      | none =>
        match htmlStartAt b at_ (!maybeLazy) with
        | some h =>
          let (l, ok) := l.makeRoom cap none
          if !ok then limit l
          else if h.endsOn s then l.state else (l.setLeaf (.html h)).state
        | none =>
          if paraTip && isSetext s && l.state.leaf.hasText then (l.setLeaf .none).state
          else if isThematic s then
            let (l, ok) := l.makeRoom cap none
            if !ok then limit l else l.state
          else
            match _hm : listMarker b c paraTip with
            | some m =>
              let (l, ok) := l.makeRoom cap (some m.kind)
              if !ok then limit l
              else
                let fresh := l.state.containers.getLast? != some (.list m.kind)
                let l := if fresh then l.push (.list m.kind) else l
                if fresh && cap ≤ l.state.containers.length then limit l
                else openBlocks cap b lazyCandidate (l.push (.item m.width true)) m.cur false false true
            | none => finish l c
termination_by b.length - c.pos
decreasing_by
  · have h1 := quote_cursor_gt b c
    have h2 := nonspace_ge b c
    have h3 := lt_length_of_drop_head _hq
    simp only [quoteCursor]
    omega
  · have := listMarker_cursor_gt b c paraTip m _hm
    omega

def mathCloseAt (b : List Char) (at_ : Nat) : Nat :=
  if runOf (b.drop at_) '$' == 4 then at_ + 2 else (mathCloser b (at_ + 2)).getD b.length

def openEvents (cap : Nat) (b : List Char) (lazyCandidate : Bool) (l : Line) (c : Cur)
    (maybeLazy paraTip opened : Bool) : List Event :=
  let at_ := (nonspace b c).1
  let ind := indentOf b c
  let blank := at_ == b.length
  let s := b.drop at_
  let finish (l : Line) (c : Cur) : List Event :=
    let at_ := (nonspace b c).1
    let blank := at_ == b.length
    if !opened && lazyCandidate && !blank then [.paraLine at_ b.length]
    else if paraTip && !blank then [.paraLine at_ b.length]
    else
      let pre := l.closeEvents
      let l := l.closeUnmatched
      if blank then pre
      else
        let ev := l.roomEvents none
        let (_, ok) := l.makeRoom cap none
        pre ++ ev ++ (if !ok then [.limit at_] else [.para at_ b.length])
  let room (item : Option ListKind) (k : List Event) : List Event :=
    l.roomEvents item ++ (if (l.makeRoom cap item).2 then k else [.limit at_])
  if 4 ≤ ind then
    if !maybeLazy && !blank then room none [.indented (advCols b 4 c).start b.length]
    else finish l c
  else if _hq : s.head? = some '>' then
    let (l', ok) := l.makeRoom cap none
    if !ok then room none []
    else l.roomEvents none ++ [.quote at_] ++
      openEvents cap b lazyCandidate (l'.push .quote) (quoteCursor b c) false false true
  else
    match atx b at_ with
    | some (lv, st, en) => room none [.atx at_ lv st en]
    | none =>
    match openFence b at_ with
    | some (_, _, info) => room none [.fence at_ info]
    | none =>
      match mathOpen b at_ with
      | some .closed => room none [.math at_, .mathLine (at_ + 2) (mathCloseAt b at_), .mathEnd (mathCloseAt b at_)]
      | some .openBlock => room none [.math at_, .mathLine (at_ + 2) b.length]
      | none =>
        match htmlStartAt b at_ (!maybeLazy) with
        | some h => room none (if h.endsOn s then [.html at_, .htmlEnd] else [.html at_])
        | none =>
          if paraTip && isSetext s && l.state.leaf.hasText then [.setext (setextLevel s)]
          else if isThematic s then room none [.rule at_]
          else
            match _hm : listMarker b c paraTip with
            | some m =>
              let (l', ok) := l.makeRoom cap (some m.kind)
              if !ok then room (some m.kind) []
              else
                let fresh := l'.state.containers.getLast? != some (.list m.kind)
                let l'' := if fresh then l'.push (.list m.kind) else l'
                let listEv := if fresh then [Event.list c.pos (match m.kind with
                  | .ordered _ => true
                  | .bullet _ => false)] else []
                if fresh && cap ≤ l''.state.containers.length then l.roomEvents (some m.kind) ++ listEv ++ [.limit at_]
                else l.roomEvents (some m.kind) ++ listEv ++ [.item c.pos at_ (at_ + m.len)] ++
                  openEvents cap b lazyCandidate (l''.push (.item m.width true)) m.cur false false true
            | none => finish l c
termination_by b.length - c.pos
decreasing_by
  · have h1 := quote_cursor_gt b c
    have h2 := nonspace_ge b c
    have h3 := lt_length_of_drop_head _hq
    simp only [quoteCursor]
    omega
  · have := listMarker_cursor_gt b c paraTip m _hm
    omega

def stripCols (b : List Char) : Nat → Cur → Cur
  | 0, c => c
  | n + 1, c => if peekSpace b c then stripCols b n (advCols b 1 c) else c

def leafStep (b : List Char) (st : State) (c : Cur) : Option State ⊕ State :=
  match st.leaf with
  | .fence ch n _ =>
    let at_ := (nonspace b c).1
    if indentOf b c ≤ 3 && n ≤ closingFence (b.drop at_) ch then .inl (some ⟨st.containers, .none⟩)
    else .inl none
  | .math =>
    if closeScan (!prevNotDollar b c.start) (b.drop c.start) then .inl (some ⟨st.containers, .none⟩)
    else .inl none
  | .html h =>
    if h.endsAtBlank && blankAt b c then .inr ⟨st.containers, .none⟩
    else if h.endsOn (b.drop c.pos) then .inl (some ⟨st.containers, .none⟩)
    else .inl none
  | .indented =>
    if 4 ≤ indentOf b c || blankAt b c then .inl none else .inr ⟨st.containers, .none⟩
  | .para _ => if blankAt b c then .inr ⟨st.containers, .none⟩ else .inr st
  | .limit => if !blankAt b c then .inl none else .inr ⟨st.containers, .none⟩
  | .none => .inr st

def leafEvents (b : List Char) (st : State) (c : Cur) : List Event :=
  match st.leaf with
  | .fence ch n ind =>
    let at_ := (nonspace b c).1
    if indentOf b c ≤ 3 && n ≤ closingFence (b.drop at_) ch then [.fenceEnd]
    else [.code (stripCols b ind c).start b.length (blankAt b c && indentOf b c < 4)]
  | .math =>
    if closeScan (!prevNotDollar b c.start) (b.drop c.start) then
      [.mathLine c.start ((mathCloser b c.start).getD b.length), .mathEnd ((mathCloser b c.start).getD b.length)]
    else [.mathLine c.start b.length]
  | .html h =>
    if h.endsAtBlank && blankAt b c then [.close]
    else if h.endsOn (b.drop c.pos) then [.htmlEnd]
    else []
  | .indented =>
    if 4 ≤ indentOf b c then [.code (advCols b 4 c).start b.length false]
    else if blankAt b c then [.blank]
    else [.close]
  | .para _ => if blankAt b c then [.close] else []
  | .limit => if !blankAt b c then [] else [.close]
  | .none => []

def stepWith (cap : Nat) (st : State) (b : List Char) : State :=
  let (c, matched) := matchContainers b st.containers ⟨0, 0, false⟩ 0
  let all := matched == st.containers.length
  let continued : Option State ⊕ State := if all then leafStep b st c else .inr st
  match continued with
  | .inl (some st') => st'
  | .inl none => st
  | .inr st =>
    let lazyCandidate := !all && st.leaf.isPara
    let maybeLazy := st.leaf.isPara
    let paraTip := all && st.leaf.isPara
    openBlocks cap b lazyCandidate ⟨st, matched, true⟩ c maybeLazy paraTip false

def eventsWith (cap : Nat) (st : State) (b : List Char) : List Event :=
  let (c, matched) := matchContainers b st.containers ⟨0, 0, false⟩ 0
  let all := matched == st.containers.length
  let continued : Option State ⊕ State := if all then leafStep b st c else .inr st
  let pre := if all then leafEvents b st c else []
  match continued with
  | .inl _ => pre
  | .inr st =>
    let lazyCandidate := !all && st.leaf.isPara
    let maybeLazy := st.leaf.isPara
    let paraTip := all && st.leaf.isPara
    pre ++ openEvents cap b lazyCandidate ⟨st, matched, true⟩ c maybeLazy paraTip false

def step (st : State) (b : List Char) : State := stepWith maxNesting st b

def advance (st : State) (b : List Char) : State × List Event := (step st b, eventsWith maxNesting st b)

def stepOut (st : State) (b : List Char) : State × List Unit := (step st b, [])

def trace (lines : List (List Char)) : List State := StrataParse.states stepOut State.init lines

def splitLines : List Nat → List (List Char) → List Char → List (List Char)
  | [], acc, cur => (acc ++ [cur])
  | 10 :: rest, acc, cur => splitLines rest (acc ++ [cur]) []
  | n :: rest, acc, cur => splitLines rest acc (cur ++ [Char.ofNat n])

def decode (args : List Nat) : Option (List (List Char)) :=
  match args with
  | 0 :: _ => some []
  | _ :: rest => some (splitLines rest [] [])
  | [] => none

def showKind : ListKind → String
  | .bullet c => s!"b{c.toNat}"
  | .ordered d => s!"o{d.toNat}"

def showContainer : Container → String
  | .quote => "q"
  | .list k => "l" ++ showKind k
  | .item w e => s!"i{w}{if e then "e" else "f"}"

def showDefs : Defs → String
  | .text => "t"
  | .start => "s"
  | .label n b => s!"l{n}{if b then "e" else "f"}"
  | .colon n => s!"c{if n then 1 else 0}"
  | .dest => "d"
  | .title c o => s!"T{c.toNat}{if o then 1 else 0}"

def showLeaf : Leaf → String
  | .none => "n"
  | .para d => "p" ++ showDefs d
  | .fence c n i => s!"f{c.toNat},{n},{i}"
  | .math => "m"
  | .html .raw => "hRaw"
  | .html .comment => "hc"
  | .html .instruction => "hInstruction"
  | .html .declaration => "hDeclaration"
  | .html .cdata => "hCdata"
  | .html .block => "hb"
  | .html .tag => "hTag"
  | .indented => "c"
  | .limit => "x"

def showState (s : State) : String :=
  String.join (s.containers.map fun c => showContainer c ++ ".") ++ showLeaf s.leaf

def showStates (ss : List State) : String := String.intercalate " " (ss.map showState)

def showEvent : Event → String
  | .close => "C"
  | .quote a => s!"Q:{a}"
  | .list p o => s!"L:{p}:{if o then 1 else 0}"
  | .item p a e => s!"I:{p}:{a}:{e}"
  | .para a l => s!"P:{a}:{l}"
  | .paraLine a l => s!"PL:{a}:{l}"
  | .setext lv => s!"S:{lv}"
  | .atx a lv s e => s!"A:{a}:{lv}:{s}:{e}"
  | .rule a => s!"R:{a}"
  | .fence a (some (s, e)) => s!"F:{a}:{s}:{e}"
  | .fence a none => s!"F:{a}:-"
  | .code s l sh => s!"K:{s}:{l}:{if sh then 1 else 0}"
  | .blank => "B"
  | .fenceEnd => "FE"
  | .indented s l => s!"IN:{s}:{l}"
  | .math a => s!"M:{a}"
  | .mathLine s e => s!"ML:{s}:{e}"
  | .mathEnd a => s!"ME:{a}"
  | .html a => s!"H:{a}"
  | .htmlEnd => "HE"
  | .limit a => s!"X:{a}"

def eventLines : State → List (List Char) → List String
  | _, [] => []
  | st, b :: rest =>
    let (st', evs) := advance st b
    (showState st' ++ "=" ++ String.intercalate "," (evs.map showEvent)) :: eventLines st' rest

def showEventTrace (lines : List (List Char)) : String := String.intercalate " " (eventLines State.init lines)

theorem model_reparse_eq_parse (e : LineEdit (List Char)) (mayStop : Nat → State → Bool) (r : Nat)
    (hr : r ≤ e.keep.length) :
    reparseTrace stepOut State.init e mayStop r = StrataParse.trace stepOut State.init e.new :=
  reparse_eq_parse stepOut State.init e mayStop r hr

end StrataParse.Model
