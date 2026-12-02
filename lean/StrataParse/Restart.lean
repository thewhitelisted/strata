namespace StrataParse.Restart

structure Mask where
  close : Option Nat
  stop : Nat
  deriving DecidableEq, Repr

structure Text where
  len : Nat
  nls : Nat → Nat
  lineStart : Nat → Nat
  blank : Nat → Nat → Bool
  skip : Nat → Nat
  opening : Nat → Option Mask

structure TextLaws (t : Text) : Prop where
  nls_gt : ∀ p, p < t.len → p < t.nls p
  nls_le : ∀ p, t.nls p ≤ t.len
  lineStart_le : ∀ p, t.lineStart p ≤ p

inductive Fix where
  | remove
  | inert
  | shrink (stop : Nat)
  | add
  deriving DecidableEq, Repr

def Fix.rank : Fix → Nat
  | .remove => 0
  | .inert => 1
  | .shrink _ => 2
  | .add => 3

def Fix.arg : Fix → Nat
  | .shrink s => s
  | _ => 0

def Fix.trusted : Fix → Bool
  | .remove => true
  | .inert => true
  | .add => true
  | _ => false

structure Problem where
  site : Nat
  fix : Fix
  deriving DecidableEq, Repr

def Problem.lt (a b : Problem) : Bool :=
  a.site < b.site || (a.site == b.site &&
    (a.fix.rank < b.fix.rank || (a.fix.rank == b.fix.rank && a.fix.arg < b.fix.arg)))

def pmin : List Problem → Option Problem
  | [] => none
  | p :: ps =>
    match pmin ps with
    | none => some p
    | some q => if q.lt p then some q else some p

structure Marks where
  masks : List (Nat × Mask)
  inert : Nat → Bool
  stuck : Nat → Bool
  count : Nat → Nat

def emptyMarks : Marks := ⟨[], fun _ => false, fun _ => false, fun _ => 0⟩

def Marks.mask (m : Marks) (k : Nat) : Option Mask :=
  (m.masks.find? (·.1 == k)).map (·.2)

def Marks.unmask (m : Marks) (k : Nat) : Marks :=
  { m with masks := m.masks.filter (·.1 != k) }

def upd {α : Type} (f : Nat → α) (k : Nat) (v : α) : Nat → α :=
  fun q => if q = k then v else f q

def maxBelow : List (Nat × Mask) → Nat → Option (Nat × Mask)
  | [], _ => none
  | e :: es, at_ =>
    match maxBelow es at_ with
    | none => if e.1 < at_ then some e else none
    | some f => if e.1 < at_ && f.1 < e.1 then some e else some f

def maskedRegion (m : Marks) (at_ : Nat) : Bool :=
  match maxBelow m.masks at_ with
  | some (_, mask) => at_ < mask.stop
  | none => false

def insertMask (m : Marks) (at_ : Nat) (mask : Mask) : Marks :=
  { m with masks := (at_, mask) ::
      m.masks.filter (fun e => !(at_ < e.1 && e.1 < mask.stop) && e.1 != at_) }

def cap : Nat := 4

def change (t : Text) (m : Marks) (p : Problem) : Bool × Marks :=
  match p.fix with
  | .remove => ((m.mask p.site).isSome, m.unmask p.site)
  | .inert => (!m.inert p.site, { m.unmask p.site with inert := upd m.inert p.site true })
  | .shrink e =>
    match m.mask p.site with
    | some _ => (true, { m with masks := (p.site, ⟨none, e⟩) :: m.masks.filter (·.1 != p.site) })
    | none => (false, m)
  | .add =>
    if (m.mask p.site).isSome || maskedRegion m p.site then (false, m)
    else
      match t.opening p.site with
      | some mask => (true, insertMask m p.site mask)
      | none => (false, m)

def applyCore (t : Text) (m : Marks) (p : Problem) : Bool × Marks :=
  let m1 := { m with count := upd m.count p.site (m.count p.site + 1) }
  if cap < m.count p.site + 1 then
    (!m.stuck p.site, { m1.unmask p.site with stuck := upd m.stuck p.site true })
  else change t m1 p

def clearAfter (m : Marks) (site : Nat) : Marks :=
  { m with inert := fun q => if site < q then false else m.inert q }

def apply (t : Text) (m : Marks) (p : Problem) : Bool × Marks :=
  let r := applyCore t m p
  if r.1 then (true, clearAfter r.2 p.site) else (false, r.2)

inductive Kind where
  | para
  | html (stop : Nat) (follows : Bool)
  | other
  deriving DecidableEq, Repr

structure Leaf where
  start : Nat
  kind : Kind
  deriving DecidableEq, Repr

structure Root where
  start : Nat
  stop : Nat
  tag : Nat
  leaf : Option Kind
  deriving DecidableEq, Repr

structure Frontier where
  at_ : Nat
  topLevel : Bool
  depth : Nat
  lastSep : Nat
  paraOpen : Bool
  deriving DecidableEq, Repr

def Frontier.start (pos : Nat) : Frontier := ⟨pos, true, 0, 0, false⟩

structure View where
  leaves : List Leaf
  roots : List Root
  fed : Nat

structure Oracle where
  parse : Marks → Frontier → Nat → View
  restart : Marks → Frontier → Nat → Nat → Option Frontier
  verify : Marks → Nat → Nat → List Nat → Bool × Nat

def leafFix (t : Text) (m : Marks) (first : Nat) : Kind → Option Fix
  | .para =>
    match m.mask first with
    | some _ => some .inert
    | none =>
      if m.inert first || m.stuck first then none
      else (t.opening first).map (fun _ => .add)
  | .html stop follows =>
    match m.mask first with
    | some mask =>
      if follows then some .remove
      else if stop < mask.stop then some (.shrink stop)
      else none
    | none => none
  | .other => none

def leafSeen (m : Marks) (first : Nat) : Kind → Option Nat
  | .other => none
  | _ => if (m.mask first).isSome then some first else none

def auditLeaf (t : Text) (m : Marks) (l : Leaf) : Option Problem × Option Nat :=
  ((leafFix t m (t.skip l.start) l.kind).map (⟨t.skip l.start, ·⟩), leafSeen m (t.skip l.start) l.kind)

def leafGrown (m : Marks) (first : Nat) : Kind → Bool
  | .html stop follows =>
    match m.mask first with
    | some mask => !follows && mask.close.isNone && mask.stop < stop
    | none => false
  | _ => false

def grown (t : Text) (m : Marks) (leaves : List Leaf) : Bool :=
  leaves.any (fun l => leafGrown m (t.skip l.start) l.kind)

def audit (t : Text) (m : Marks) (leaves : List Leaf) (lo hi : Nat) : List Problem :=
  let rs := leaves.map (auditLeaf t m)
  let seen := rs.filterMap (·.2)
  rs.filterMap (·.1) ++
    (m.masks.filter (fun e => lo ≤ e.1 && e.1 < hi && !seen.contains e.1)).map
      (fun e => ⟨e.1, .remove⟩)

def containing (leaves : List Leaf) (site : Nat) : Nat :=
  (leaves.takeWhile (·.start ≤ site)).length

structure DState where
  marks : Marks
  fed : Nat
  frontier : Frontier
  width : Nat
  reach : Nat
  lastFix : Nat

inductive DOut where
  | fuel
  | fail (marks : Marks) (fed : Nat)
  | upto (marks : Marks) (fed : Nat) (at_ : Nat)

def windowEnd (t : Text) (r width reach : Nat) : Nat :=
  if t.len ≤ r + width then t.len
  else max (max (t.lineStart (r + width)) (t.nls (t.nls r))) reach

def settledAt (t : Text) (leaves : List Leaf) (atEof : Bool) : Nat :=
  match leaves.getLast? with
  | some l => if atEof then t.len else t.lineStart l.start
  | none => t.len

def chosen (t : Text) (m : Marks) (v : View) (r e : Nat) : Option Problem :=
  let settled := settledAt t v.leaves (e == t.len)
  pmin ((audit t m v.leaves r e).filter (fun p => p.site < settled || p.fix.trusted))

def candidate (leaves : List Leaf) (p : Problem) : Option Nat :=
  let k := containing leaves p.site
  match p.fix with
  | .remove => if 2 ≤ k then some (k - 2) else none
  | _ => if 1 ≤ k then some (k - 1) else none

def restartFor (o : Oracle) (m : Marks) (f : Frontier) (e : Nat) (leaves : List Leaf) (p : Problem) :
    Option Frontier :=
  match candidate leaves p with
  | some i => o.restart m f e i
  | none => some f

def dstep (t : Text) (o : Oracle) (target : Nat) (s : DState) : DOut ⊕ DState :=
  let r := s.frontier.at_
  if t.len ≤ r then .inl (.upto s.marks s.fed t.len)
  else
    let e := windowEnd t r s.width s.reach
    let v := o.parse s.marks s.frontier e
    let fed := s.fed + v.fed
    match chosen t s.marks v r e with
    | some p =>
      if p.site < s.lastFix then .inl (.fail s.marks fed)
      else
        match restartFor o s.marks s.frontier e v.leaves p with
        | none => .inl (.fail s.marks fed)
        | some f =>
          let a := apply t s.marks p
          if !a.1 then .inl (.fail a.2 fed)
          else if a.2.stuck p.site then .inl (.fail a.2 fed)
          else if f.topLevel && target ≤ f.at_ then .inl (.upto a.2 fed f.at_)
          else .inr ⟨a.2, fed, f, (e - r) / 2, 0, p.site⟩
    | none =>
      if e == t.len then .inl (.upto s.marks fed t.len)
      else
        match v.leaves.length with
        | 0 => .inr ⟨s.marks, fed, s.frontier, (e - r) * 2, t.nls e, s.lastFix⟩
        | k + 1 =>
          match o.restart s.marks s.frontier e k with
          | none => .inl (.fail s.marks fed)
          | some next =>
            if r < next.at_ then
              if next.topLevel && target ≤ next.at_ then .inl (.upto s.marks fed next.at_)
              else .inr ⟨s.marks, fed, next, (e - r) * 2, t.nls e, s.lastFix⟩
            else .inr ⟨s.marks, fed, s.frontier, (e - r) * 2, t.nls e, s.lastFix⟩

def decide (t : Text) (o : Oracle) (target : Nat) : Nat → DState → DOut
  | 0, _ => .fuel
  | n + 1, s =>
    match dstep t o target s with
    | .inl out => out
    | .inr s' => decide t o target n s'

inductive Blk where
  | root (start stop tag : Nat)
  | defs (start stop : Nat)
  | unrendered (start stop : Nat)
  deriving DecidableEq, Repr

structure Holes where
  holes : Nat → Nat → List Blk

def commitRoots (t : Text) (h : Holes) : List Root → Nat → List Blk → Nat × List Blk
  | [], pos, out => (pos, out)
  | r :: rs, pos, out =>
    let start := max (t.lineStart r.start) pos
    let last := max (r.stop - 1) r.start
    let stop := max (t.nls last) start
    commitRoots t h rs stop (out ++ h.holes pos start ++ [.root start stop r.tag])

def walkBack (t : Text) (pos : Nat) : Nat → Nat → Nat
  | 0, upto => upto
  | k + 1, upto =>
    if pos < upto && upto < t.len then
      let prev := t.lineStart (upto - 1)
      if t.blank prev upto then upto else walkBack t pos k prev
    else upto

def commit (t : Text) (h : Holes) (roots : List Root) (upto : Nat) (exact : Bool)
    (pos : Nat) (out : List Blk) : Nat × List Blk :=
  let c := commitRoots t h roots pos out
  let upto := if exact then upto else walkBack t c.1 upto upto
  if c.1 < upto then (upto, c.2 ++ h.holes c.1 upto) else c

structure PState where
  pos : Nat
  window : Nat
  marks : Marks
  fed : Nat
  out : List Blk
  fallbacks : Nat
  spent : Nat

def seqEnd (t : Text) (pos window : Nat) : Nat :=
  if t.len ≤ pos + window then t.len else t.nls (pos + window)

def boundary (t : Text) (m : Marks) (roots : List Root) (complete : Nat) : Option Problem :=
  match roots[complete]? with
  | some r =>
    match r.leaf with
    | some k => (auditLeaf t m ⟨r.start, k⟩).1.filter (·.fix == .remove)
    | none => none
  | none => none

def settle (t : Text) (m : Marks) (v : View) (complete pos e : Nat) : Option Problem :=
  let settledEnd := match v.roots[complete]? with
    | some r => t.lineStart r.start
    | none => e
  pmin (((audit t m v.leaves pos e).filter (·.site < settledEnd)) ++ (boundary t m v.roots complete).toList)

def seqComplete (t : Text) (v : View) (e : Nat) : Nat :=
  if e == t.len then v.roots.length else v.roots.length - 1

def seqApply (t : Text) (m : Marks) (v : View) (complete pos e : Nat) : Bool × Marks :=
  match settle t m v complete pos e with
  | some p => apply t m p
  | none => (false, m)

def seqUpto (t : Text) (v : View) (complete : Nat) : Nat :=
  match v.roots[complete]? with
  | some r => t.lineStart r.start
  | none => t.len

def sstep (t : Text) (h : Holes) (o : Oracle) (s : PState) : PState ⊕ PState :=
  let e := seqEnd t s.pos s.window
  let v := o.parse s.marks (Frontier.start s.pos) e
  let fed := s.fed + v.fed
  let complete := seqComplete t v e
  if complete == 0 && !(e == t.len) then .inr { s with fed := fed, window := s.window * 2 }
  else
    let a := seqApply t s.marks v complete s.pos e
    if a.1 then .inr { s with fed := fed, marks := a.2 }
    else
      let c := commit t h (v.roots.take complete) (seqUpto t v complete) false s.pos s.out
      .inl { s with pos := c.1, out := c.2, fed := fed, marks := a.2 }

def fillSeq (t : Text) (h : Holes) (o : Oracle) : Nat → PState → Option PState
  | 0, _ => none
  | n + 1, s =>
    match sstep t h o s with
    | .inl s' => some s'
    | .inr s' => fillSeq t h o n s'

def phaseEnd (t : Text) (upto : Nat) : Nat :=
  if upto < t.len then t.nls upto else upto

def lastLine (t : Text) (r : Root) : Nat := t.lineStart (max (r.stop - 1) r.start)

def cleanAt (t : Text) (pos upto : Nat) (roots : List Root) : Bool :=
  if upto ≤ pos || t.len ≤ upto then true
  else
    !(roots.any fun r => upto < t.nls (lastLine t r)) &&
      (t.blank (t.lineStart (upto - 1)) upto ||
        roots.any fun r => t.lineStart r.start ≤ t.lineStart (upto - 1) &&
          t.lineStart (upto - 1) ≤ lastLine t r)

def sitesIn (f : Nat → Bool) (lo hi : Nat) : List Nat :=
  (List.range' lo (hi - lo)).filter f

def restore (m saved : Marks) (k : Nat) : Marks where
  masks := m.masks.filter (·.1 < k) ++ saved.masks.filter (k ≤ ·.1)
  inert := fun q => if q < k then m.inert q else saved.inert q
  stuck := fun q => if q < k then m.stuck q else saved.stuck q
  count := fun q => if q < k then m.count q else saved.count q

def probe (o : Oracle) (m : Marks) (pos e : Nat) (inert : List Nat) : Bool × Nat :=
  if inert.isEmpty then (true, 0) else o.verify m pos e inert

def phaseRoots (v : View) (upto : Nat) : List Root :=
  v.roots.take (v.roots.takeWhile (·.start < upto)).length

def checksPass (t : Text) (m : Marks) (v : View) (pos upto : Nat) : Bool :=
  cleanAt t pos upto (phaseRoots v upto) && !(audit t m v.leaves pos upto).any (·.site < upto) &&
    !grown t m v.leaves && (sitesIn m.stuck pos upto).isEmpty

def phaseB (t : Text) (h : Holes) (o : Oracle) (s : PState) (m : Marks) (fed upto : Nat) :
    PState ⊕ Nat :=
  let e := phaseEnd t upto
  let v := o.parse m (Frontier.start s.pos) e
  let fed := fed + v.fed
  if !checksPass t m v s.pos upto then .inr fed
  else
    let pr := probe o m s.pos e (sitesIn m.inert s.pos upto)
    if !pr.1 then .inr (fed + pr.2)
    else
      let c := commit t h (phaseRoots v upto) upto true s.pos s.out
      .inl { s with pos := c.1, out := c.2, marks := restore m s.marks upto, fed := fed + pr.2 }

def budget : Nat := 64

def keepCount (t : Text) (roots : List Root) (site : Nat) : Nat :=
  (roots.takeWhile (fun r => t.lineStart r.start < t.lineStart site)).length - 1

def unrender (t : Text) (s : PState) : PState :=
  { s with out := s.out ++ [.unrendered s.pos t.len], pos := t.len }

def xstep (t : Text) (h : Holes) (o : Oracle) (s : PState) (width : Nat) : PState ⊕ (PState × Nat) :=
  if budget * t.len < s.spent then .inl (unrender t s)
  else
    let e := seqEnd t s.pos width
    let v := o.parse s.marks (Frontier.start s.pos) e
    let s := { s with fed := s.fed + v.fed, spent := s.spent + v.fed }
    let complete := seqComplete t v e
    if complete == 0 && !(e == t.len) then .inr (s, width * 2)
    else if grown t s.marks v.leaves then .inl (unrender t s)
    else
      match settle t s.marks v complete s.pos e with
      | some p =>
        let a := apply t s.marks p
        if a.1 then
          let roots := v.roots.take complete
          let k := keepCount t roots p.site
          let c := match roots[k]? with
            | some r => if 0 < k then commit t h (roots.take k) (t.lineStart r.start) false s.pos s.out
                else (s.pos, s.out)
            | none => (s.pos, s.out)
          .inr ({ s with marks := a.2, pos := c.1, out := c.2 }, max 1 (2 * (t.nls p.site - c.1)))
        else
          let w := o.parse a.2 (Frontier.start s.pos) t.len
          let c := commit t h w.roots t.len false s.pos s.out
          let fed := s.fed + w.fed
          let spent := s.spent + w.fed
          .inr ({ s with marks := a.2, pos := c.1, out := c.2, fed := fed, spent := spent }, width)
      | none =>
        let c := commit t h (v.roots.take complete) (seqUpto t v complete) false s.pos s.out
        .inr ({ s with pos := c.1, out := c.2 }, width * 2)

def fillExact (t : Text) (h : Holes) (o : Oracle) (target : Nat) : Nat → PState → Nat → Option PState
  | 0, _, _ => none
  | n + 1, s, width =>
    if t.len ≤ s.pos || target ≤ s.pos then some s
    else
      match xstep t h o s width with
      | .inl s' => some s'
      | .inr (s', w') => fillExact t h o target n s' w'

def fill (t : Text) (h : Holes) (o : Oracle) (n : Nat) (s : PState) : Option PState :=
  let target := s.pos + s.window
  let exactly := fun (m : Marks) (fed : Nat) =>
    fillExact t h o target n
      { s with marks := restore m s.marks s.pos, fed := fed, fallbacks := s.fallbacks + 1 } s.window
  match decide t o target n ⟨s.marks, s.fed, Frontier.start s.pos, 0, s.pos, s.pos⟩ with
  | .fuel => none
  | .fail m fed => exactly m fed
  | .upto m fed upto =>
    match phaseB t h o s m fed upto with
    | .inl s' => some s'
    | .inr fed => exactly m fed

def run (t : Text) (h : Holes) (o : Oracle) : Nat → PState → Option PState
  | 0, _ => none
  | n + 1, s =>
    if t.len ≤ s.pos then some s
    else
      match fill t h o n s with
      | none => none
      | some s' => run t h o n s'

end StrataParse.Restart
