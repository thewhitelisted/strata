namespace StrataWatch

abbrev Name := Nat
abbrev Path := List Name

def gitName : Name := 0

inductive Kind where
  | file
  | dir
  | symlink
deriving DecidableEq, Repr

structure Meta where
  ino : Nat
  kind : Kind
  stamp : Nat
  cstamp : Nat
deriving DecidableEq, Repr

abbrev Table := List (Path × Meta)

def find (t : Table) (p : Path) : Option Meta :=
  (t.find? (fun e => decide (e.1 = p))).map (·.2)

def keys (t : Table) : List Path := t.map (·.1)

def inoAt (t : Table) (p : Path) : Option Nat := (find t p).map (·.ino)

def ignored (p : Path) : Bool := p.contains gitName

def wanted (p : Path) : Bool := !p.isEmpty && !ignored p

def view (t : Table) : Table := t.filter (fun e => wanted e.1)

def strictUnder (a p : Path) : Bool := decide (a.length < p.length) && a.isPrefixOf p

def properAncestors (p : Path) : List Path :=
  (List.range p.length).filterMap (fun k => if k = 0 then none else some (p.take k))

def dedup : List Path → List Path
  | [] => []
  | x :: xs => if (dedup xs).contains x then dedup xs else x :: dedup xs

def dedupNat : List Nat → List Nat
  | [] => []
  | x :: xs => if (dedupNat xs).contains x then dedupNat xs else x :: dedupNat xs

structure Fs where
  entries : Table
  locate : Option (Nat → Option Path)
  fold : Name → Name

structure Batch where
  touched : List Path
  rescan : List Path

inductive Event where
  | removed (p : Path) (k : Kind)
  | renamed (p q : Path) (k : Kind) (contentChanged : Bool)
  | created (p : Path) (k : Kind)
  | changed (p : Path) (k : Kind)
deriving DecidableEq, Repr

structure Out where
  events : List Event
  shadow : Table
  rescanned : List Path

inductive Acceptance where
  | fixpoint
  | all
  | vacantOnly
deriving DecidableEq, Repr

structure Variant where
  dirRule : Bool := true
  siblings : Bool := true
  ancestors : Bool := true
  rescanSeeds : Bool := true
  useLocate : Bool := true
  detectRenames : Bool := true
  goneNeedsVacate : Bool := true
  acceptance : Acceptance := .fixpoint
  foldReplace : Bool := true
  ctimeCounts : Bool := true
  keepUnchangedQuiet : Bool := true
  dropVanished : Bool := true
  kindIdentity : Bool := true
  walkTouched : Bool := true
  walkEvery : Bool := false
  spellings : Bool := true
  fileSiblingsOnly : Bool := false
  shadowSpellings : Bool := true
  foldWalks : Bool := true

def correct : Variant := {}

def sameMeta (v : Variant) (o n : Meta) : Bool :=
  o.ino == n.ino && (!v.kindIdentity || decide (o.kind = n.kind))

def sameObject (v : Variant) (a b : Option Meta) : Bool :=
  match a, b with
  | some x, some y => sameMeta v x y
  | _, _ => false

def isKind (k : Kind) (m : Option Meta) : Bool :=
  match m with
  | some x => decide (x.kind = k)
  | none => false

def grow (v : Variant) (sh : Table) (fs : Fs) (s : List Path) : List Path :=
  let d := fs.entries
  let anc := if v.ancestors then s.flatMap properAncestors else []
  let dirRule := if v.dirRule then s.flatMap (fun p =>
      if sameObject v (find sh p) (find d p) then []
      else
        (if isKind .dir (find d p) then (keys d).filter (strictUnder p) else []) ++
        (if isKind .dir (find sh p) then (keys sh).filter (strictUnder p) else []))
    else []
  let heldNow (i : Nat) : Bool := s.any (fun q => inoAt d q == some i)
  let locRule := match fs.locate with
    | none => []
    | some f => if !v.useLocate then [] else s.filterMap (fun p =>
        match find sh p with
        | some m => if heldNow m.ino then none else f m.ino
        | none => none)
  let sib := if v.siblings then s.flatMap (fun p =>
      ([find sh p, find d p].filterMap id).flatMap (fun m =>
        if !v.fileSiblingsOnly || m.kind = .file then keys (sh.filter (fun e => e.2.ino == m.ino))
        else []))
    else []
  let spell := if v.spellings then s.flatMap (fun p =>
      (keys d ++ (if v.shadowSpellings then keys sh else [])).filter
        (fun q => q != p && q.map fs.fold == p.map fs.fold))
    else []
  dedup ((s ++ anc ++ dirRule ++ locRule ++ sib ++ spell).filter wanted)

def foldedUnder (fs : Fs) (r p : Path) : Bool := (r.map fs.fold).isPrefixOf (p.map fs.fold)

def walkUnder (v : Variant) (fs : Fs) (r p : Path) : Bool :=
  if v.foldWalks then foldedUnder fs r p else r.isPrefixOf p

def under (sh : Table) (fs : Fs) (r : Path) : List Path :=
  (keys fs.entries ++ keys sh).filter (fun p => foldedUnder fs r p)

def maximalTouched (b : Batch) : List Path :=
  (b.touched.filter wanted).filter (fun t => !(b.touched.any (fun a => wanted a && strictUnder a t)))

def walkRoots (v : Variant) (b : Batch) : List Path :=
  if v.walkEvery then b.touched.filter wanted else maximalTouched b

def seeded (v : Variant) (sh : Table) (fs : Fs) (b : Batch) (x : Path) : Bool :=
  wanted x && (b.touched.contains x || b.rescan.contains x ||
    (((keys fs.entries).contains x || (keys sh).contains x) &&
      ((v.rescanSeeds && b.rescan.any (fun r => walkUnder v fs r x)) ||
       (v.walkTouched && (walkRoots v b).any (fun t => walkUnder v fs t x)))))

def seeds (v : Variant) (sh : Table) (fs : Fs) (b : Batch) : List Path :=
  dedup ((b.touched ++ b.rescan ++ keys fs.entries ++ keys sh).filter (seeded v sh fs b))

def fixpoint (f : List Path → List Path) : Nat → List Path → List Path
  | 0, s => s
  | n + 1, s =>
    let s' := f s
    if s'.length == s.length then s else fixpoint f n s'

def fuel (sh : Table) (fs : Fs) (s : List Path) : Nat :=
  s.length + (s.flatMap properAncestors).length + fs.entries.length + sh.length + 1

def scope (v : Variant) (sh : Table) (fs : Fs) (b : Batch) : List Path :=
  let s := seeds v sh fs b
  fixpoint (grow v sh fs) (fuel sh fs s) s

def gone (v : Variant) (sh d : Table) (s : List Path) (i : Nat) : List Path :=
  s.filter (fun p => inoAt sh p == some i && (inoAt d p != some i || !v.goneNeedsVacate))

def arrived (sh d : Table) (s : List Path) (i : Nat) : List Path :=
  s.filter (fun p => inoAt d p == some i && inoAt sh p != some i)

def candidates (v : Variant) (sh d : Table) (s : List Path) : List (Path × Path) :=
  (dedupNat (s.filterMap (inoAt sh))).filterMap (fun i =>
    match gone v sh d s i, arrived sh d s i with
    | [p], [q] =>
      if (find sh p).map (·.kind) == (find d q).map (·.kind) then some (p, q) else none
    | _, _ => none)

def accept (sh : Table) : Nat → List (Path × Path) → List (Path × Path)
  | 0, c => c
  | n + 1, c =>
    let c' := c.filter (fun m => (find sh m.2).isNone || c.any (fun o => o.1 == m.2))
    if c'.length == c.length then c else accept sh n c'

def moves (v : Variant) (sh d : Table) (s : List Path) : List (Path × Path) :=
  let c := if v.detectRenames then candidates v sh d s else []
  match v.acceptance with
  | .fixpoint => accept sh (c.length + 1) c
  | .all => c
  | .vacantOnly => c.filter (fun m => (find sh m.2).isNone)

def metaDiffers (v : Variant) (o n : Meta) : Bool :=
  o.stamp != n.stamp || (v.ctimeCounts && o.cstamp != n.cstamp)

def pathEvents (v : Variant) (sh d : Table) (mv : List (Path × Path)) (p : Path) : List Event :=
  let src := mv.any (fun m => m.1 == p)
  let dst := mv.any (fun m => m.2 == p)
  match find sh p, find d p with
  | some o, some n =>
    if sameMeta v o n then
      if n.kind ≠ .dir && (metaDiffers v o n || !v.keepUnchangedQuiet) then [.changed p n.kind] else []
    else if dst then []
    else if src then [.created p n.kind]
    else if v.foldReplace then [.changed p n.kind]
    else [.removed p o.kind, .created p n.kind]
  | some o, none => if src || !v.dropVanished then [] else [.removed p o.kind]
  | none, some n => if dst then [] else [.created p n.kind]
  | none, none => []

def renameEvents (sh d : Table) (mv : List (Path × Path)) : List Event :=
  mv.filterMap (fun m =>
    match find sh m.1, find d m.2 with
    | some o, some n => some (.renamed m.1 m.2 n.kind (n.kind ≠ .dir && o.stamp != n.stamp))
    | _, _ => none)

def keepVanished (v : Variant) (sh d : Table) (s : List Path) : Table :=
  if v.dropVanished then []
  else s.filterMap (fun p =>
    match find sh p, find d p with
    | some o, none => some (p, o)
    | _, _ => none)

def normaliseWith (v : Variant) (sh : Table) (fs : Fs) (b : Batch) : Out :=
  let d := fs.entries
  let s := scope v sh fs b
  let mv := moves v sh d s
  let inScope (p : Path) : Bool := s.contains p
  { events := renameEvents sh d mv ++ s.flatMap (pathEvents v sh d mv)
    shadow := sh.filter (fun e => !inScope e.1)
      ++ s.filterMap (fun p => (find d p).map (fun m => (p, m)))
      ++ keepVanished v sh d s
    rescanned := b.rescan }

def normalise : Table → Fs → Batch → Out := normaliseWith correct

def recordOwn (sh : Table) (p : Path) (m : Meta) : Table :=
  sh.filter (fun e => e.1 != p) ++ [(p, m)]

def setEntry (t : Table) (p : Path) (m : Meta) : Table :=
  t.map (fun e => if e.1 = p then (p, m) else e)

abbrev KTable := List (Path × Kind)

def kinds (t : Table) : KTable := t.map (fun e => (e.1, e.2.kind))

def findK (t : KTable) (p : Path) : Option Kind :=
  (t.find? (fun e => decide (e.1 = p))).map (·.2)

def replay (k : KTable) (evs : List Event) : Option KTable :=
  let removed := evs.filterMap (fun | .removed p kd => some (p, kd) | _ => none)
  let renamedFrom := evs.filterMap (fun | .renamed p _ kd _ => some (p, kd) | _ => none)
  let renamedTo := evs.filterMap (fun | .renamed _ q kd _ => some (q, kd) | _ => none)
  let created := evs.filterMap (fun | .created p kd => some (p, kd) | _ => none)
  let changed := evs.filterMap (fun | .changed p kd => some (p, kd) | _ => none)
  let leaving := removed ++ renamedFrom
  if !(leaving.all (fun e => findK k e.1 == some e.2)) then none
  else if !((dedup (keys' leaving)).length == leaving.length) then none
  else
    let k1 := k.filter (fun e => !(leaving.any (fun l => l.1 == e.1)))
    let arriving := renamedTo ++ created
    if !(arriving.all (fun e => (findK k1 e.1).isNone)) then none
    else if !((dedup (keys' arriving)).length == arriving.length) then none
    else
      let k2 := k1 ++ arriving
      if !(changed.all (fun e => (findK k2 e.1).isSome)) then none
      else if !((dedup (keys' changed)).length == changed.length) then none
      else some (k2.map (fun e =>
        match changed.find? (fun c => c.1 == e.1) with
        | some c => (e.1, c.2)
        | none => e))
where
  keys' (l : KTable) : List Path := l.map (·.1)

end StrataWatch
