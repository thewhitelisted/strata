import StrataWatch.Model

namespace StrataWatch

def nodupKeys (t : Table) : Bool := (dedup (keys t)).length == t.length

def treeClosed (t : Table) : Bool :=
  t.all (fun e => e.1.length == 1 || isKind .dir (find t e.1.dropLast))

def linksShare (t : Table) : Bool :=
  t.all (fun e => t.all (fun f =>
    e.2.ino != f.2.ino || (e.2 == f.2 && (e.2.kind != .dir || e.1 == f.1))))

def diskWF (t : Table) : Bool :=
  nodupKeys t && treeClosed t && linksShare t && t.all (fun e => !e.1.isEmpty)

def shadowWF (t : Table) : Bool :=
  nodupKeys t && treeClosed t && t.all (fun e => wanted e.1)

def inodeKinds (sh d : Table) : Bool :=
  sh.all (fun e => d.all (fun f => e.2.ino != f.2.ino || e.2.kind == f.2.kind))

def LocateSound (fs : Fs) : Prop :=
  ∀ f i q, fs.locate = some f → f i = some q → ∃ m, find fs.entries q = some m ∧ m.ino = i

def LocateComplete (fs : Fs) : Prop :=
  ∀ i q m, find fs.entries q = some m → m.ino = i → wanted q →
    ∃ f q', fs.locate = some f ∧ f i = some q'

def diffPaths (sh d : Table) : List Path :=
  dedup ((keys sh ++ keys (view d)).filter (fun p => find sh p != find (view d) p))

def touchedCovers (sh d : Table) (b : Batch) : Bool :=
  (diffPaths sh d).all (fun p => b.touched.contains p)

def reported (sh d : Table) (b : Batch) : Bool :=
  (diffPaths sh d).all (fun p =>
    b.touched.contains p
    || b.touched.any (fun a => wanted a && strictUnder a p)
    || b.touched.any (fun t => wanted t &&
        match find sh p with
        | some m => inoAt sh t == some m.ino || inoAt d t == some m.ino
        | none => false))

def links (t : Table) (i : Nat) : List Path := keys (t.filter (fun e => e.2.ino == i))

def agreeExcept (sh d : Table) (p : Path) : Bool :=
  (diffPaths sh d).all (fun x => x == p)

def SameTable (a b : Table) : Prop := ∀ p, find a p = find b p

abbrev Normaliser := Table → Fs → Batch → Out

def Covered (fs : Fs) (b : Batch) (x : Path) : Prop :=
  x ∈ b.touched ∨ (∃ r ∈ b.rescan, r.isPrefixOf x = true) ∨
    (∃ t ∈ b.touched, wanted t = true ∧ t.isPrefixOf x = true) ∨
    (∃ t ∈ b.touched, wanted t = true ∧ t.map fs.fold = x.map fs.fold ∧ x ∈ keys fs.entries)

instance (fs : Fs) (b : Batch) (x : Path) : Decidable (Covered fs b x) :=
  inferInstanceAs (Decidable (x ∈ b.touched ∨ (∃ r ∈ b.rescan, r.isPrefixOf x = true) ∨
    (∃ t ∈ b.touched, wanted t = true ∧ t.isPrefixOf x = true) ∨
    (∃ t ∈ b.touched, wanted t = true ∧ t.map fs.fold = x.map fs.fold ∧ x ∈ keys fs.entries)))

def preSubject : Event → Option Path
  | .removed p _ => some p
  | .renamed p _ _ _ => some p
  | .changed p _ => some p
  | .created _ _ => none

def postSubject : Event → Option Path
  | .created p _ => some p
  | .renamed _ q _ _ => some q
  | .changed p _ => some p
  | .removed _ _ => none

def TableSoundTouched (N : Normaliser) : Prop :=
  ∀ sh fs b, shadowWF sh → diskWF fs.entries → LocateSound fs →
    touchedCovers sh fs.entries b →
    SameTable (N sh fs b).shadow (view fs.entries)

def TableSoundReported (N : Normaliser) : Prop :=
  ∀ sh fs b, shadowWF sh → diskWF fs.entries → LocateSound fs →
    reported sh fs.entries b →
    SameTable (N sh fs b).shadow (view fs.entries)

def ShadowStaysWellFormed (N : Normaliser) : Prop :=
  ∀ sh fs b, shadowWF sh → diskWF fs.entries → LocateSound fs →
    shadowWF (N sh fs b).shadow

def RescanComplete (N : Normaliser) : Prop :=
  ∀ sh fs b r p, shadowWF sh → diskWF fs.entries → LocateSound fs →
    r ∈ b.rescan → r.isPrefixOf p → wanted p →
    find (N sh fs b).shadow p = find (view fs.entries) p

def RenameEmitted (N : Normaliser) : Prop :=
  ∀ sh fs b p q m m', shadowWF sh → diskWF fs.entries → LocateSound fs →
    inodeKinds sh fs.entries →
    Covered fs b q → wanted p → wanted q → p ≠ q →
    find sh p = some m → find fs.entries q = some m' → m'.ino = m.ino →
    inoAt fs.entries p ≠ some m.ino →
    links sh m.ino = [p] → links fs.entries m.ino = [q] →
    find sh q = none →
    ∃ c, Event.renamed p q m.kind c ∈ (N sh fs b).events

def SwapEmitted (N : Normaliser) : Prop :=
  ∀ sh fs b p q m n, shadowWF sh → diskWF fs.entries → LocateSound fs →
    inodeKinds sh fs.entries →
    Covered fs b p → Covered fs b q → wanted p → wanted q → p ≠ q →
    find sh p = some m → find sh q = some n →
    inoAt fs.entries p = some n.ino → inoAt fs.entries q = some m.ino →
    links sh m.ino = [p] → links sh n.ino = [q] →
    links fs.entries m.ino = [q] → links fs.entries n.ino = [p] →
    (∃ c, Event.renamed p q m.kind c ∈ (N sh fs b).events) ∧
    (∃ c, Event.renamed q p n.kind c ∈ (N sh fs b).events)

def NoRenameFromLiveLink (N : Normaliser) : Prop :=
  ∀ sh fs b p q k c, shadowWF sh → diskWF fs.entries → LocateSound fs →
    (inoAt sh p).isSome → inoAt fs.entries p = inoAt sh p →
    Event.renamed p q k c ∉ (N sh fs b).events

def HardLinkIsCreated (N : Normaliser) : Prop :=
  ∀ sh fs b p q m, shadowWF sh → diskWF fs.entries → LocateSound fs →
    inodeKinds sh fs.entries →
    Covered fs b q → wanted q → find sh p = some m → m.kind = .file → links sh m.ino = [p] →
    inoAt fs.entries p = some m.ino → inoAt fs.entries q = some m.ino →
    find sh q = none →
    Event.created q .file ∈ (N sh fs b).events

def ReplaceIsChange (N : Normaliser) : Prop :=
  ∀ sh fs b p q m o, shadowWF sh → diskWF fs.entries → LocateSound fs →
    inodeKinds sh fs.entries →
    Covered fs b p → Covered fs b q → wanted p → wanted q → p ≠ q →
    find sh p = some m → find sh q = some o →
    links sh m.ino = [p] → links fs.entries m.ino = [q] → find fs.entries p = none →
    links fs.entries o.ino = [] →
    Event.changed q m.kind ∈ (N sh fs b).events ∧
    Event.removed p m.kind ∈ (N sh fs b).events ∧
    ∀ c, Event.renamed p q m.kind c ∉ (N sh fs b).events

def RenameTargetVacated (N : Normaliser) : Prop :=
  ∀ sh fs b p q k c, shadowWF sh → diskWF fs.entries → LocateSound fs →
    Event.renamed p q k c ∈ (N sh fs b).events →
    (find sh q = none ∨ ∃ r k' c', Event.renamed q r k' c' ∈ (N sh fs b).events) ∧
    ∀ k', Event.removed q k' ∉ (N sh fs b).events

def NetEffect (N : Normaliser) : Prop :=
  ∀ sh fs b p, shadowWF sh → diskWF fs.entries → LocateSound fs →
    ((N sh fs b).events.filter (fun e => preSubject e == some p)).length ≤ 1 ∧
    ((N sh fs b).events.filter (fun e => postSubject e == some p)).length ≤ 1 ∧
    ¬ ((∃ k, Event.removed p k ∈ (N sh fs b).events) ∧ (∃ k, Event.created p k ∈ (N sh fs b).events))

def SamePathReplaceIsChanged (N : Normaliser) : Prop :=
  ∀ sh fs b p o n, shadowWF sh → diskWF fs.entries → LocateSound fs →
    Covered fs b p → wanted p → find sh p = some o → find fs.entries p = some n → o.ino ≠ n.ino →
    links sh n.ino = [] → links fs.entries o.ino = [] →
    (N sh fs b).events.filter (fun e => preSubject e == some p || postSubject e == some p)
      = [Event.changed p n.kind]

def FolderExpansion (N : Normaliser) : Prop :=
  ∀ sh fs b d e c s m, shadowWF sh → diskWF fs.entries → LocateSound fs →
    inodeKinds sh fs.entries →
    find sh e = none →
    Event.renamed d e .dir c ∈ (N sh fs b).events →
    s ≠ [] → wanted (d ++ s) → wanted (e ++ s) →
    find sh (d ++ s) = some m →
    links sh m.ino = [d ++ s] → links fs.entries m.ino = [e ++ s] →
    ∃ c', Event.renamed (d ++ s) (e ++ s) m.kind c' ∈ (N sh fs b).events

def MovedTreeSettled (N : Normaliser) : Prop :=
  ∀ sh fs b p q m x, shadowWF sh → diskWF fs.entries → LocateSound fs →
    Covered fs b q → wanted p → wanted q → p ≠ q →
    find sh p = some m → inoAt fs.entries q = some m.ino → inoAt fs.entries p ≠ some m.ino →
    links sh m.ino = [p] →
    (p.isPrefixOf x = true ∨ q.isPrefixOf x = true) → wanted x →
    find (N sh fs b).shadow x = find (view fs.entries) x

def DestinationFirstMove (N : Normaliser) : Prop :=
  ∀ sh fs b p q m, shadowWF sh → diskWF fs.entries → LocateSound fs →
    inodeKinds sh fs.entries →
    q ∈ b.touched → wanted p → wanted q → p ≠ q →
    find sh p = some m → inoAt fs.entries q = some m.ino → inoAt fs.entries p ≠ some m.ino →
    links sh m.ino = [p] → links fs.entries m.ino = [q] →
    (find sh q = none → ∃ c, Event.renamed p q m.kind c ∈ (N sh fs b).events) ∧
    (∀ s n, s ≠ [] → wanted (p ++ s) → find sh (p ++ s) = some n →
      links sh n.ino = [p ++ s] → links fs.entries n.ino = [q ++ s] → find sh (q ++ s) = none →
      (∃ c, Event.renamed (p ++ s) (q ++ s) n.kind c ∈ (N sh fs b).events) ∧
      (∀ k, Event.removed (p ++ s) k ∉ (N sh fs b).events) ∧
      (∀ k, Event.created (q ++ s) k ∉ (N sh fs b).events)) ∧
    (∀ x, (p.isPrefixOf x = true ∨ q.isPrefixOf x = true) → wanted x →
      find (N sh fs b).shadow x = find (view fs.entries) x)

def SpellingsSettled (N : Normaliser) : Prop :=
  ∀ sh fs b x y, shadowWF sh → diskWF fs.entries → LocateSound fs →
    Covered fs b x → wanted x →
    wanted y → y.map fs.fold = x.map fs.fold →
    find (N sh fs b).shadow y = find (view fs.entries) y

def FoldUnique (fs : Fs) (t : Table) : Prop :=
  ∀ x y, x ∈ keys t → y ∈ keys t → x.map fs.fold = y.map fs.fold → x = y

def SpellingsUnique (N : Normaliser) : Prop :=
  ∀ sh fs b, shadowWF sh → diskWF fs.entries → LocateSound fs →
    FoldUnique fs sh → FoldUnique fs fs.entries → FoldUnique fs (N sh fs b).shadow

def Quiescent (N : Normaliser) : Prop :=
  ∀ sh fs b, shadowWF sh → diskWF fs.entries → LocateSound fs →
    diffPaths sh fs.entries = [] →
    (N sh fs b).events = [] ∧ SameTable (N sh fs b).shadow sh

def OwnWriteSilent (N : Normaliser) : Prop :=
  ∀ sh fs p m, shadowWF sh → diskWF fs.entries → LocateSound fs → wanted p →
    agreeExcept sh fs.entries p →
    find fs.entries p = some m → links fs.entries m.ino = [p] →
    (N (recordOwn sh p m) fs ⟨[p], []⟩).events = [] ∧
    SameTable (N (recordOwn sh p m) fs ⟨[p], []⟩).shadow (recordOwn sh p m)

def OwnWriteThenExternal (N : Normaliser) : Prop :=
  ∀ sh fs p m m', shadowWF sh → diskWF fs.entries → LocateSound fs → wanted p →
    agreeExcept sh fs.entries p →
    find fs.entries p = some m → links fs.entries m.ino = [p] → m.kind = .file →
    m'.ino = m.ino → m'.kind = .file → (m'.stamp ≠ m.stamp ∨ m'.cstamp ≠ m.cstamp) →
    (N (recordOwn sh p m) { fs with entries := setEntry fs.entries p m' } ⟨[p], []⟩).events
      = [Event.changed p .file]

def EventsReplay (N : Normaliser) : Prop :=
  ∀ sh fs b, shadowWF sh → diskWF fs.entries → LocateSound fs →
    ∃ k, replay (kinds sh) (N sh fs b).events = some k ∧
      ∀ p, findK k p = (find (N sh fs b).shadow p).map (·.kind)

def SplitRenameLocated (N : Normaliser) : Prop :=
  ∀ sh fs p q m, shadowWF sh → diskWF fs.entries → LocateSound fs → LocateComplete fs →
    inodeKinds sh fs.entries →
    wanted p → wanted q → p ≠ q →
    find sh p = some m → inoAt fs.entries q = some m.ino → inoAt fs.entries p ≠ some m.ino →
    links sh m.ino = [p] → links fs.entries m.ino = [q] → find sh q = none →
    ∃ c, Event.renamed p q m.kind c ∈ (N sh fs ⟨[p], []⟩).events

def VanishedWithoutLocateIsRemoved (N : Normaliser) : Prop :=
  ∀ sh fs b p m, shadowWF sh → diskWF fs.entries → fs.locate = none →
    Covered fs b p → wanted p → find sh p = some m → find fs.entries p = none →
    links sh m.ino = [p] →
    (∀ x, inoAt fs.entries x = some m.ino → x ∉ scope correct sh fs b) →
    Event.removed p m.kind ∈ (N sh fs b).events

end StrataWatch
