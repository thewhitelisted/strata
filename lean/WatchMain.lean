import StrataWatch.Model

open StrataWatch

def parsePath (s : String) : Option Path :=
  if s = "." then some [] else (s.splitOn "/").mapM String.toNat?

def showPath (p : Path) : String :=
  if p.isEmpty then "." else String.intercalate "/" (p.map toString)

def parseKind : String → Option Kind
  | "f" => some .file
  | "d" => some .dir
  | "s" => some .symlink
  | _ => none

def showKind : Kind → String
  | .file => "f"
  | .dir => "d"
  | .symlink => "s"

def parseList {α : Type} (f : String → Option α) (s : String) : Option (List α) :=
  if s = "-" then some [] else (s.splitOn ",").mapM f

def parseEntry (s : String) : Option (Path × Meta) := do
  let [p, i, k, st, ct] := s.splitOn ":" | none
  pure (← parsePath p, ⟨← i.toNat?, ← parseKind k, ← st.toNat?, ← ct.toNat?⟩)

def parseLocated (s : String) : Option (Nat × Path) := do
  let [i, p] := s.splitOn ">" | none
  pure (← i.toNat?, ← parsePath p)

def parseLocate (s : String) : Option (Option (Nat → Option Path)) :=
  if s = "off" then some none
  else (parseList parseLocated s).map (fun tbl => some (fun i => (tbl.find? (·.1 == i)).map (·.2)))

def parseFold (s : String) : Option (Nat → Nat) :=
  (parseList parsePair s).map (fun tbl n => ((tbl.find? (·.1 == n)).map (·.2)).getD n)
where
  parsePair (s : String) : Option (Nat × Nat) := do
    let [i, j] := s.splitOn ">" | none
    pure (← i.toNat?, ← j.toNat?)

def showEntry (e : Path × Meta) : String :=
  showPath e.1 ++ ":" ++ toString e.2.ino ++ ":" ++ showKind e.2.kind ++ ":" ++
    toString e.2.stamp ++ ":" ++ toString e.2.cstamp

def showEvent : Event → String
  | .removed p k => "removed " ++ showPath p ++ " " ++ showKind k
  | .renamed p q k c => "renamed " ++ showPath p ++ " " ++ showPath q ++ " " ++ showKind k ++
      (if c then " 1" else " 0")
  | .created p k => "created " ++ showPath p ++ " " ++ showKind k
  | .changed p k => "changed " ++ showPath p ++ " " ++ showKind k

def showList {α : Type} (f : α → String) (l : List α) : String :=
  if l.isEmpty then "-" else String.intercalate "," (l.map f)

def variants : List (String × Variant) :=
  [("dirRule", { dirRule := false }), ("siblings", { siblings := false }),
   ("ancestors", { ancestors := false }), ("rescanSeeds", { rescanSeeds := false }),
   ("useLocate", { useLocate := false }), ("detectRenames", { detectRenames := false }),
   ("goneNeedsVacate", { goneNeedsVacate := false }), ("acceptAll", { acceptance := .all }),
   ("acceptVacantOnly", { acceptance := .vacantOnly }), ("foldReplace", { foldReplace := false }),
   ("ctimeCounts", { ctimeCounts := false }), ("keepUnchangedQuiet", { keepUnchangedQuiet := false }),
   ("dropVanished", { dropVanished := false }), ("kindIdentity", { kindIdentity := false }),
   ("walkTouched", { walkTouched := false }), ("spellings", { spellings := false }),
   ("walkEvery", { walkEvery := true }), ("fileSiblingsOnly", { fileSiblingsOnly := true }),
   ("shadowSpellings", { shadowSpellings := false }), ("foldWalks", { foldWalks := false })]

def sorted (l : List String) : List String := l.mergeSort (fun a b => !(decide (b < a)))

def fingerprint (o : Out) : List String × List String :=
  (sorted (o.events.map showEvent), sorted (o.shadow.map showEntry))

def runLine (line : String) : Option String := do
  let [sh, d, loc, t, r, f] := line.splitOn " | " | none
  let sh ← parseList parseEntry sh
  let d ← parseList parseEntry d
  let loc ← parseLocate loc
  let t ← parseList parsePath t
  let r ← parseList parsePath r
  let f ← parseFold f
  let out := normalise sh ⟨d, loc, f⟩ ⟨t, r⟩
  let differing := variants.filter (fun v => fingerprint (normaliseWith v.2 sh ⟨d, loc, f⟩ ⟨t, r⟩) != fingerprint out)
  pure (showList showEvent out.events ++ " | " ++ showList showEntry out.shadow ++ " | " ++
    showList id (differing.map (·.1)))

partial def loop (stdin : IO.FS.Stream) (stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return
  let line := line.trimAsciiEnd.toString
  stdout.putStrLn ((runLine line).getD ("BAD " ++ line))
  loop stdin stdout

def main : IO Unit := do
  loop (← IO.getStdin) (← IO.getStdout)
