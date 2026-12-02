import StrataParse

open StrataParse

def nums (words : List String) : Option (List Nat) :=
  words.mapM String.toNat?

def spans : List Nat → Option (List Span)
  | [] => some []
  | a :: b :: rest => (spans rest).map (⟨a, b⟩ :: ·)
  | _ => none

def blks : Nat → List Nat → Option (List Blk × List Nat)
  | 0, rest => some ([], rest)
  | n + 1, s :: t :: d :: rest => do
    let (bs, rest) ← blks n rest
    pure (⟨s, t, d == 1⟩ :: bs, rest)
  | _, _ => none

def showSpans (ss : List Span) : String :=
  String.intercalate " " (ss.map fun s => s!"{s.start} {s.stop}")

def showBlks (bs : List Blk) : String :=
  String.intercalate " " (bs.map fun b => s!"{b.start} {b.stop} {if b.defs then 1 else 0}")

def runDocument (args : List Nat) : Option String := do
  let len :: rest := args | none
  let blocks ← spans rest
  pure ("gaps " ++ showSpans (gaps len blocks))

def runSplice (args : List Nat) : Option String := do
  let bodyStart :: start :: oldEnd :: newEnd :: n :: rest := args | none
  let (old, rest) ← blks n rest
  let m :: rest := rest | none
  let (fresh, rest) ← blks m rest
  if !rest.isEmpty then none
  let e : Edit := ⟨start, oldEnd, newEnd⟩
  pure (s!"restart {restartOf old bodyStart e} keep {keepOf old e} blocks " ++
    showBlks (reparseBody old e fresh))


namespace Replay

open StrataParse.Restart

abbrev P := StateT (List Nat) Option

def nat : P Nat := do
  match ← get with
  | x :: xs => set xs; pure x
  | [] => failure

def many {α : Type} (p : P α) : Nat → P (List α)
  | 0 => pure []
  | n + 1 => do
    let x ← p
    let xs ← many p n
    pure (x :: xs)

def counted {α : Type} (p : P α) : P (List α) := do
  many p (← nat)

def maskKey : P (List Nat) := do
  let n ← nat
  let ms ← many (many nat 4) n
  pure (n :: ms.flatten)

def frontierKey : P (List Nat) := many nat 5

def viewKey : P (List Nat) := do
  let m ← maskKey
  let f ← frontierKey
  let e ← nat
  pure (m ++ f ++ [e])

def kind (code a b : Nat) : Kind :=
  if code = 0 then .para else if code = 1 then .html a (b == 1) else .other

def leaf : P Leaf := do
  let s ← nat
  let c ← nat
  let a ← nat
  let b ← nat
  pure ⟨s, kind c a b⟩

def root : P Root := do
  let s ← nat
  let e ← nat
  let c ← nat
  let a ← nat
  let b ← nat
  pure ⟨s, e, 0, if c = 3 then none else some (kind c a b)⟩

def view : P View := do
  let ls ← counted leaf
  let rs ← counted root
  let fed ← nat
  pure ⟨ls, rs, fed⟩

def frontier (ks : List Nat) : Option Frontier :=
  match ks with
  | [at_, top, para, depth, sep] =>
    some ⟨at_, top == 1, depth, sep, para == 1⟩
  | _ => none

def restartValue : P (Option Frontier) := do
  if (← nat) = 0 then pure none
  else
    let ks ← frontierKey
    pure (frontier ks)

def insertSorted (e : Nat × Mask) : List (Nat × Mask) → List (Nat × Mask)
  | [] => [e]
  | x :: xs => if e.1 ≤ x.1 then e :: x :: xs else x :: insertSorted e xs

def marksKey (m : Marks) : List Nat :=
  let sorted := m.masks.foldl (fun acc e => insertSorted e acc) []
  sorted.length :: (sorted.map fun e =>
    [e.1, if e.2.close.isSome then 1 else 0, e.2.close.getD 0, e.2.stop]).flatten

def frontierOf (f : Frontier) : List Nat :=
  [f.at_, if f.topLevel then 1 else 0, if f.paraOpen then 1 else 0, f.depth, f.lastSep]

def lookup {α : Type} (k : List Nat) (tape : List (List Nat × α)) : Option α :=
  (tape.find? (·.1 == k)).map (·.2)

def missing : View := ⟨[], [], 1000000000000⟩

def lineStartIn (starts : List Nat) (p : Nat) : Nat :=
  starts.foldl (fun acc s => if s ≤ p then s else acc) 0

def holesIn (t : Text) (blanks : List Nat) (src dst : Nat) : List Restart.Blk :=
  let rec go (fuel l : Nat) (run : Option Nat) (out : List Restart.Blk) : List Restart.Blk :=
    match fuel with
    | 0 => out
    | fuel + 1 =>
      if dst ≤ l then
        match run with
        | some s => out ++ [.defs s l]
        | none => out
      else
        let nxt := min (t.nls l) dst
        if blanks.contains l then
          match run with
          | some s => go fuel nxt none (out ++ [.defs s l])
          | none => go fuel nxt none out
        else go fuel nxt (some (run.getD l)) out
  go (dst - src + 1) src none []

def showBlk : Restart.Blk → String
  | .root s e _ => s!"{s} {e} 0"
  | .defs s e => s!"{s} {e} 1"
  | .unrendered s e => s!"{s} {e} 2"

def replay : P String := do
  let len ← nat
  let window ← nat
  let starts ← counted nat
  let blanks ← counted nat
  let skips ← counted (many nat 2)
  let opens ← counted (many nat 4)
  let views ← counted (do let k ← viewKey; let v ← view; pure (k, v))
  let restarts ← counted (do let k ← viewKey; let i ← nat; let v ← restartValue; pure (k ++ [i], v))
  let verifies ← counted (do
    let k ← viewKey
    let sites ← counted nat
    let ok ← nat
    let fed ← nat
    pure (k ++ sites.length :: sites, (ok == 1, fed)))
  let t : Text := {
    len := len
    nls := fun p => (starts.find? (fun s => p < s)).getD len
    lineStart := lineStartIn starts
    blank := fun prev _ => blanks.contains prev
    skip := fun p => match skips.find? (fun e => e.head? == some p) with
      | some [_, q] => q
      | _ => p
    opening := fun p => match opens.find? (fun e => e.head? == some p) with
      | some [_, c, close, stop] => some ⟨if c = 1 then some close else none, stop⟩
      | _ => none }
  let h : Holes := ⟨holesIn t blanks⟩
  let o : Oracle := {
    parse := fun m f e => (lookup (marksKey m ++ frontierOf f ++ [e]) views).getD missing
    restart := fun m f e i => (lookup (marksKey m ++ frontierOf f ++ [e, i]) restarts).getD none
    verify := fun m pos e sites =>
      (lookup (marksKey m ++ frontierOf (Frontier.start pos) ++ [e] ++ sites.length :: sites) verifies).getD
        (false, 1000000000000) }
  match run t h o 20000 ⟨0, window, emptyMarks, 0, [], 0, 0⟩ with
  | none => pure "FUEL"
  | some x =>
    pure (s!"out {x.out.length}" ++ String.join (x.out.map fun b => " " ++ showBlk b) ++
      s!" fed {x.fed} fallbacks {x.fallbacks}")

end Replay

def runReplay (args : List Nat) : Option String :=
  match Replay.replay.run args with
  | some (answer, []) => some answer
  | _ => none

def answer (line : String) : String :=
  match line.trimAscii.toString.splitOn " " |>.filter (· ≠ "") with
  | "D" :: rest => ((nums rest).bind runDocument).getD "ERR"
  | "S" :: rest => ((nums rest).bind runSplice).getD "ERR"
  | "R" :: rest => ((nums rest).bind runReplay).getD "ERR"
  | _ => "ERR"

partial def loop (stdin : IO.FS.Stream) (stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return
  stdout.putStrLn (answer line)
  stdout.flush
  loop stdin stdout

def main : IO Unit := do
  loop (← IO.getStdin) (← IO.getStdout)
