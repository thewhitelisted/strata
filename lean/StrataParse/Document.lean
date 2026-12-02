namespace StrataParse

structure Span where
  start : Nat
  stop : Nat
  deriving DecidableEq, Repr

def gapsFrom (len : Nat) : Nat → List Span → List Span
  | pos, [] => if pos < len then [⟨pos, len⟩] else []
  | pos, b :: bs => (if pos < b.start then [⟨pos, b.start⟩] else []) ++ gapsFrom len b.stop bs

def gaps (len : Nat) (blocks : List Span) : List Span :=
  gapsFrom len 0 blocks

def tilesFrom (len : Nat) : Nat → List Span → List Span
  | pos, [] => if pos < len then [⟨pos, len⟩] else []
  | pos, b :: bs => (if pos < b.start then [⟨pos, b.start⟩] else []) ++ b :: tilesFrom len b.stop bs

def tiles (len : Nat) (blocks : List Span) : List Span :=
  tilesFrom len 0 blocks

def Ordered (len : Nat) : Nat → List Span → Prop
  | pos, [] => pos ≤ len
  | pos, b :: bs => pos ≤ b.start ∧ b.start < b.stop ∧ Ordered len b.stop bs

def Covers : Nat → Nat → List Span → Prop
  | a, b, [] => a = b
  | a, b, s :: rest => s.start = a ∧ s.start < s.stop ∧ Covers s.stop b rest

inductive Interleave : List Span → List Span → List Span → Prop
  | nil : Interleave [] [] []
  | block {b : Span} {bs gs ts : List Span} :
      Interleave bs gs ts → Interleave (b :: bs) gs (b :: ts)
  | gap {g : Span} {bs gs ts : List Span} :
      Interleave bs gs ts → Interleave bs (g :: gs) (g :: ts)

theorem tilesFrom_covers (len : Nat) :
    ∀ (pos : Nat) (blocks : List Span), Ordered len pos blocks →
      Covers pos len (tilesFrom len pos blocks) := by
  intro pos blocks
  induction blocks generalizing pos with
  | nil =>
    intro h
    simp only [Ordered] at h
    simp only [tilesFrom]
    split
    · next hlt => exact ⟨rfl, hlt, rfl⟩
    · next hge => show pos = len; omega
  | cons b bs ih =>
    intro h
    simp only [Ordered] at h
    obtain ⟨h1, h2, h3⟩ := h
    simp only [tilesFrom]
    split
    · next hlt => exact ⟨rfl, hlt, rfl, h2, ih b.stop h3⟩
    · next hge => exact ⟨by omega, h2, ih b.stop h3⟩

theorem tilesFrom_interleaves (len : Nat) :
    ∀ (pos : Nat) (blocks : List Span),
      Interleave blocks (gapsFrom len pos blocks) (tilesFrom len pos blocks) := by
  intro pos blocks
  induction blocks generalizing pos with
  | nil =>
    simp only [gapsFrom, tilesFrom]
    split
    · exact Interleave.gap Interleave.nil
    · exact Interleave.nil
  | cons b bs ih =>
    simp only [gapsFrom, tilesFrom]
    split
    · exact Interleave.gap (Interleave.block (ih b.stop))
    · exact Interleave.block (ih b.stop)

theorem document_partitions (len : Nat) (blocks : List Span) (h : Ordered len 0 blocks) :
    Covers 0 len (tiles len blocks) ∧ Interleave blocks (gaps len blocks) (tiles len blocks) :=
  ⟨tilesFrom_covers len 0 blocks h, tilesFrom_interleaves len 0 blocks⟩

end StrataParse
