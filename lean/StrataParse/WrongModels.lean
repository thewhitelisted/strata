import StrataParse.Document
import StrataParse.Splice

namespace StrataParse

noncomputable instance (a b : Nat) (l : List Span) : Decidable (Covers a b l) := by
  induction l generalizing a with
  | nil => exact inferInstanceAs (Decidable (a = b))
  | cons s rest ih =>
    have := ih s.stop
    exact inferInstanceAs (Decidable (_ ∧ _ ∧ _))

noncomputable instance (len pos : Nat) (l : List Span) : Decidable (Ordered len pos l) := by
  induction l generalizing pos with
  | nil => exact inferInstanceAs (Decidable (pos ≤ len))
  | cons s rest ih =>
    have := ih s.stop
    exact inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def tilesEmptyGaps (len : Nat) : Nat → List Span → List Span
  | pos, [] => if pos ≤ len then [⟨pos, len⟩] else []
  | pos, b :: bs => (if pos ≤ b.start then [⟨pos, b.start⟩] else []) ++ b :: tilesEmptyGaps len b.stop bs

def tilesNoTail (len : Nat) : Nat → List Span → List Span
  | _, [] => []
  | pos, b :: bs => (if pos < b.start then [⟨pos, b.start⟩] else []) ++ b :: tilesNoTail len b.stop bs

def tilesFromStart (len : Nat) : Nat → List Span → List Span
  | pos, [] => if pos < len then [⟨pos, len⟩] else []
  | pos, b :: bs => (if pos < b.start then [⟨pos, b.start⟩] else []) ++ b :: tilesFromStart len b.start bs

theorem wrong_empty_gaps_fail_partition :
    ¬ ∀ len blocks, Ordered len 0 blocks → Covers 0 len (tilesEmptyGaps len 0 blocks) := by
  intro h
  have := h 1 [⟨0, 1⟩] (by decide)
  revert this
  decide

theorem wrong_missing_tail_fails_partition :
    ¬ ∀ len blocks, Ordered len 0 blocks → Covers 0 len (tilesNoTail len 0 blocks) := by
  intro h
  have := h 2 [⟨0, 1⟩] (by decide)
  revert this
  decide

theorem wrong_gap_from_block_start_fails_partition :
    ¬ ∀ len blocks, Ordered len 0 blocks → Covers 0 len (tilesFromStart len 0 blocks) := by
  intro h
  have := h 3 [⟨0, 1⟩, ⟨2, 3⟩] (by decide)
  revert this
  decide

instance (bs : List Blk) (k : Nat) : Decidable (IsRestart bs k) :=
  inferInstanceAs (Decidable (_ ∨ _))

def lookup (table : List (Nat × List Blk)) (p : Nat) : List Blk :=
  ((table.find? (·.1 == p)).map (·.2)).getD []

def tableP (e : Edit) (oldTable newTable : List (Nat × List Blk)) : Bool → Nat → List Blk
  | false, p => lookup oldTable p
  | true, p =>
    if e.newEnd ≤ p then (lookup oldTable (oldStart e p)).map (·.shift e) else lookup newTable p

def FiniteLaws (P : Bool → Nat → List Blk) (bodyStart : Nat) (e : Edit) : Prop :=
  (∀ k, k < (P false bodyStart).length → k + 1 < (P false bodyStart).length →
    startAt (P false bodyStart) (k + 1) ≤ e.start → IsRestart (P false bodyStart) k →
    P true bodyStart = (P false bodyStart).take k ++ P true (startAt (P false bodyStart) k)) ∧
  (∀ m, m < (P true bodyStart).length → IsRestart (P true bodyStart) m →
    P true (startAt (P true bodyStart) m) = (P true bodyStart).drop m) ∧
  (∀ j, j < (P false bodyStart).length → IsRestart (P false bodyStart) j →
    P false (startAt (P false bodyStart) j) = (P false bodyStart).drop j)

instance (P : Bool → Nat → List Blk) (bodyStart : Nat) (e : Edit) :
    Decidable (FiniteLaws P bodyStart e) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem tableP_laws (e : Edit) (oldTable newTable : List (Nat × List Blk)) (bodyStart : Nat)
    (h : FiniteLaws (tableP e oldTable newTable) bodyStart e) :
    Laws (tableP e oldTable newTable) false true bodyStart e :=
  ⟨fun k hk => h.1 k (by omega) hk,
   fun m hm => h.2.1 m hm,
   fun j hj => h.2.2 j hj,
   fun p hp => by simp [tableP, hp]⟩

structure Variant where
  lookBack : Nat
  newSideCheck : Bool
  oldSideCheck : Bool
  fromEditStart : Bool
  shiftBlocks : Bool

def keepVariant (v : Variant) (old : List Blk) (e : Edit) : Nat :=
  walkBack old (containing old e.start - v.lookBack)

def restartVariant (v : Variant) (old : List Blk) (bodyStart : Nat) (e : Edit) : Nat :=
  if 2 ≤ containing old e.start then startAt old (keepVariant v old e) else bodyStart

def resyncVariant (v : Variant) (old : List Blk) (e : Edit) (acc : List Blk) (b : Blk) :
    Option Nat :=
  if (if v.fromEditStart then e.start else e.newEnd) ≤ b.start ∧
      (v.newSideCheck = true → followsDefs acc.getLast? b.start = false) then
    match findStart old (oldStart e b.start) with
    | some r =>
      if v.oldSideCheck = true → followsDefs (previous old r) (oldStart e b.start) = false then
        some r
      else none
    | none => none
  else none

def spliceVariant (v : Variant) (old : List Blk) (e : Edit) : List Blk → List Blk → List Blk
  | acc, [] => acc
  | acc, b :: bs =>
    match resyncVariant v old e acc b with
    | some r => acc ++ (old.drop r).map (fun x => if v.shiftBlocks then x.shift e else x)
    | none => spliceVariant v old e (acc ++ [b]) bs

def reparseVariant (v : Variant) (old : List Blk) (bodyStart : Nat) (e : Edit)
    (parseNew : Nat → List Blk) : List Blk :=
  spliceVariant v old e (old.take (keepVariant v old e))
    (parseNew (restartVariant v old bodyStart e))

def SpliceClaim (v : Variant) : Prop :=
  ∀ (T : Type) (P : T → Nat → List Blk) (old new : T) (bodyStart : Nat) (e : Edit),
    Laws P old new bodyStart e →
      reparseVariant v (P old bodyStart) bodyStart e (P new) = P new bodyStart

def blk (s t : Nat) (d : Bool := false) : Blk := ⟨s, t, d⟩

def restartOneBlockBack : Variant := ⟨1, true, true, false, true⟩

theorem wrong_restart_one_block_back_fails : ¬ SpliceClaim restartOneBlockBack := by
  intro h
  let e : Edit := ⟨4, 5, 5⟩
  let oldTable := [(0, [blk 0 2, blk 2 4, blk 4 6]), (2, [blk 2 4, blk 4 6]), (4, [blk 4 6])]
  let newTable := [(0, [blk 0 2, blk 2 6]), (2, [blk 2 6]), (4, [blk 4 6])]
  have := h Bool (tableP e oldTable newTable) false true 0 e
    (tableP_laws e oldTable newTable 0 (by decide))
  revert this
  decide

def noNewSideCheck : Variant := ⟨2, false, true, false, true⟩

theorem wrong_no_new_side_definition_check_fails : ¬ SpliceClaim noNewSideCheck := by
  intro h
  let e : Edit := ⟨0, 1, 1⟩
  let oldTable := [(0, [blk 0 2, blk 2 4, blk 4 6]), (2, [blk 2 4, blk 4 6]), (4, [blk 4 6])]
  let newTable := [(0, [blk 0 2 true, blk 2 6])]
  have := h Bool (tableP e oldTable newTable) false true 0 e
    (tableP_laws e oldTable newTable 0 (by decide))
  revert this
  decide

def noOldSideCheck : Variant := ⟨2, true, false, false, true⟩

theorem wrong_no_old_side_definition_check_fails : ¬ SpliceClaim noOldSideCheck := by
  intro h
  let e : Edit := ⟨0, 1, 1⟩
  let oldTable := [(0, [blk 0 2 true, blk 2 6]), (2, [blk 2 4, blk 4 6]), (4, [blk 4 6])]
  let newTable := [(0, [blk 0 2, blk 2 4, blk 4 6])]
  have := h Bool (tableP e oldTable newTable) false true 0 e
    (tableP_laws e oldTable newTable 0 (by decide))
  revert this
  decide

def noShift : Variant := ⟨2, true, true, false, false⟩

theorem wrong_unshifted_suffix_fails : ¬ SpliceClaim noShift := by
  intro h
  let e : Edit := ⟨0, 0, 1⟩
  let oldTable := [(0, [blk 0 2, blk 3 5]), (3, [blk 3 5])]
  let newTable := [(0, [blk 0 3, blk 4 6])]
  have := h Bool (tableP e oldTable newTable) false true 0 e
    (tableP_laws e oldTable newTable 0 (by decide))
  revert this
  decide

def resyncInsideEdit : Variant := ⟨2, true, true, true, true⟩

theorem wrong_resync_inside_the_edit_fails : ¬ SpliceClaim resyncInsideEdit := by
  intro h
  let e : Edit := ⟨1, 2, 2⟩
  let oldTable := [(0, [blk 0 1, blk 1 2, blk 2 4]), (1, [blk 1 2, blk 2 4]), (2, [blk 2 4])]
  let newTable := [(0, [blk 0 1, blk 1 4]), (1, [blk 1 4])]
  have := h Bool (tableP e oldTable newTable) false true 0 e
    (tableP_laws e oldTable newTable 0 (by decide))
  revert this
  decide

def faithful : Variant := ⟨2, true, true, false, true⟩

theorem faithful_variant_is_the_model (old : List Blk) (bodyStart : Nat) (e : Edit)
    (parseNew : Nat → List Blk) :
    reparseVariant faithful old bodyStart e parseNew =
      reparseBody old e (parseNew (restartOf old bodyStart e)) := by
  have hs : ∀ acc rest, spliceVariant faithful old e acc rest = splice old e acc rest := by
    intro acc rest
    induction rest generalizing acc with
    | nil => rfl
    | cons b bs ih =>
      simp only [spliceVariant, splice]
      have : resyncVariant faithful old e acc b = resync old e acc b := by
        unfold resyncVariant resync
        by_cases hc : e.newEnd ≤ b.start ∧ followsDefs acc.getLast? b.start = false
        · simp only [faithful, Bool.false_eq_true, ite_false, true_implies, hc, and_self,
            ite_true]
          cases findStart old (oldStart e b.start) with
          | none => rfl
          | some r =>
            by_cases hp : followsDefs (previous old r) (oldStart e b.start) = false
            · simp only [hp, ite_true]
            · simp only [hp]
        · simp only [faithful, Bool.false_eq_true, ite_false, true_implies, hc]
      rw [this]
      cases resync old e acc b with
      | none => exact ih _
      | some r => simp [faithful]
  simp only [reparseVariant, reparseBody, restartVariant, restartOf, keepVariant, keepOf, hs]
  rfl

end StrataParse
