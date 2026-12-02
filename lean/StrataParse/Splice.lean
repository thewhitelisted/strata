import StrataParse.Fold

namespace StrataParse

structure Rel where
  start : Int
  stop : Int
  deriving DecidableEq, Repr

structure Blk where
  start : Int
  stop : Int
  deriving DecidableEq, Repr

def Blk.shift (d : Int) (b : Blk) : Blk := ⟨b.start + d, b.stop + d⟩

def placeLine (o : Int) (bs : List Rel) : List Blk :=
  bs.map fun b => ⟨o + b.start, o + b.stop⟩

def place : List Int → List (List Rel) → List Blk
  | o :: os, t :: ts => placeLine o t ++ place os ts
  | _, _ => []

def total {α : Type} (len : α → Nat) (xs : List α) : Int := ((xs.map len).sum : Nat)

def offsets {α : Type} (len : α → Nat) : Int → List α → List Int
  | _, [] => []
  | o, l :: ls => o :: offsets len (o + len l) ls

def spliceBlocks (old : List Blk) (keep : Nat) (fresh : List Blk) (resume : Option Nat)
    (d : Int) : List Blk :=
  old.take keep ++ fresh ++ (match resume with
    | some i => (old.drop i).map (Blk.shift d)
    | none => [])

section Placement

variable {α : Type}

theorem offsets_length (len : α → Nat) :
    ∀ (o : Int) (xs : List α), (offsets len o xs).length = xs.length := by
  intro o xs
  induction xs generalizing o with
  | nil => simp [offsets]
  | cons x xs ih => simp [offsets, ih]

theorem offsets_shift (len : α → Nat) (d : Int) :
    ∀ (o : Int) (xs : List α), offsets len (o + d) xs = (offsets len o xs).map (· + d) := by
  intro o xs
  induction xs generalizing o with
  | nil => simp [offsets]
  | cons x xs ih =>
    simp only [offsets, List.map_cons]
    rw [show o + d + (len x : Int) = (o + len x) + d by omega, ih]

theorem offsets_drop (len : α → Nat) :
    ∀ (n : Nat) (o : Int) (xs : List α),
      (offsets len o xs).drop n = offsets len (o + total len (xs.take n)) (xs.drop n) := by
  intro n
  induction n with
  | zero => intro o xs; simp [total]
  | succ n ih =>
    intro o xs
    cases xs with
    | nil => simp [offsets]
    | cons x xs =>
      simp only [offsets, List.drop_succ_cons, List.take_succ_cons, ih]
      congr 1
      simp [total]
      omega

theorem offsets_take (len : α → Nat) :
    ∀ (n : Nat) (o : Int) (xs : List α), (offsets len o xs).take n = offsets len o (xs.take n) := by
  intro n
  induction n with
  | zero => intro o xs; simp [offsets]
  | succ n ih =>
    intro o xs
    cases xs with
    | nil => simp [offsets]
    | cons x xs => simp [offsets, ih]

theorem place_append :
    ∀ (os₁ os₂ : List Int) (t₁ t₂ : List (List Rel)), os₁.length = t₁.length →
      place (os₁ ++ os₂) (t₁ ++ t₂) = place os₁ t₁ ++ place os₂ t₂ := by
  intro os₁
  induction os₁ with
  | nil =>
    intro os₂ t₁ t₂ h
    cases t₁ with
    | nil => simp [place]
    | cons _ _ => simp at h
  | cons o os ih =>
    intro os₂ t₁ t₂ h
    cases t₁ with
    | nil => simp at h
    | cons t ts =>
      simp only [List.cons_append, place, List.append_assoc]
      rw [ih os₂ ts t₂ (by simpa using h)]

theorem place_take :
    ∀ (os : List Int) (t : List (List Rel)), place (os.take t.length) t = place os t := by
  intro os
  induction os with
  | nil => intro t; simp [place]
  | cons o os ih =>
    intro t
    cases t with
    | nil => simp [place]
    | cons x xs => simp [place, ih]

theorem place_nil_right : ∀ (os : List Int), place os [] = [] := by
  intro os
  cases os <;> rfl

theorem place_shift (d : Int) :
    ∀ (os : List Int) (t : List (List Rel)),
      place (os.map (· + d)) t = (place os t).map (Blk.shift d) := by
  intro os
  induction os with
  | nil => intro t; simp [place]
  | cons o os ih =>
    intro t
    cases t with
    | nil => simp [place]
    | cons x xs =>
      simp only [List.map_cons, place, List.map_append, ih]
      congr 1
      simp only [placeLine, List.map_map]
      apply List.map_congr_left
      intro b _
      simp only [Function.comp, Blk.shift, Blk.mk.injEq]
      omega

end Placement

section Bytes

variable {σ α : Type}

def deltaOf (len : α → Nat) (e : LineEdit α) : Int := total len e.newMid - total len e.oldMid

theorem total_append (len : α → Nat) (xs ys : List α) :
    total len (xs ++ ys) = total len xs + total len ys := by
  simp [total]

theorem suffix_offsets (len : α → Nat) (e : LineEdit α) (j : Nat) (h : e.endLine ≤ j) :
    (offsets len 0 e.new).drop j =
      ((offsets len 0 e.old).drop (e.toOld j)).map (· + deltaOf len e) := by
  rw [offsets_drop, offsets_drop, ← new_drop_eq_old_drop e j h, ← offsets_shift]
  congr 1
  obtain ⟨k, rfl⟩ : ∃ k, j = (e.keep ++ e.newMid).length + k :=
    ⟨j - (e.keep ++ e.newMid).length, by simp [LineEdit.endLine] at h ⊢; omega⟩
  have ho : e.toOld ((e.keep ++ e.newMid).length + k) = (e.keep ++ e.oldMid).length + k := by
    simp [LineEdit.toOld]; omega
  rw [ho, LineEdit.new, LineEdit.old, take_length_add, take_length_add]
  simp only [total_append, deltaOf]
  omega

def spliceBytes [DecidableEq σ] (len : α → Nat) (step : σ → α → σ × List Rel) (init : σ)
    (e : LineEdit α) (mayStop : Nat → σ → Bool) (r : Nat) : List Blk :=
  match (states step init e.old)[r]? with
  | some s =>
    let fresh := resume step e (states step init e.old) mayStop r s (e.new.drop r)
    place ((offsets len 0 e.old).take r) ((trace step init e.old).take r) ++
      place ((offsets len 0 e.new).drop r) fresh.1 ++
      (match fresh.2 with
        | some j => (place ((offsets len 0 e.old).drop (e.toOld j))
            ((trace step init e.old).drop (e.toOld j))).map (Blk.shift (deltaOf len e))
        | none => [])
  | none => place (offsets len 0 e.new) (trace step init e.new)

theorem splice_eq_parse [DecidableEq σ] (len : α → Nat) (step : σ → α → σ × List Rel) (init : σ)
    (e : LineEdit α) (mayStop : Nat → σ → Bool) (r : Nat) (hr : r ≤ e.keep.length) :
    spliceBytes len step init e mayStop r = place (offsets len 0 e.new) (trace step init e.new) := by
  have hold : r ≤ e.old.length := by simp [LineEdit.old]; omega
  have hnew : r ≤ e.new.length := by simp [LineEdit.new]; omega
  have htake : e.new.take r = e.old.take r := by
    simp only [LineEdit.new, LineEdit.old, List.append_assoc]
    rw [List.take_append_of_le_length hr, List.take_append_of_le_length hr]
  have hparse := reparse_eq_parse step init e mayStop r hr
  have hcorrect := resume_correct step init e mayStop (e.new.drop r) r
    (after step init (e.old.take r)) rfl
  simp only [reparseTrace] at hparse
  simp only [spliceBytes]
  rw [states_get step r init e.old hold] at hparse ⊢
  simp only at hparse hcorrect ⊢
  generalize resume step e (states step init e.old) mayStop r (after step init (e.old.take r))
    (e.new.drop r) = res at hparse hcorrect ⊢
  obtain ⟨F, stop⟩ := res
  obtain ⟨_, hstop⟩ := hcorrect
  simp only at hparse hstop ⊢
  rw [← hparse]
  have hsplit : offsets len 0 e.new =
      (offsets len 0 e.new).take r ++ (offsets len 0 e.new).drop r := (List.take_append_drop _ _).symm
  have hlen : ((offsets len 0 e.new).take r).length = ((trace step init e.old).take r).length := by
    simp [offsets_length, trace_length]; omega
  conv => rhs; rw [hsplit, List.append_assoc, place_append _ _ _ _ hlen]
  rw [offsets_take, offsets_take, htake, List.append_assoc]
  congr 1
  cases stop with
  | none => simp [oldSuffix]
  | some j =>
    obtain ⟨hj, hjF, hjn⟩ := hstop j rfl
    simp only [oldSuffix]
    have hdrop : (offsets len 0 e.new).drop r =
        ((offsets len 0 e.new).drop r).take F.length ++ (offsets len 0 e.new).drop j := by
      have hdd : List.drop (r + F.length) (offsets len 0 e.new) =
          List.drop F.length (List.drop r (offsets len 0 e.new)) := by
        simp [List.drop_drop]
      rw [hjF, hdd]
      exact (List.take_append_drop _ _).symm
    have hFlen : (((offsets len 0 e.new).drop r).take F.length).length = F.length := by
      simp [offsets_length]; omega
    conv => rhs; rw [hdrop, place_append _ _ _ _ hFlen, place_take, suffix_offsets len e j hj,
      place_shift]

end Bytes

end StrataParse
