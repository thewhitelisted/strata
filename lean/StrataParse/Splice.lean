namespace StrataParse

structure Blk where
  start : Nat
  stop : Nat
  defs : Bool
  deriving DecidableEq, Repr

structure Edit where
  start : Nat
  oldEnd : Nat
  newEnd : Nat
  deriving DecidableEq, Repr

def followsDefs : Option Blk → Nat → Bool
  | some p, s => p.defs && p.stop == s
  | none, _ => false

def startAt (bs : List Blk) (k : Nat) : Nat :=
  (bs[k]?.map (·.start)).getD 0

def containing : List Blk → Nat → Nat
  | [], _ => 0
  | b :: bs, at_ => if b.start ≤ at_ then containing bs at_ + 1 else 0

def walkBack (old : List Blk) : Nat → Nat
  | 0 => 0
  | k + 1 => if followsDefs old[k]? (startAt old (k + 1)) then walkBack old k else k + 1

def keepOf (old : List Blk) (e : Edit) : Nat :=
  walkBack old (containing old e.start - 2)

def restartOf (old : List Blk) (bodyStart : Nat) (e : Edit) : Nat :=
  if 2 ≤ containing old e.start then startAt old (keepOf old e) else bodyStart

def Blk.shift (b : Blk) (e : Edit) : Blk :=
  ⟨b.start + e.newEnd - e.oldEnd, b.stop + e.newEnd - e.oldEnd, b.defs⟩

def findStart : List Blk → Nat → Option Nat
  | [], _ => none
  | b :: bs, s => if b.start = s then some 0 else (findStart bs s).map (· + 1)

def previous (old : List Blk) (r : Nat) : Option Blk :=
  if r = 0 then none else old[r - 1]?

def oldStart (e : Edit) (s : Nat) : Nat :=
  s - e.newEnd + e.oldEnd

def resync (old : List Blk) (e : Edit) (acc : List Blk) (b : Blk) : Option Nat :=
  if e.newEnd ≤ b.start ∧ followsDefs acc.getLast? b.start = false then
    match findStart old (oldStart e b.start) with
    | some r => if followsDefs (previous old r) (oldStart e b.start) = false then some r else none
    | none => none
  else none

def splice (old : List Blk) (e : Edit) : List Blk → List Blk → List Blk
  | acc, [] => acc
  | acc, b :: bs =>
    match resync old e acc b with
    | some r => acc ++ (old.drop r).map (·.shift e)
    | none => splice old e (acc ++ [b]) bs

def reparseBody (old : List Blk) (e : Edit) (fresh : List Blk) : List Blk :=
  splice old e (old.take (keepOf old e)) fresh

def IsRestart (bs : List Blk) (k : Nat) : Prop :=
  k = 0 ∨ followsDefs bs[k - 1]? (startAt bs k) = false

structure Laws {T : Type} (P : T → Nat → List Blk) (old new : T) (bodyStart : Nat) (e : Edit) :
    Prop where
  lookahead : ∀ k, k + 1 < (P old bodyStart).length →
    startAt (P old bodyStart) (k + 1) ≤ e.start → IsRestart (P old bodyStart) k →
    P new bodyStart = (P old bodyStart).take k ++ P new (startAt (P old bodyStart) k)
  restartNew : ∀ m, m < (P new bodyStart).length → IsRestart (P new bodyStart) m →
    P new (startAt (P new bodyStart) m) = (P new bodyStart).drop m
  restartOld : ∀ j, j < (P old bodyStart).length → IsRestart (P old bodyStart) j →
    P old (startAt (P old bodyStart) j) = (P old bodyStart).drop j
  suffix : ∀ p, e.newEnd ≤ p → P new p = (P old (oldStart e p)).map (·.shift e)

theorem walkBack_le (old : List Blk) : ∀ n, walkBack old n ≤ n := by
  intro n
  induction n with
  | zero => simp [walkBack]
  | succ k ih =>
    simp only [walkBack]
    split
    · omega
    · omega

theorem walkBack_restart (old : List Blk) : ∀ n, IsRestart old (walkBack old n) := by
  intro n
  induction n with
  | zero => exact Or.inl rfl
  | succ k ih =>
    simp only [walkBack]
    split
    · exact ih
    · next h =>
      refine Or.inr ?_
      simpa using h

theorem containing_spec : ∀ (old : List Blk) (at_ k : Nat), k < containing old at_ →
    k < old.length ∧ startAt old k ≤ at_ := by
  intro old
  induction old with
  | nil => intro at_ k h; simp [containing] at h
  | cons b bs ih =>
    intro at_ k h
    simp only [containing] at h
    split at h
    · next hb =>
      cases k with
      | zero => exact ⟨by simp, by simpa [startAt] using hb⟩
      | succ k =>
        have := ih at_ k (by omega)
        exact ⟨by simp; omega, by simpa [startAt] using this.2⟩
    · omega

theorem findStart_spec : ∀ (old : List Blk) (s r : Nat), findStart old s = some r →
    r < old.length ∧ startAt old r = s := by
  intro old
  induction old with
  | nil => intro s r h; simp [findStart] at h
  | cons b bs ih =>
    intro s r h
    simp only [findStart] at h
    split at h
    · next hb =>
      cases h
      exact ⟨by simp, by simpa [startAt] using hb⟩
    · cases hf : findStart bs s with
      | none => simp [hf] at h
      | some r' =>
        simp [hf] at h
        subst h
        have := ih s r' hf
        exact ⟨by simp; omega, by simpa [startAt] using this.2⟩

theorem getLast?_take (l : List Blk) (m : Nat) (h : m ≤ l.length) :
    (l.take m).getLast? = if m = 0 then none else l[m - 1]? := by
  rw [List.getLast?_eq_getElem?]
  split
  · next h0 => subst h0; simp
  · next h0 =>
    have hlen : (l.take m).length = m := by simp; omega
    rw [hlen, List.getElem?_take, ite_eq_left (by omega)]

theorem splice_correct {T : Type} (P : T → Nat → List Blk) (old new : T) (bodyStart : Nat)
    (e : Edit) (laws : Laws P old new bodyStart e) :
    ∀ (rest acc : List Blk) (m : Nat), m ≤ (P new bodyStart).length →
      acc = (P new bodyStart).take m → rest = (P new bodyStart).drop m →
      splice (P old bodyStart) e acc rest = P new bodyStart := by
  intro rest
  induction rest with
  | nil =>
    intro acc m _ hacc hrest
    have hlen : (P new bodyStart).length ≤ m := List.drop_eq_nil_iff.mp hrest.symm
    simp only [splice, hacc]
    exact List.take_of_length_le hlen
  | cons b bs ih =>
    intro acc m hm hacc hrest
    have hlt : m < (P new bodyStart).length := by
      cases Nat.lt_or_ge m (P new bodyStart).length with
      | inl h => exact h
      | inr h => rw [List.drop_of_length_le h] at hrest; cases hrest
    have hb : (P new bodyStart)[m]? = some b := by
      have := congrArg (fun l : List Blk => l[0]?) hrest
      simpa [List.getElem?_drop] using this.symm
    have hbs : bs = (P new bodyStart).drop (m + 1) := by
      have := congrArg List.tail hrest
      simpa [List.tail_drop] using this
    have hstart : startAt (P new bodyStart) m = b.start := by
      simp [startAt, hb]
    simp only [splice]
    cases hres : resync (P old bodyStart) e acc b with
    | none =>
      simp only
      apply ih (acc ++ [b]) (m + 1) (by omega) _ hbs
      rw [hacc, List.take_add_one, hb]
      rfl
    | some r =>
      simp only
      simp only [resync] at hres
      split at hres
      · next hcond =>
        obtain ⟨hnew, hfree⟩ := hcond
        cases hf : findStart (P old bodyStart) (oldStart e b.start) with
        | none => simp [hf] at hres
        | some r' =>
          simp only [hf] at hres
          split at hres
          · next hprev =>
            have hreq : r' = r := Option.some.inj hres
            subst hreq
            obtain ⟨hr, hrs⟩ := findStart_spec _ _ _ hf
            have hrestartNew : IsRestart (P new bodyStart) m := by
              by_cases h0 : m = 0
              · exact Or.inl h0
              · refine Or.inr ?_
                rw [hacc, getLast?_take _ _ hm] at hfree
                simp only [h0, ite_false] at hfree
                rw [hstart]
                exact hfree
            have hrestartOld : IsRestart (P old bodyStart) r' := by
              by_cases h0 : r' = 0
              · exact Or.inl h0
              · refine Or.inr ?_
                simp only [previous, h0, ite_false] at hprev
                rw [hrs]
                exact hprev
            have h1 := laws.restartNew m hlt hrestartNew
            have h2 := laws.restartOld r' hr hrestartOld
            have h3 := laws.suffix b.start hnew
            rw [hstart] at h1
            rw [hrs] at h2
            rw [h2] at h3
            rw [hacc, ← h3, h1]
            exact List.take_append_drop m (P new bodyStart)
          · simp at hres
      · simp at hres

theorem reparse_eq_full {T : Type} (P : T → Nat → List Blk) (old new : T) (bodyStart : Nat)
    (e : Edit) (laws : Laws P old new bodyStart e) :
    reparseBody (P old bodyStart) e (P new (restartOf (P old bodyStart) bodyStart e)) =
      P new bodyStart := by
  have key : (P old bodyStart).take (keepOf (P old bodyStart) e) =
        (P new bodyStart).take (keepOf (P old bodyStart) e) ∧
      P new (restartOf (P old bodyStart) bodyStart e) =
        (P new bodyStart).drop (keepOf (P old bodyStart) e) ∧
      keepOf (P old bodyStart) e ≤ (P new bodyStart).length := by
    by_cases hc : 2 ≤ containing (P old bodyStart) e.start
    · have hk := walkBack_le (P old bodyStart) (containing (P old bodyStart) e.start - 2)
      have hspec := containing_spec (P old bodyStart) e.start
        (keepOf (P old bodyStart) e + 1) (by simp only [keepOf]; omega)
      have hlaw := laws.lookahead (keepOf (P old bodyStart) e) hspec.1 hspec.2
        (walkBack_restart _ _)
      have hlen : ((P old bodyStart).take (keepOf (P old bodyStart) e)).length =
          keepOf (P old bodyStart) e := by
        simp [List.length_take]
        omega
      have hrestart : restartOf (P old bodyStart) bodyStart e =
          startAt (P old bodyStart) (keepOf (P old bodyStart) e) := by
        simp [restartOf, hc]
      refine ⟨?_, ?_, ?_⟩
      · rw [hlaw, List.take_left' hlen]
      · rw [hrestart, hlaw, List.drop_left' hlen]
      · rw [hlaw, List.length_append, hlen]
        omega
    · have h0 : keepOf (P old bodyStart) e = 0 := by
        simp only [keepOf]
        have : containing (P old bodyStart) e.start - 2 = 0 := by omega
        rw [this]
        rfl
      have hrestart : restartOf (P old bodyStart) bodyStart e = bodyStart := by
        simp [restartOf, hc]
      refine ⟨?_, ?_, ?_⟩
      · rw [h0]; simp
      · rw [hrestart, h0]; simp
      · rw [h0]; omega
  obtain ⟨htake, hdrop, hle⟩ := key
  simp only [reparseBody]
  rw [htake, hdrop]
  exact splice_correct P old new bodyStart e laws _ _ _ hle rfl rfl

end StrataParse
