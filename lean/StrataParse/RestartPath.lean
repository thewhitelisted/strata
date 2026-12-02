import StrataParse.RestartMarks

namespace StrataParse.Restart

theorem pmin_none : ∀ (l : List Problem), pmin l = none → l = [] := by
  intro l h
  cases l with
  | nil => rfl
  | cons x xs =>
    simp only [pmin] at h
    split at h
    · cases h
    · split at h <;> cases h

theorem pmin_le : ∀ (l : List Problem) (p : Problem), pmin l = some p → ∀ q ∈ l, p.site ≤ q.site := by
  intro l
  induction l with
  | nil => intro p h; simp [pmin] at h
  | cons x xs ih =>
    intro p h q hq
    simp only [pmin] at h
    split at h
    · next hn =>
      cases h
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact Nat.le_refl _
      · rw [pmin_none xs hn] at hq
        simp at hq
    · next r hr =>
      have hr' := ih r hr
      split at h
      · next hlt =>
        cases h
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hq
        · simp only [Problem.lt, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at hlt
          omega
        · exact hr' q hq
      · next hlt =>
        cases h
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact Nat.le_refl _
        · have := hr' q hq
          simp only [Problem.lt, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq, not_or] at hlt
          omega

def full (t : Text) (o : Oracle) (m : Marks) : View := o.parse m (Frontier.start 0) t.len

def probs (t : Text) (o : Oracle) (m : Marks) : List Problem := audit t m (full t o m).leaves 0 t.len

def next (t : Text) (o : Oracle) (m : Marks) : Marks :=
  match pmin (probs t o m) with
  | none => m
  | some p => (apply t m p).2

def iter (t : Text) (o : Oracle) (m0 : Marks) : Nat → Marks
  | 0 => m0
  | k + 1 => next t o (iter t o m0 k)

def OnPath (t : Text) (o : Oracle) (m : Marks) : Prop := ∃ k, m = iter t o emptyMarks k

theorem iter_add (t : Text) (o : Oracle) (m0 : Marks) (a : Nat) :
    ∀ b, iter t o (iter t o m0 a) b = iter t o m0 (a + b) := by
  intro b
  induction b with
  | zero => rfl
  | succ b ih =>
    show next t o (iter t o (iter t o m0 a) b) = next t o (iter t o m0 (a + b))
    rw [ih]

theorem onPath_iter (t : Text) (o : Oracle) (m : Marks) (h : OnPath t o m) (r : Nat) :
    OnPath t o (iter t o m r) := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨k + r, iter_add t o _ k r⟩

theorem apply_keys (t : Text) (m : Marks) (p : Problem) :
    ∀ e ∈ (apply t m p).2.masks, e.1 = p.site ∨ ∃ e' ∈ m.masks, e'.1 = e.1 := by
  have core : ∀ e ∈ (applyCore t m p).2.masks, e.1 = p.site ∨ ∃ e' ∈ m.masks, e'.1 = e.1 := by
    unfold applyCore
    split
    · intro e he
      simp only [Marks.unmask, List.mem_filter] at he
      exact Or.inr ⟨e, he.1, rfl⟩
    · unfold change
      cases hf : p.fix with
      | remove | inert =>
        intro e he
        simp only [Marks.unmask, List.mem_filter] at he
        exact Or.inr ⟨e, he.1, rfl⟩
      | shrink x =>
        simp only
        split
        · intro e he
          simp only [List.mem_cons, List.mem_filter] at he
          rcases he with rfl | he
          · exact Or.inl rfl
          · exact Or.inr ⟨e, he.1, rfl⟩
        · intro e he; exact Or.inr ⟨e, he, rfl⟩
      | add =>
        simp only
        split
        · intro e he; exact Or.inr ⟨e, he, rfl⟩
        · split
          · intro e he
            simp only [insertMask, List.mem_cons, List.mem_filter] at he
            rcases he with rfl | he
            · exact Or.inl rfl
            · exact Or.inr ⟨e, he.1, rfl⟩
          · intro e he; exact Or.inr ⟨e, he, rfl⟩
  intro e he
  rw [apply_masks] at he
  exact core e he

def Above (x : Nat) (m : Marks) : Prop :=
  (∀ e ∈ m.masks, e.1 < x) ∧ ∀ q, x ≤ q → m.inert q = false ∧ m.stuck q = false ∧ m.count q = 0

theorem marks_ext (m m' : Marks) (h1 : m.masks = m'.masks) (h2 : m.inert = m'.inert)
    (h3 : m.stuck = m'.stuck) (h4 : m.count = m'.count) : m = m' := by
  cases m; cases m'; simp_all

theorem above_empty (x : Nat) : Above x emptyMarks :=
  ⟨fun e he => by simp [emptyMarks] at he, fun _ _ => ⟨rfl, rfl, rfl⟩⟩

theorem above_mono (x y : Nat) (m : Marks) (hxy : x ≤ y) (h : Above x m) : Above y m :=
  ⟨fun e he => Nat.lt_of_lt_of_le (h.1 e he) hxy, fun q hq => h.2 q (by omega)⟩

theorem restore_above (m s : Marks) (x : Nat) (hm : Above x m) (hs : Above x s) : restore m s x = m := by
  apply marks_ext
  · have h1 : m.masks.filter (·.1 < x) = m.masks :=
      List.filter_eq_self.mpr (fun e he => by simpa using hm.1 e he)
    have h2 : s.masks.filter (x ≤ ·.1) = [] :=
      List.filter_eq_nil_iff.mpr (fun e he => by simpa [Nat.not_le] using hs.1 e he)
    simp only [restore, h1, h2, List.append_nil]
  · funext q
    simp only [restore]
    split
    · rfl
    · next h => rw [(hs.2 q (by omega)).1, (hm.2 q (by omega)).1]
  · funext q
    simp only [restore]
    split
    · rfl
    · next h => rw [(hs.2 q (by omega)).2.1, (hm.2 q (by omega)).2.1]
  · funext q
    simp only [restore]
    split
    · rfl
    · next h => rw [(hs.2 q (by omega)).2.2, (hm.2 q (by omega)).2.2]

theorem restore_saved (m s : Marks) (x : Nat) (hs : Above x s) :
    restore m s x = restore m emptyMarks x := by
  apply marks_ext
  · have h2 : s.masks.filter (x ≤ ·.1) = [] :=
      List.filter_eq_nil_iff.mpr (fun e he => by simpa [Nat.not_le] using hs.1 e he)
    simp only [restore, h2]
    simp [emptyMarks]
  · funext q
    simp only [restore]
    split
    · rfl
    · next h => rw [(hs.2 q (by omega)).1]; rfl
  · funext q
    simp only [restore]
    split
    · rfl
    · next h => rw [(hs.2 q (by omega)).2.1]; rfl
  · funext q
    simp only [restore]
    split
    · rfl
    · next h => rw [(hs.2 q (by omega)).2.2]; rfl

theorem restore_low (m s : Marks) (x : Nat) (hs : Above x s) : Above x (restore m s x) := by
  refine ⟨fun e he => ?_, fun q hq => ?_⟩
  · simp only [restore, List.mem_append, List.mem_filter, decide_eq_true_eq] at he
    rcases he with ⟨_, h⟩ | ⟨h1, _⟩
    · exact h
    · have := hs.1 e h1; omega
  · simp only [restore]
    have := hs.2 q hq
    simp only [show ¬q < x by omega, ite_false]
    exact this

theorem filter_low (l : List (Nat × Mask)) (g : Nat × Mask → Bool) (x : Nat)
    (hg : ∀ e ∈ l, e.1 < x → g e = true) :
    (l.filter g).filter (·.1 < x) = l.filter (·.1 < x) := by
  rw [List.filter_filter]
  apply List.filter_congr
  intro e he
  by_cases h : e.1 < x
  · simp [h, hg e he h]
  · simp only [h, decide_false, Bool.false_and]

theorem change_inert (t : Text) (m : Marks) (p : Problem) (q : Nat) (hq : q ≠ p.site) :
    (change t m p).2.inert q = m.inert q := by
  unfold change
  split <;> (try split) <;> (try split) <;> simp_all [upd, Marks.unmask, insertMask]

theorem applyCore_inert (t : Text) (m : Marks) (p : Problem) (q : Nat) (hq : q ≠ p.site) :
    (applyCore t m p).2.inert q = m.inert q := by
  unfold applyCore
  split
  · rfl
  · exact change_inert t _ p q hq

theorem apply_inert_low (t : Text) (m : Marks) (p : Problem) (q : Nat) (hq : q < p.site) :
    (apply t m p).2.inert q = m.inert q := by
  unfold apply
  dsimp only
  split
  · simp only [clearAfter, show ¬p.site < q by omega, ite_false]
    exact applyCore_inert t m p q (by omega)
  · exact applyCore_inert t m p q (by omega)

theorem apply_inert_true (t : Text) (m : Marks) (p : Problem) (q : Nat)
    (h : (apply t m p).2.inert q = true) : q = p.site ∨ m.inert q = true := by
  by_cases hq : q = p.site
  · exact Or.inl hq
  · right
    have hc : (applyCore t m p).2.inert q = true := by
      unfold apply at h
      dsimp only at h
      split at h
      · simp only [clearAfter] at h
        split at h
        · cases h
        · exact h
      · exact h
    rwa [applyCore_inert t m p q hq] at hc

theorem change_masks_low (t : Text) (m : Marks) (p : Problem) (x : Nat) (hx : x ≤ p.site) :
    (change t m p).2.masks.filter (·.1 < x) = m.masks.filter (·.1 < x) := by
  unfold change
  cases p.fix with
  | remove =>
    simp only [Marks.unmask]
    exact filter_low _ _ _ (fun e _ he => by simp; omega)
  | inert =>
    simp only [Marks.unmask]
    exact filter_low _ _ _ (fun e _ he => by simp; omega)
  | shrink s =>
    simp only
    split
    · simp only [List.filter_cons, show ¬p.site < x by omega, decide_false, Bool.false_eq_true,
        ite_false]
      exact filter_low _ _ _ (fun e _ he => by simp; omega)
    · rfl
  | add =>
    simp only
    split
    · rfl
    · split
      · simp only [insertMask, List.filter_cons, show ¬p.site < x by omega, decide_false,
          Bool.false_eq_true, ite_false]
        exact filter_low _ _ _ (fun e _ he => by simp; omega)
      · rfl

theorem apply_masks_low (t : Text) (m : Marks) (p : Problem) (x : Nat) (hx : x ≤ p.site) :
    (apply t m p).2.masks.filter (·.1 < x) = m.masks.filter (·.1 < x) := by
  rw [apply_masks]
  unfold applyCore
  split
  · simp only [Marks.unmask]
    exact filter_low _ _ _ (fun e _ he => by simp; omega)
  · exact change_masks_low t _ p x hx

theorem apply_high (t : Text) (m s : Marks) (p : Problem) (x : Nat) (hx : x ≤ p.site) :
    restore (apply t m p).2 s x = restore m s x := by
  apply marks_ext
  · simp only [restore]
    rw [apply_masks_low t m p x hx]
  · funext q
    simp only [restore]
    split
    · next h => exact apply_inert_low t m p q (by omega)
    · rfl
  · funext q
    simp only [restore]
    split
    · next h =>
      rw [apply_stuck]
      split <;> simp [upd, show q ≠ p.site by omega]
    · rfl
  · funext q
    simp only [restore]
    split
    · next h => rw [apply_count]; simp [upd, show q ≠ p.site by omega]
    · rfl

theorem apply_low (t : Text) (m : Marks) (p : Problem) (x : Nat) (hm : Above x m) (hp : p.site < x) :
    Above x (apply t m p).2 := by
  refine ⟨fun e he => ?_, fun q hq => ⟨?_, ?_, ?_⟩⟩
  · rcases apply_keys t m p e he with h | ⟨e', he', h⟩
    · omega
    · have := hm.1 e' he'; omega
  · cases hi : (apply t m p).2.inert q
    · rfl
    · rcases apply_inert_true t m p q hi with h | h
      · omega
      · rw [(hm.2 q hq).1] at h; cases h
  · rw [apply_stuck]
    split <;> simp [upd, show q ≠ p.site by omega, (hm.2 q hq).2.1]
  · rw [apply_count]
    simp [upd, show q ≠ p.site by omega, (hm.2 q hq).2.2]

theorem cut_path (t : Text) (o : Oracle)
    (mono : ∀ m p, OnPath t o m → pmin (probs t o m) = some p →
      ∀ q ∈ probs t o (apply t m p).2, p.site ≤ q.site)
    (m0 : Marks) (x : Nat) (hon : OnPath t o m0) (ha : Above x m0) :
    ∀ r, ∃ i, i ≤ r ∧ restore (iter t o m0 r) emptyMarks x = iter t o m0 i ∧ Above x (iter t o m0 i) ∧
      (i < r → (∀ q ∈ probs t o (iter t o m0 i), x ≤ q.site) ∧ ∀ q ∈ probs t o (iter t o m0 r), x ≤ q.site) := by
  intro r
  induction r with
  | zero => exact ⟨0, Nat.le_refl _, restore_above _ _ _ ha (above_empty x), ha, fun h => absurd h (by omega)⟩
  | succ r ih =>
    obtain ⟨i, hir, hres, habove, hlow⟩ := ih
    have hstep : iter t o m0 (r + 1) = next t o (iter t o m0 r) := rfl
    cases hp : pmin (probs t o (iter t o m0 r)) with
    | none =>
      have heq : iter t o m0 (r + 1) = iter t o m0 r := by rw [hstep]; simp [next, hp]
      refine ⟨i, by omega, by rw [heq]; exact hres, habove, fun hi => ?_⟩
      rw [heq]
      by_cases hir' : i < r
      · exact hlow hir'
      · have hnil := pmin_none _ hp
        have : i = r := by omega
        subst this
        exact ⟨by rw [hnil]; simp, by rw [hnil]; simp⟩
    | some p =>
      have happ : iter t o m0 (r + 1) = (apply t (iter t o m0 r) p).2 := by rw [hstep]; simp [next, hp]
      have hmono := mono _ p (onPath_iter t o m0 hon r) hp
      have hmem := pmin_mem _ _ hp
      by_cases hpx : p.site < x
      · by_cases hir' : i < r
        · have := (hlow hir').2 p hmem; omega
        · have hi : i = r := by omega
          subst hi
          have hab := apply_low t _ p x habove hpx
          rw [← happ] at hab
          exact ⟨i + 1, Nat.le_refl _, restore_above _ _ _ hab (above_empty x), hab,
            fun h => absurd h (by omega)⟩
      · have hres' : restore (iter t o m0 (r + 1)) emptyMarks x = iter t o m0 i := by
          rw [happ, apply_high t _ _ p x (by omega), hres]
        refine ⟨i, by omega, hres', habove, fun _ => ⟨?_, ?_⟩⟩
        · by_cases hir' : i < r
          · exact (hlow hir').1
          · have hi : i = r := by omega
            subst hi
            intro q hq
            have := pmin_le _ _ hp q hq
            omega
        · intro q hq
          rw [happ] at hq
          have := hmono q hq
          omega

end StrataParse.Restart
