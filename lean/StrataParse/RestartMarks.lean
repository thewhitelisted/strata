import StrataParse.RestartTerm

namespace StrataParse.Restart

theorem find_filter (l : List (Nat × Mask)) (keep : Nat × Mask → Bool) (k : Nat)
    (hk : ∀ e ∈ l, e.1 = k → keep e = true) :
    (l.filter keep).find? (·.1 == k) = l.find? (·.1 == k) := by
  induction l with
  | nil => rfl
  | cons e es ih =>
    have ih' := ih (fun x hx => hk x (List.mem_cons_of_mem _ hx))
    by_cases he : e.1 = k
    · have := hk e List.mem_cons_self he
      simp [this, he]
    · by_cases hke : keep e = true
      · simp [hke, he, ih']
      · simp [hke, he, ih']

theorem find_filter_none (l : List (Nat × Mask)) (keep : Nat × Mask → Bool) (k : Nat)
    (hk : ∀ e ∈ l, e.1 = k → keep e = false) :
    (l.filter keep).find? (·.1 == k) = none := by
  induction l with
  | nil => rfl
  | cons e es ih =>
    have ih' := ih (fun x hx => hk x (List.mem_cons_of_mem _ hx))
    by_cases he : e.1 = k
    · have := hk e List.mem_cons_self he
      simp [this, ih']
    · by_cases hke : keep e = true
      · simp [hke, he, ih']
      · simp [hke, ih']

theorem mask_unmask (m : Marks) (j k : Nat) : (m.unmask j).mask k = if k = j then none else m.mask k := by
  unfold Marks.unmask Marks.mask
  split
  · next h =>
    subst h
    rw [find_filter_none]
    · rfl
    · intro e _ he; simp [he]
  · next h =>
    rw [find_filter]
    intro e _ he
    simp [he, h]

theorem mask_insert (m : Marks) (j k : Nat) (mk : Mask) :
    (insertMask m j mk).mask k =
      if k = j then some mk else if j < k ∧ k < mk.stop then none else m.mask k := by
  unfold insertMask Marks.mask
  simp only [List.find?_cons]
  by_cases h : k = j
  · subst h; simp
  · have hjk : ((j, mk).1 == k) = false := by simp; omega
    simp only [hjk, h, ite_false]
    split
    · next hr =>
      rw [find_filter_none]
      · rfl
      · intro e _ he; simp [he, hr]
    · next hr =>
      rw [find_filter]
      intro e _ he
      simp only [he] at *
      simp [h]
      omega

theorem mask_set (m : Marks) (j k : Nat) (mk : Mask) :
    Marks.mask { m with masks := (j, mk) :: m.masks.filter (·.1 != j) } k = if k = j then some mk else m.mask k := by
  unfold Marks.mask
  simp only [List.find?_cons]
  by_cases h : k = j
  · subst h; simp
  · have hjk : ((j, mk).1 == k) = false := by simp; omega
    simp only [hjk, h, ite_false]
    rw [find_filter]
    intro e _ he
    simp [he, h]

theorem find_key_some (l : List (Nat × Mask)) (e : Nat × Mask) (he : e ∈ l) :
    (l.find? (·.1 == e.1)).isSome := by
  rw [List.find?_isSome]
  exact ⟨e, he, by simp⟩

def AddReady (t : Text) (m : Marks) (k : Nat) : Prop :=
  m.mask k = none ∧ m.inert k = false ∧ m.stuck k = false ∧ (t.opening k).isSome

theorem leafFix_facts (t : Text) (m : Marks) (k : Nat) (kind : Kind) (f : Fix)
    (h : leafFix t m k kind = some f) :
    (f = .add → AddReady t m k) ∧ (f ≠ .add → (m.mask k).isSome) := by
  unfold leafFix at h
  split at h
  · split at h
    · next mk hm => cases h; exact ⟨(fun h => by cases h), fun _ => by simp [hm]⟩
    · next hm =>
      split at h
      · cases h
      · next hi =>
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨_, ho, rfl⟩ := h
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hi
        exact ⟨fun _ => ⟨hm, hi.1, hi.2, by simp [ho]⟩, (fun h => absurd rfl h)⟩
  · split at h
    · next mk hm =>
      have : (m.mask k).isSome := by simp [hm]
      split at h
      · cases h; exact ⟨(fun h => by cases h), fun _ => this⟩
      · split at h
        · cases h; exact ⟨(fun h => by cases h), fun _ => this⟩
        · cases h
    · cases h
  · cases h

theorem audit_facts (t : Text) (m : Marks) (leaves : List Leaf) (lo hi : Nat) (q : Problem)
    (hq : q ∈ audit t m leaves lo hi) :
    (q.fix = .add → AddReady t m q.site) ∧ (q.fix ≠ .add → (m.mask q.site).isSome) := by
  simp only [audit, List.mem_append, List.mem_filterMap, List.mem_map, List.mem_filter] at hq
  rcases hq with ⟨x, ⟨l, _, rfl⟩, hx⟩ | ⟨e, ⟨he, _⟩, rfl⟩
  · simp only [auditLeaf, Option.map_eq_some_iff] at hx
    obtain ⟨f, hf, rfl⟩ := hx
    exact leafFix_facts t m _ _ f hf
  · refine ⟨(fun h => by cases h), fun _ => ?_⟩
    unfold Marks.mask
    simpa using find_key_some m.masks e he

def MarkInv (t : Text) (m : Marks) : Prop :=
  ∀ k mk, m.mask k = some mk → m.inert k = false ∧ m.stuck k = false ∧ (t.opening k).isSome

theorem apply_ok (t : Text) (m : Marks) (p : Problem) (hinv : MarkInv t m)
    (hadd : p.fix = .add → AddReady t m p.site) (hmask : p.fix ≠ .add → (m.mask p.site).isSome)
    (hreg : p.fix = .add → maskedRegion m p.site = false) : (apply t m p).1 = true := by
  rw [apply_fst]
  unfold applyCore
  have hstuck : m.stuck p.site = false := by
    by_cases ha : p.fix = .add
    · exact (hadd ha).2.2.1
    · obtain ⟨mk, hmk⟩ := Option.isSome_iff_exists.mp (hmask ha)
      exact (hinv _ _ hmk).2.1
  split
  · simp [hstuck]
  · unfold change
    cases hf : p.fix with
    | remove => simpa [Marks.mask] using hmask (by rw [hf]; simp)
    | inert =>
      obtain ⟨mk, hmk⟩ := Option.isSome_iff_exists.mp (hmask (by rw [hf]; simp))
      simp [(hinv _ _ hmk).1]
    | shrink e =>
      obtain ⟨mk, hmk⟩ := Option.isSome_iff_exists.mp (hmask (by rw [hf]; simp))
      simp only [Marks.mask] at hmk ⊢
      simp [hmk]
    | add =>
      obtain ⟨h1, _, _, h4⟩ := hadd hf
      have hr := hreg hf
      obtain ⟨mo, hmo⟩ := Option.isSome_iff_exists.mp h4
      have h1' : ({ m with count := upd m.count p.site (m.count p.site + 1) } : Marks).mask p.site = none := h1
      have hr' : maskedRegion { m with count := upd m.count p.site (m.count p.site + 1) } p.site = false := hr
      simp [h1', hr', hmo]

theorem markInv_clear (t : Text) (m : Marks) (site : Nat) (h : MarkInv t m) : MarkInv t (clearAfter m site) := by
  intro k mk hk
  have := h k mk hk
  refine ⟨?_, this.2.1, this.2.2⟩
  simp only [clearAfter]
  split
  · rfl
  · exact this.1

theorem markInv_apply (t : Text) (m : Marks) (p : Problem) (hinv : MarkInv t m)
    (hadd : p.fix = .add → AddReady t m p.site) (_hmask : p.fix ≠ .add → (m.mask p.site).isSome) :
    MarkInv t (apply t m p).2 := by
  have core : MarkInv t (applyCore t m p).2 := by
    unfold applyCore
    split
    · intro k mk hk
      have hk' : (m.unmask p.site).mask k = some mk := hk
      rw [mask_unmask] at hk'
      split at hk'
      · cases hk'
      · next hne =>
        have := hinv k mk hk'
        refine ⟨this.1, ?_, this.2.2⟩
        simp only [upd, hne, ite_false]
        exact this.2.1
    · unfold change
      cases hf : p.fix with
      | remove =>
        intro k mk hk
        have hk' : (m.unmask p.site).mask k = some mk := hk
        rw [mask_unmask] at hk'
        split at hk'
        · cases hk'
        · exact hinv k mk hk'
      | inert =>
        intro k mk hk
        have hk' : (m.unmask p.site).mask k = some mk := hk
        rw [mask_unmask] at hk'
        split at hk'
        · cases hk'
        · next hne =>
          have := hinv k mk hk'
          refine ⟨?_, this.2.1, this.2.2⟩
          simp only [upd, hne, ite_false]
          exact this.1
      | shrink e =>
        simp only
        split
        · next old hold =>
          intro k mk hk
          have hk' : Marks.mask { m with masks := (p.site, ⟨none, e⟩) :: m.masks.filter (·.1 != p.site) } k = some mk := hk
          rw [mask_set] at hk'
          split at hk'
          · next hks =>
            subst hks
            exact hinv _ old hold
          · exact hinv k mk hk'
        · exact hinv
      | add =>
        simp only
        split
        · exact hinv
        · split
          · next mo hmo =>
            have ha := hadd hf
            intro k mk hk
            have hk' : (insertMask m p.site mo).mask k = some mk := hk
            rw [mask_insert] at hk'
            split at hk'
            · next hks =>
              subst hks
              exact ⟨ha.2.1, ha.2.2.1, by simp [hmo]⟩
            · split at hk'
              · cases hk'
              · exact hinv k mk hk'
          · exact hinv
  unfold apply
  cases h : (applyCore t m p).1
  · simpa [h] using core
  · simpa [h] using markInv_clear t _ p.site core

end StrataParse.Restart
