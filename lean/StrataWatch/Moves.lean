import StrataWatch.Scope

namespace StrataWatch

theorem filter_eq_singleton {l : List Path} {P : Path → Bool} {a : Path} (hl : l.Nodup)
    (ha : a ∈ l) (hp : P a = true) (hu : ∀ x ∈ l, P x = true → x = a) : l.filter P = [a] := by
  induction l with
  | nil => simp at ha
  | cons y ys ih =>
    rw [List.nodup_cons] at hl
    rw [List.filter_cons]
    rcases List.mem_cons.1 ha with rfl | ha'
    · rw [ite_eq_left hp]
      congr 1
      rw [List.filter_eq_nil_iff]
      intro x hx hpx
      have := hu x (List.mem_cons_of_mem _ hx) hpx
      subst this
      exact hl.1 hx
    · have hy : P y = false := by
        cases h : P y
        · rfl
        · have := hu y (List.mem_cons_self) h
          subst this
          exact absurd ha' hl.1
      rw [ite_eq_right (by simp [hy])]
      exact ih hl.2 ha' (fun x hx hpx => hu x (List.mem_cons_of_mem _ hx) hpx)

theorem inoAt_eq_some {t : Table} {p : Path} {i : Nat} :
    inoAt t p = some i ↔ ∃ m, find t p = some m ∧ m.ino = i := by
  unfold inoAt
  cases find t p <;> simp

theorem mem_candidates {sh d : Table} {s : List Path} {p q : Path} :
    (p, q) ∈ candidates correct sh d s ↔
      ∃ i ∈ s.filterMap (inoAt sh), gone correct sh d s i = [p] ∧ arrived sh d s i = [q] ∧
        (find sh p).map (·.kind) = (find d q).map (·.kind) := by
  unfold candidates
  simp only [List.mem_filterMap, mem_dedupNat]
  constructor
  · rintro ⟨i, hi, h⟩
    refine ⟨i, hi, ?_⟩
    split at h
    · rename_i p' q' hg ha
      split at h
      · rename_i hk
        cases h
        exact ⟨hg, ha, by simpa using hk⟩
      · cases h
    · cases h
  · rintro ⟨i, hi, hg, ha, hk⟩
    refine ⟨i, hi, ?_⟩
    rw [hg, ha]
    simp [hk]

theorem mem_gone {sh d : Table} {s : List Path} {i : Nat} {p : Path} :
    p ∈ gone correct sh d s i ↔ p ∈ s ∧ inoAt sh p = some i ∧ inoAt d p ≠ some i := by
  unfold gone
  simp [correct]

theorem mem_arrived {sh d : Table} {s : List Path} {i : Nat} {q : Path} :
    q ∈ arrived sh d s i ↔ q ∈ s ∧ inoAt d q = some i ∧ inoAt sh q ≠ some i := by
  unfold arrived
  simp

structure IsCand (sh d : Table) (s : List Path) (p q : Path) (i : Nat) : Prop where
  ps : p ∈ s
  qs : q ∈ s
  psh : inoAt sh p = some i
  pd : inoAt d p ≠ some i
  qd : inoAt d q = some i
  qsh : inoAt sh q ≠ some i
  kind : (find sh p).map (·.kind) = (find d q).map (·.kind)

theorem cand_spec {sh d : Table} {s : List Path} {p q : Path}
    (h : (p, q) ∈ candidates correct sh d s) : ∃ i, IsCand sh d s p q i := by
  obtain ⟨i, _, hg, ha, hk⟩ := mem_candidates.1 h
  have hp := mem_gone.1 (hg ▸ List.mem_singleton_self p)
  have hq := mem_arrived.1 (ha ▸ List.mem_singleton_self q)
  exact ⟨i, hp.1, hq.1, hp.2.1, hp.2.2, hq.2.1, hq.2.2, hk⟩

theorem cand_intro {sh d : Table} {s : List Path} {p q : Path} {i : Nat} (hs : s.Nodup)
    (h : IsCand sh d s p q i)
    (hgu : ∀ x ∈ s, inoAt sh x = some i → inoAt d x ≠ some i → x = p)
    (hau : ∀ x ∈ s, inoAt d x = some i → inoAt sh x ≠ some i → x = q) :
    (p, q) ∈ candidates correct sh d s := by
  rw [mem_candidates]
  refine ⟨i, List.mem_filterMap.2 ⟨p, h.ps, h.psh⟩, ?_, ?_, h.kind⟩
  · unfold gone
    apply filter_eq_singleton hs h.ps
    · simp [correct, h.psh, h.pd]
    · intro x hx hpx
      simp [correct] at hpx
      exact hgu x hx hpx.1 hpx.2
  · unfold arrived
    apply filter_eq_singleton hs h.qs
    · simp [h.qd, h.qsh]
    · intro x hx hpx
      simp at hpx
      exact hau x hx hpx.1 hpx.2

theorem accept_sublist (sh : Table) : ∀ n c, List.Sublist (accept sh n c) c
  | 0, _ => List.Sublist.refl _
  | n + 1, c => by
    unfold accept
    dsimp only
    split
    · exact List.Sublist.refl _
    · exact (accept_sublist sh n _).trans List.filter_sublist

theorem accept_keeps (sh : Table) (K : List (Path × Path))
    (hK : ∀ c : List (Path × Path), K ⊆ c → ∀ m ∈ K,
      ((find sh m.2).isNone || c.any (fun o => o.1 == m.2)) = true) :
    ∀ n c, K ⊆ c → K ⊆ accept sh n c
  | 0, _, h => h
  | n + 1, c, h => by
    unfold accept
    dsimp only
    split
    · exact h
    · apply accept_keeps sh K hK n
      intro m hm
      exact List.mem_filter.2 ⟨h hm, hK c h m hm⟩

theorem accept_closed (sh : Table) : ∀ n c, c.length < n →
    ∀ m ∈ accept sh n c, (find sh m.2).isNone = true ∨ ∃ o ∈ accept sh n c, o.1 = m.2
  | 0, _, h => absurd h (by omega)
  | n + 1, c, h => by
    unfold accept
    dsimp only
    split <;> rename_i heq
    · intro m hm
      simp only [beq_iff_eq] at heq
      have hall := (List.filter_eq_self.1 (List.Sublist.eq_of_length List.filter_sublist heq)) m hm
      simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hall
      exact hall
    · have hlt : (c.filter (fun m => (find sh m.2).isNone || c.any (fun o => o.1 == m.2))).length
          < c.length := by
        have := List.length_filter_le (fun m => (find sh m.2).isNone || c.any (fun o => o.1 == m.2)) c
        simp only [beq_iff_eq] at heq
        omega
      exact accept_closed sh n _ (by omega)

end StrataWatch
