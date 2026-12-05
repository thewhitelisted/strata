import StrataWatch.Spec

namespace StrataWatch

@[simp] theorem correct_kindIdentity : correct.kindIdentity = true := rfl
@[simp] theorem correct_dropVanished : correct.dropVanished = true := rfl
@[simp] theorem correct_foldReplace : correct.foldReplace = true := rfl
@[simp] theorem correct_goneNeedsVacate : correct.goneNeedsVacate = true := rfl
@[simp] theorem correct_ctimeCounts : correct.ctimeCounts = true := rfl
@[simp] theorem correct_keepUnchangedQuiet : correct.keepUnchangedQuiet = true := rfl

theorem mem_dedup {x : Path} {l : List Path} : x ∈ dedup l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedup]
  | cons y ys ih =>
    simp only [dedup]
    split <;> rename_i h
    · rw [ih]
      simp only [List.contains_iff_mem] at h
      simp only [List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl | hx)
        · exact ih.1 h
        · exact hx
    · simp [ih]

theorem nodup_dedup (l : List Path) : (dedup l).Nodup := by
  induction l with
  | nil => simp [dedup]
  | cons y ys ih =>
    simp only [dedup]
    split <;> rename_i h
    · exact ih
    · simp only [List.contains_iff_mem] at h
      exact List.nodup_cons.2 ⟨h, ih⟩

theorem length_dedup_le (l : List Path) : (dedup l).length ≤ l.length := by
  induction l with
  | nil => simp [dedup]
  | cons y ys ih =>
    simp only [dedup]
    split <;> simp <;> omega

theorem length_dedup_eq_iff {l : List Path} : (dedup l).length = l.length ↔ l.Nodup := by
  induction l with
  | nil => simp [dedup]
  | cons y ys ih =>
    simp only [dedup]
    split <;> rename_i h
    · simp only [List.contains_iff_mem, mem_dedup] at h
      have := length_dedup_le ys
      simp only [List.length_cons, List.nodup_cons]
      constructor
      · intro h'; omega
      · intro h'; exact absurd h h'.1
    · simp only [List.contains_iff_mem, mem_dedup] at h
      simp [List.nodup_cons, h, ih]

theorem mem_dedupNat {x : Nat} {l : List Nat} : x ∈ dedupNat l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedupNat]
  | cons y ys ih =>
    simp only [dedupNat]
    split <;> rename_i h
    · rw [ih]
      simp only [List.contains_iff_mem] at h
      simp only [List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl | hx)
        · exact ih.1 h
        · exact hx
    · simp [ih]

theorem nodup_dedupNat (l : List Nat) : (dedupNat l).Nodup := by
  induction l with
  | nil => simp [dedupNat]
  | cons y ys ih =>
    simp only [dedupNat]
    split <;> rename_i h
    · exact ih
    · simp only [List.contains_iff_mem] at h
      exact List.nodup_cons.2 ⟨h, ih⟩

theorem nodupKeys_iff {t : Table} : nodupKeys t = true ↔ (keys t).Nodup := by
  simp only [nodupKeys, beq_iff_eq]
  have : (keys t).length = t.length := by simp [keys]
  rw [← this, length_dedup_eq_iff]

theorem mem_keys {t : Table} {p : Path} : p ∈ keys t ↔ ∃ m, (p, m) ∈ t := by
  simp [keys]

theorem find_some_mem {t : Table} {p : Path} {m : Meta} (h : find t p = some m) : (p, m) ∈ t := by
  unfold find at h
  cases hf : t.find? (fun e => decide (e.1 = p)) with
  | none => simp [hf] at h
  | some e =>
    simp only [hf, Option.map_some, Option.some.injEq] at h
    have hp := List.find?_some hf
    have hm := List.mem_of_find?_eq_some hf
    simp only [decide_eq_true_eq] at hp
    obtain ⟨e1, e2⟩ := e
    simp only at hp h
    subst hp h
    exact hm

theorem find_none_iff {t : Table} {p : Path} : find t p = none ↔ p ∉ keys t := by
  unfold find
  simp only [Option.map_eq_none_iff, List.find?_eq_none, decide_eq_true_eq, mem_keys]
  constructor
  · rintro h ⟨m, hm⟩
    exact h _ hm rfl
  · intro h e he hep
    exact h ⟨e.2, hep ▸ he⟩

theorem find_isSome_iff {t : Table} {p : Path} : (find t p).isSome ↔ p ∈ keys t := by
  rw [← Decidable.not_iff_not, Option.not_isSome_iff_eq_none, find_none_iff]

theorem find_cons {e : Path × Meta} {es : Table} {p : Path} :
    find (e :: es) p = if e.1 = p then some e.2 else find es p := by
  unfold find
  by_cases h : e.1 = p <;> simp [h]

theorem find_nil {p : Path} : find [] p = none := rfl

theorem find_of_mem {t : Table} {p : Path} {m : Meta} (hn : (keys t).Nodup) (h : (p, m) ∈ t) :
    find t p = some m := by
  induction t with
  | nil => simp at h
  | cons e es ih =>
    simp only [keys, List.map_cons, List.nodup_cons] at hn
    rw [find_cons]
    rcases List.mem_cons.1 h with h | h
    · subst h
      simp
    · have hne : e.1 ≠ p := by
        intro hep
        apply hn.1
        simp only [List.mem_map]
        exact ⟨(p, m), h, hep.symm⟩
      rw [ite_eq_right hne]
      exact ih hn.2 h

theorem find_eq_some_iff {t : Table} {p : Path} {m : Meta} (hn : (keys t).Nodup) :
    find t p = some m ↔ (p, m) ∈ t :=
  ⟨find_some_mem, find_of_mem hn⟩

theorem find_append {a b : Table} {p : Path} : find (a ++ b) p = (find a p).or (find b p) := by
  unfold find
  rw [List.find?_append]
  cases a.find? (fun e => decide (e.1 = p)) <;> simp

theorem find_filter_key {t : Table} {p : Path} {g : Path → Bool} :
    find (t.filter (fun e => g e.1)) p = if g p then find t p else none := by
  induction t with
  | nil => simp [find_nil]
  | cons e es ih =>
    by_cases hg : g e.1 = true
    · rw [List.filter_cons_of_pos (p := fun e : Path × Meta => g e.1) hg, find_cons, find_cons, ih]
      by_cases hep : e.1 = p
      · subst hep; simp [hg]
      · simp [hep]
    · rw [List.filter_cons_of_neg (p := fun e : Path × Meta => g e.1) hg, ih, find_cons]
      by_cases hep : e.1 = p
      · subst hep; simp [hg]
      · simp [hep]

theorem find_restrict {s : List Path} {d : Table} {p : Path} :
    find (s.filterMap (fun q => (find d q).map (fun m => (q, m)))) p
      = if p ∈ s then find d p else none := by
  induction s with
  | nil => simp [find_nil]
  | cons q qs ih =>
    rw [List.filterMap_cons]
    cases hd : find d q with
    | none =>
      simp only [Option.map_none]
      rw [ih]
      by_cases hqp : q = p
      · subst hqp
        by_cases hq : q ∈ qs <;> simp [hq, hd]
      · simp [List.mem_cons, Ne.symm hqp]
    | some m =>
      simp only [Option.map_some]
      rw [find_cons, ih]
      by_cases hqp : q = p
      · subst hqp; simp [hd]
      · simp [hqp, List.mem_cons, Ne.symm hqp]

theorem view_find {d : Table} {p : Path} : find (view d) p = if wanted p then find d p else none := by
  unfold view
  exact find_filter_key

end StrataWatch
