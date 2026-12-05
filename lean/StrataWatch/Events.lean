import StrataWatch.Moves

namespace StrataWatch

theorem keepVanished_correct (sh d : Table) (s : List Path) : keepVanished correct sh d s = [] := by
  simp [keepVanished, correct]

theorem normalise_events (sh : Table) (fs : Fs) (b : Batch) :
    (normalise sh fs b).events =
      renameEvents sh fs.entries (moves correct sh fs.entries (scope correct sh fs b)) ++
        (scope correct sh fs b).flatMap
          (pathEvents correct sh fs.entries (moves correct sh fs.entries (scope correct sh fs b))) :=
  rfl

theorem find_normalise_shadow (sh : Table) (fs : Fs) (b : Batch) (x : Path) :
    find (normalise sh fs b).shadow x =
      if x ∈ scope correct sh fs b then find fs.entries x else find sh x := by
  simp only [normalise, normaliseWith, keepVanished_correct, List.append_nil]
  rw [find_append, find_filter_key (g := fun p => !(scope correct sh fs b).contains p), find_restrict]
  by_cases hx : x ∈ scope correct sh fs b <;> simp [hx]

theorem mem_renameEvents {sh d : Table} {mv : List (Path × Path)} {e : Event} :
    e ∈ renameEvents sh d mv ↔ ∃ m ∈ mv, ∃ o n, find sh m.1 = some o ∧ find d m.2 = some n ∧
      e = .renamed m.1 m.2 n.kind (decide (n.kind ≠ .dir) && o.stamp != n.stamp) := by
  unfold renameEvents
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨m, hm, h⟩
    split at h
    · rename_i o n ho hn
      cases h
      exact ⟨m, hm, o, n, ho, hn, rfl⟩
    · cases h
  · rintro ⟨m, hm, o, n, ho, hn, rfl⟩
    exact ⟨m, hm, by simp [ho, hn]⟩

section PathEvents

variable {sh d : Table} {mv : List (Path × Path)} {x : Path}

theorem sameMeta_iff {o n : Meta} : sameMeta correct o n = true ↔ o.ino = n.ino ∧ o.kind = n.kind := by
  simp [sameMeta]

theorem pe_same {o n : Meta} (ho : find sh x = some o) (hn : find d x = some n)
    (hi : o.ino = n.ino ∧ o.kind = n.kind) :
    pathEvents correct sh d mv x =
      if n.kind ≠ .dir ∧ (o.stamp ≠ n.stamp ∨ o.cstamp ≠ n.cstamp) then [.changed x n.kind] else [] := by
  have hs : sameMeta correct o n = true := sameMeta_iff.2 hi
  simp only [pathEvents, ho, hn, hs, ite_true, metaDiffers, correct_ctimeCounts,
    correct_keepUnchangedQuiet]
  by_cases h : n.kind ≠ .dir ∧ (o.stamp ≠ n.stamp ∨ o.cstamp ≠ n.cstamp) <;> simp_all

theorem pe_diff {o n : Meta} (ho : find sh x = some o) (hn : find d x = some n)
    (hi : ¬ (o.ino = n.ino ∧ o.kind = n.kind)) :
    pathEvents correct sh d mv x =
      if mv.any (fun m => m.2 == x) then []
      else if mv.any (fun m => m.1 == x) then [.created x n.kind] else [.changed x n.kind] := by
  have hs : sameMeta correct o n = false := by
    cases h : sameMeta correct o n
    · rfl
    · exact absurd (sameMeta_iff.1 h) hi
  simp [pathEvents, ho, hn, hs]

theorem pe_gone {o : Meta} (ho : find sh x = some o) (hn : find d x = none) :
    pathEvents correct sh d mv x =
      if mv.any (fun m => m.1 == x) then [] else [.removed x o.kind] := by
  simp only [pathEvents, ho, hn]
  cases mv.any (fun m => m.1 == x) <;> rfl

theorem pe_new {n : Meta} (ho : find sh x = none) (hn : find d x = some n) :
    pathEvents correct sh d mv x = if mv.any (fun m => m.2 == x) then [] else [.created x n.kind] := by
  simp [pathEvents, ho, hn]

theorem pe_none (ho : find sh x = none) (hn : find d x = none) : pathEvents correct sh d mv x = [] := by
  simp [pathEvents, ho, hn]

theorem pathEvents_shape {e : Event} (h : e ∈ pathEvents correct sh d mv x) :
    (∃ k, e = .removed x k) ∨ (∃ k, e = .created x k) ∨ (∃ k, e = .changed x k) := by
  cases ho : find sh x with
  | none =>
    cases hn : find d x with
    | none => rw [pe_none ho hn] at h; simp at h
    | some n =>
      rw [pe_new ho hn] at h
      split at h <;> simp at h
      exact Or.inr (Or.inl ⟨_, h⟩)
  | some o =>
    cases hn : find d x with
    | none =>
      rw [pe_gone ho hn] at h
      split at h <;> simp at h
      exact Or.inl ⟨_, h⟩
    | some n =>
      by_cases hi : o.ino = n.ino ∧ o.kind = n.kind
      · rw [pe_same ho hn hi] at h
        split at h <;> simp at h
        exact Or.inr (Or.inr ⟨_, h⟩)
      · rw [pe_diff ho hn hi] at h
        split at h
        · simp at h
        · split at h <;> simp at h
          · exact Or.inr (Or.inl ⟨_, h⟩)
          · exact Or.inr (Or.inr ⟨_, h⟩)

theorem pathEvents_length : (pathEvents correct sh d mv x).length ≤ 1 := by
  cases ho : find sh x with
  | none =>
    cases hn : find d x with
    | none => simp [pe_none ho hn]
    | some n => rw [pe_new ho hn]; split <;> simp
  | some o =>
    cases hn : find d x with
    | none => rw [pe_gone ho hn]; split <;> simp
    | some n =>
      by_cases hi : o.ino = n.ino ∧ o.kind = n.kind
      · rw [pe_same ho hn hi]; split <;> simp
      · rw [pe_diff ho hn hi]; split <;> (try split) <;> simp

end PathEvents

theorem mem_links_of_inoAt {t : Table} {x : Path} {i : Nat} (h : inoAt t x = some i) :
    x ∈ links t i := by
  obtain ⟨m, hm, rfl⟩ := inoAt_eq_some.1 h
  simp only [links, keys, List.mem_map, List.mem_filter, beq_iff_eq]
  exact ⟨(x, m), ⟨find_some_mem hm, rfl⟩, rfl⟩

theorem eq_of_links_singleton {t : Table} {x p : Path} {i : Nat} (hl : links t i = [p])
    (h : inoAt t x = some i) : x = p := by
  have := mem_links_of_inoAt h
  rw [hl] at this
  simpa using this

theorem inoAt_none_of_links_nil {t : Table} {x : Path} {i : Nat} (hl : links t i = [])
    : inoAt t x ≠ some i := by
  intro h
  have := mem_links_of_inoAt h
  rw [hl] at this
  simp at this

theorem inodeKinds_spec {sh d : Table} (h : inodeKinds sh d = true) {x y : Path} {m n : Meta}
    (hx : find sh x = some m) (hy : find d y = some n) (hi : m.ino = n.ino) : m.kind = n.kind := by
  simp only [inodeKinds, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
  rcases h _ (find_some_mem hx) _ (find_some_mem hy) with h | h
  · exact absurd hi h
  · exact h

theorem inoAt_of_find {t : Table} {x : Path} {m : Meta} (h : find t x = some m) :
    inoAt t x = some m.ino := by
  simp [inoAt, h]

theorem inoAt_of_find_none {t : Table} {x : Path} {i : Nat} (h : find t x = none) :
    inoAt t x ≠ some i := by
  simp [inoAt, h]

theorem moves_eq {sh d : Table} {s : List Path} :
    moves correct sh d s =
      accept sh ((candidates correct sh d s).length + 1) (candidates correct sh d s) := rfl

theorem mem_moves_cand {sh d : Table} {s : List Path} {m : Path × Path}
    (h : m ∈ moves correct sh d s) : m ∈ candidates correct sh d s := by
  rw [moves_eq] at h
  exact (accept_sublist sh _ _).subset h

theorem mem_moves_of_vacant {sh d : Table} {s : List Path} {p q : Path}
    (h : (p, q) ∈ candidates correct sh d s) (hq : find sh q = none) :
    (p, q) ∈ moves correct sh d s := by
  rw [moves_eq]
  apply accept_keeps sh [(p, q)] _ _ _ (by simpa using h) (List.mem_singleton_self _)
  intro c _ m hm
  simp only [List.mem_singleton] at hm
  subst hm
  simp [hq]

theorem moves_closed {sh d : Table} {s : List Path} {m : Path × Path}
    (h : m ∈ moves correct sh d s) :
    find sh m.2 = none ∨ ∃ o ∈ moves correct sh d s, o.1 = m.2 := by
  rw [moves_eq] at h ⊢
  rcases accept_closed sh _ _ (by omega) m h with h | h
  · exact Or.inl (by simpa using h)
  · exact Or.inr h

theorem mem_events {sh : Table} {fs : Fs} {b : Batch} {e : Event} :
    e ∈ (normalise sh fs b).events ↔
      e ∈ renameEvents sh fs.entries (moves correct sh fs.entries (scope correct sh fs b)) ∨
      ∃ x ∈ scope correct sh fs b,
        e ∈ pathEvents correct sh fs.entries (moves correct sh fs.entries (scope correct sh fs b)) x := by
  rw [normalise_events, List.mem_append, List.mem_flatMap]

theorem renamed_mem_events {sh : Table} {fs : Fs} {b : Batch} {p q : Path} {k : Kind} {c : Bool}
    (h : Event.renamed p q k c ∈ (normalise sh fs b).events) :
    (p, q) ∈ moves correct sh fs.entries (scope correct sh fs b) ∧
      ∃ o n, find sh p = some o ∧ find fs.entries q = some n ∧ k = n.kind := by
  rcases mem_events.1 h with h | ⟨x, _, hx⟩
  · obtain ⟨m, hm, o, n, ho, hn, he⟩ := mem_renameEvents.1 h
    cases he
    exact ⟨hm, o, n, ho, hn, rfl⟩
  · rcases pathEvents_shape hx with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h

theorem renamed_of_move {sh : Table} {fs : Fs} {b : Batch} {p q : Path} {o n : Meta}
    (hm : (p, q) ∈ moves correct sh fs.entries (scope correct sh fs b))
    (ho : find sh p = some o) (hn : find fs.entries q = some n) :
    Event.renamed p q n.kind (decide (n.kind ≠ .dir) && o.stamp != n.stamp) ∈ (normalise sh fs b).events :=
  mem_events.2 (Or.inl (mem_renameEvents.2 ⟨(p, q), hm, o, n, ho, hn, rfl⟩))

theorem pathEvent_mem_events {sh : Table} {fs : Fs} {b : Batch} {x : Path} {e : Event}
    (hx : x ∈ scope correct sh fs b)
    (he : e ∈ pathEvents correct sh fs.entries (moves correct sh fs.entries (scope correct sh fs b)) x) :
    e ∈ (normalise sh fs b).events :=
  mem_events.2 (Or.inr ⟨x, hx, he⟩)

theorem any_fst_false {mv : List (Path × Path)} {x : Path} (h : ∀ y, (x, y) ∉ mv) :
    mv.any (fun m => m.1 == x) = false := by
  simp only [List.any_eq_false, beq_iff_eq]
  rintro ⟨a, b⟩ hm rfl
  exact h b hm

theorem any_snd_false {mv : List (Path × Path)} {x : Path} (h : ∀ y, (y, x) ∉ mv) :
    mv.any (fun m => m.2 == x) = false := by
  simp only [List.any_eq_false, beq_iff_eq]
  rintro ⟨a, b⟩ hm rfl
  exact h a hm

end StrataWatch
