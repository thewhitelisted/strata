import StrataWatch.Events

namespace StrataWatch

theorem candidates_distinct {sh d : Table} {s : List Path} :
    (candidates correct sh d s).Pairwise (fun m m' => m.1 ≠ m'.1 ∧ m.2 ≠ m'.2) := by
  unfold candidates
  rw [List.pairwise_filterMap]
  apply (nodup_dedupNat _).imp
  intro i j hij m hm m' hm'
  have spec : ∀ (k : Nat) (m : Path × Path),
      (match gone correct sh d s k, arrived sh d s k with
        | [p], [q] =>
          if (find sh p).map (·.kind) == (find d q).map (·.kind) then some (p, q) else none
        | _, _ => none) = some m → inoAt sh m.1 = some k ∧ inoAt d m.2 = some k := by
    intro k m h
    split at h
    · rename_i p q hg ha
      split at h
      · simp only [Option.some.injEq] at h
        subst h
        exact ⟨(mem_gone.1 (hg ▸ List.mem_singleton_self p)).2.1,
          (mem_arrived.1 (ha ▸ List.mem_singleton_self q)).2.1⟩
      · cases h
    · cases h
  have h1 := spec i m hm
  have h2 := spec j m' hm'
  refine ⟨fun h => hij ?_, fun h => hij ?_⟩
  · rw [h] at h1
    exact Option.some.inj (h1.1.symm.trans h2.1)
  · rw [h] at h1
    exact Option.some.inj (h1.2.symm.trans h2.2)

theorem moves_distinct {sh d : Table} {s : List Path} :
    (moves correct sh d s).Pairwise (fun m m' => m.1 ≠ m'.1 ∧ m.2 ≠ m'.2) := by
  rw [moves_eq]
  exact candidates_distinct.sublist (accept_sublist sh _ _)

theorem filter_key_le_one {l : List (Path × Path)} {k : Path × Path → Path}
    (h : l.Pairwise (fun m m' => k m ≠ k m')) (p : Path) :
    (l.filter (fun m => k m == p)).length ≤ 1 := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.pairwise_cons] at h
    rw [List.filter_cons]
    split <;> rename_i ha
    · simp only [List.length_cons]
      have : as.filter (fun m => k m == p) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx hxp
        simp only [beq_iff_eq] at ha hxp
        exact h.1 x hx (ha.trans hxp.symm)
      rw [this]
      simp
    · exact ih h.2

theorem filterMap_filter_le {α β : Type} {l : List α} {f : α → Option β} {P : β → Bool}
    {Q : α → Bool} (h : ∀ a b, f a = some b → P b = true → Q a = true) :
    ((l.filterMap f).filter P).length ≤ (l.filter Q).length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.filterMap_cons]
    cases hf : f a with
    | none =>
      dsimp only
      refine Nat.le_trans ih ?_
      rw [List.filter_cons]
      split <;> simp
    | some b =>
      dsimp only
      rw [List.filter_cons]
      by_cases hp : P b = true
      · rw [ite_eq_left hp, List.filter_cons, ite_eq_left (h a b hf hp)]
        simp only [List.length_cons]
        omega
      · rw [ite_eq_right hp]
        refine Nat.le_trans ih ?_
        rw [List.filter_cons]
        split <;> simp

theorem flatMap_single {s : List Path} {g : Path → List Event} {p : Path} (hs : s.Nodup)
    (hp : p ∈ s) (h : ∀ x ∈ s, x ≠ p → g x = []) : s.flatMap g = g p := by
  induction s with
  | nil => simp at hp
  | cons y ys ih =>
    rw [List.nodup_cons] at hs
    rw [List.flatMap_cons]
    rcases List.mem_cons.1 hp with rfl | hp'
    · rw [List.flatMap_eq_nil_iff.2, List.append_nil]
      intro x hx
      exact h x (List.mem_cons_of_mem _ hx) (fun e => hs.1 (e ▸ hx))
    · rw [h y List.mem_cons_self (fun e => hs.1 (e ▸ hp')), List.nil_append]
      exact ih hs.2 hp' (fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem flatMap_filter_le {s : List Path} {g : Path → List Event} {P : Event → Bool} {p : Path}
    (hs : s.Nodup) (h : ∀ x ∈ s, x ≠ p → (g x).filter P = []) :
    ((s.flatMap g).filter P).length ≤ ((g p).filter P).length := by
  rw [List.filter_flatMap]
  by_cases hp : p ∈ s
  · rw [flatMap_single hs hp h]
    exact Nat.le_refl _
  · rw [List.flatMap_eq_nil_iff.2 (fun x hx => h x hx (fun e => hp (e ▸ hx)))]
    simp

theorem pe_filter_other {sh d : Table} {mv : List (Path × Path)} {x p : Path} (hxp : x ≠ p)
    (P : Event → Bool) (hP : ∀ e, P e = true → preSubject e = some p ∨ postSubject e = some p) :
    (pathEvents correct sh d mv x).filter P = [] := by
  rw [List.filter_eq_nil_iff]
  intro e he hpe
  rcases pathEvents_shape he with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    rcases hP _ hpe with h | h <;> simp [preSubject, postSubject] at h <;> exact hxp h

theorem length_filter_le_length {α : Type} (l : List α) (P : α → Bool) :
    (l.filter P).length ≤ l.length := List.length_filter_le P l

theorem pe_no_pre_of_src {sh d : Table} {s : List Path} {p y : Path}
    (hm : (p, y) ∈ moves correct sh d s) :
    (pathEvents correct sh d (moves correct sh d s) p).filter (fun e => preSubject e == some p) = [] := by
  obtain ⟨i, hc⟩ := cand_spec (mem_moves_cand hm)
  obtain ⟨o, ho, hoi⟩ := inoAt_eq_some.1 hc.psh
  have hsrc : (moves correct sh d s).any (fun m => m.1 == p) = true := by
    simp only [List.any_eq_true, beq_iff_eq]
    exact ⟨(p, y), hm, rfl⟩
  cases hn : find d p with
  | none => rw [pe_gone ho hn, hsrc]; simp
  | some n =>
    have hni : o.ino ≠ n.ino := by
      intro h
      exact hc.pd (by rw [inoAt_of_find hn, ← h, hoi])
    rw [pe_diff ho hn (fun h => hni h.1), hsrc]
    split <;> simp [preSubject]

theorem pe_no_post_of_dst {sh d : Table} {s : List Path} {q y : Path}
    (hm : (y, q) ∈ moves correct sh d s) :
    (pathEvents correct sh d (moves correct sh d s) q).filter (fun e => postSubject e == some q) = [] := by
  obtain ⟨i, hc⟩ := cand_spec (mem_moves_cand hm)
  obtain ⟨n, hn, hni⟩ := inoAt_eq_some.1 hc.qd
  have hdst : (moves correct sh d s).any (fun m => m.2 == q) = true := by
    simp only [List.any_eq_true, beq_iff_eq]
    exact ⟨(y, q), hm, rfl⟩
  cases ho : find sh q with
  | none => rw [pe_new ho hn, hdst]; simp
  | some o =>
    have hoi : o.ino ≠ n.ino := by
      intro h
      exact hc.qsh (by rw [inoAt_of_find ho, h, hni])
    rw [pe_diff ho hn (fun h => hoi h.1), hdst]
    simp

theorem eq_of_mem_le_one {α : Type} {l : List α} {a b : α} (ha : a ∈ l) (hb : b ∈ l)
    (h : l.length ≤ 1) : a = b := by
  match l, h with
  | [], _ => simp at ha
  | [c], _ =>
    simp at ha hb
    rw [ha, hb]

theorem pre_count (sh : Table) (fs : Fs) (b : Batch) (p : Path) :
    ((normalise sh fs b).events.filter (fun e => preSubject e == some p)).length ≤ 1 := by
  rw [normalise_events, List.filter_append, List.length_append]
  have hF := flatMap_filter_le (s := scope correct sh fs b) (p := p) (g := pathEvents correct sh fs.entries
    (moves correct sh fs.entries (scope correct sh fs b))) (P := fun e => preSubject e == some p)
    scope_nodup (fun x _ hxp => pe_filter_other hxp _ (fun e h => Or.inl (by simpa using h)))
  have hR : ((renameEvents sh fs.entries (moves correct sh fs.entries (scope correct sh fs b))).filter
      (fun e => preSubject e == some p)).length ≤
      ((moves correct sh fs.entries (scope correct sh fs b)).filter (fun m => m.1 == p)).length := by
    apply filterMap_filter_le
    intro m e hf hp
    split at hf
    · cases hf
      simpa [preSubject] using hp
    · cases hf
  have hR1 := filter_key_le_one ((moves_distinct (sh := sh) (d := fs.entries) (s := scope correct sh fs b)).imp (fun h => h.1)) (k := fun m => m.1) p
  by_cases hsrc : ∃ y, (p, y) ∈ moves correct sh fs.entries (scope correct sh fs b)
  · obtain ⟨y, hy⟩ := hsrc
    rw [pe_no_pre_of_src hy, List.length_nil] at hF
    omega
  · have : (moves correct sh fs.entries (scope correct sh fs b)).filter (fun m => m.1 == p) = [] := by
      rw [List.filter_eq_nil_iff]
      rintro ⟨a, c⟩ hm h
      simp only [beq_iff_eq] at h
      subst h
      exact hsrc ⟨c, hm⟩
    rw [this, List.length_nil] at hR
    have := length_filter_le_length (pathEvents correct sh fs.entries
      (moves correct sh fs.entries (scope correct sh fs b)) p) (fun e => preSubject e == some p)
    have := pathEvents_length (sh := sh) (d := fs.entries)
      (mv := moves correct sh fs.entries (scope correct sh fs b)) (x := p)
    omega

theorem post_count (sh : Table) (fs : Fs) (b : Batch) (p : Path) :
    ((normalise sh fs b).events.filter (fun e => postSubject e == some p)).length ≤ 1 := by
  rw [normalise_events, List.filter_append, List.length_append]
  have hF := flatMap_filter_le (s := scope correct sh fs b) (p := p) (g := pathEvents correct sh fs.entries
    (moves correct sh fs.entries (scope correct sh fs b))) (P := fun e => postSubject e == some p)
    scope_nodup (fun x _ hxp => pe_filter_other hxp _ (fun e h => Or.inr (by simpa using h)))
  have hR : ((renameEvents sh fs.entries (moves correct sh fs.entries (scope correct sh fs b))).filter
      (fun e => postSubject e == some p)).length ≤
      ((moves correct sh fs.entries (scope correct sh fs b)).filter (fun m => m.2 == p)).length := by
    apply filterMap_filter_le
    intro m e hf hp
    split at hf
    · cases hf
      simpa [postSubject] using hp
    · cases hf
  have hR1 := filter_key_le_one ((moves_distinct (sh := sh) (d := fs.entries) (s := scope correct sh fs b)).imp (fun h => h.2)) (k := fun m => m.2) p
  by_cases hdst : ∃ y, (y, p) ∈ moves correct sh fs.entries (scope correct sh fs b)
  · obtain ⟨y, hy⟩ := hdst
    rw [pe_no_post_of_dst hy, List.length_nil] at hF
    omega
  · have : (moves correct sh fs.entries (scope correct sh fs b)).filter (fun m => m.2 == p) = [] := by
      rw [List.filter_eq_nil_iff]
      rintro ⟨a, c⟩ hm h
      simp only [beq_iff_eq] at h
      subst h
      exact hdst ⟨a, hm⟩
    rw [this, List.length_nil] at hR
    have := length_filter_le_length (pathEvents correct sh fs.entries
      (moves correct sh fs.entries (scope correct sh fs b)) p) (fun e => postSubject e == some p)
    have := pathEvents_length (sh := sh) (d := fs.entries)
      (mv := moves correct sh fs.entries (scope correct sh fs b)) (x := p)
    omega

theorem flat_event_at {sh : Table} {fs : Fs} {b : Batch} {e : Event} {p : Path}
    (he : e ∈ (normalise sh fs b).events)
    (hshape : ∀ x, (∃ k, e = .removed x k) ∨ (∃ k, e = .created x k) ∨ (∃ k, e = .changed x k) → x = p)
    (hnr : ∀ a c k t, e ≠ .renamed a c k t) :
    p ∈ scope correct sh fs b ∧
      e ∈ pathEvents correct sh fs.entries (moves correct sh fs.entries (scope correct sh fs b)) p := by
  rcases mem_events.1 he with h | ⟨x, hx, hex⟩
  · obtain ⟨m, _, _, _, _, _, rfl⟩ := mem_renameEvents.1 h
    exact absurd rfl (hnr _ _ _ _)
  · have := hshape x (pathEvents_shape hex)
    subst this
    exact ⟨hx, hex⟩

theorem net_effect : NetEffect normalise := by
  intro sh fs b p _ _ _
  refine ⟨pre_count sh fs b p, post_count sh fs b p, ?_⟩
  rintro ⟨⟨k, hr⟩, ⟨k', hc⟩⟩
  obtain ⟨_, hr'⟩ := flat_event_at hr (by
    rintro x (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩) <;> cases h <;> rfl) (by intros; simp)
  obtain ⟨_, hc'⟩ := flat_event_at hc (by
    rintro x (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩) <;> cases h <;> rfl) (by intros; simp)
  have := eq_of_mem_le_one hr' hc' pathEvents_length
  cases this

end StrataWatch
