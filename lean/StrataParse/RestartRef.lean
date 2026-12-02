import StrataParse.RestartPath

namespace StrataParse.Restart

def Blk.start : Blk → Nat
  | .root s _ _ => s
  | .defs s _ => s
  | .unrendered s _ => s

def Blk.stop : Blk → Nat
  | .root _ e _ => e
  | .defs _ e => e
  | .unrendered _ e => e

def refOut (t : Text) (h : Holes) (o : Oracle) (m : Marks) : List Blk :=
  (commit t h (full t o m).roots t.len false 0 []).2

def seg (t : Text) (h : Holes) (o : Oracle) (m : Marks) (a b : Nat) : List Blk :=
  (refOut t h o m).filter (fun x => a ≤ x.start && x.start < b)

def bnd (t : Text) (h : Holes) (o : Oracle) (m : Marks) (b : Nat) : Prop :=
  ∀ x ∈ refOut t h o m, ¬(x.start < b ∧ b < x.stop)

structure PathLaws (t : Text) (h : Holes) (o : Oracle) (F : Marks) : Prop where
  term : TermLaws t o
  fixpoint : OnPath t o F ∧ probs t o F = []
  first_lt : ∀ m, OnPath t o m → ∀ l ∈ (full t o m).leaves, l.kind ≠ .other → t.skip l.start < t.len
  monotone : ∀ m p, OnPath t o m → pmin (probs t o m) = some p →
    ∀ q ∈ probs t o (apply t m p).2, p.site ≤ q.site
  html_cover : ∀ m p, OnPath t o m → p ∈ probs t o m → p.fix = .add → maskedRegion m p.site = true →
    ∃ q ∈ probs t o m, q.site < p.site
  bnd_len : bnd t h o F t.len
  chunk : ∀ a b, bnd t h o F a → bnd t h o F b → a ≤ b →
    seg t h o F 0 a ++ seg t h o F a b = seg t h o F 0 b
  ref_seg : refOut t h o F = seg t h o F 0 t.len

theorem bnd_zero (t : Text) (h : Holes) (o : Oracle) (m : Marks) : bnd t h o m 0 :=
  fun _ _ hx => by omega

theorem seg_nil (t : Text) (h : Holes) (o : Oracle) (m : Marks) : seg t h o m 0 0 = [] := by
  unfold seg
  apply List.filter_eq_nil_iff.mpr
  intro x _
  simp

def Good (t : Text) (o : Oracle) (m : Marks) : Prop :=
  OnPath t o m ∧ MarkInv t m ∧ ∀ e ∈ m.masks, e.1 < t.len

theorem good_empty (t : Text) (o : Oracle) : Good t o emptyMarks :=
  ⟨⟨0, rfl⟩, fun k mk hk => by simp [Marks.mask, emptyMarks] at hk, fun e he => by simp [emptyMarks] at he⟩

section
variable {t : Text} {h : Holes} {o : Oracle} {F : Marks}

theorem sites_lt (laws : PathLaws t h o F) (m : Marks) (hg : Good t o m) :
    ∀ q ∈ probs t o m, q.site < t.len := by
  intro q hq
  simp only [probs, audit, List.mem_append, List.mem_filterMap, List.mem_map, List.mem_filter] at hq
  rcases hq with ⟨x, ⟨l, hl, rfl⟩, hx⟩ | ⟨e, ⟨he, _⟩, rfl⟩
  · simp only [auditLeaf, Option.map_eq_some_iff] at hx
    obtain ⟨f, hf, rfl⟩ := hx
    apply laws.first_lt m hg.1 l hl
    intro hk
    rw [hk] at hf
    simp [leafFix] at hf
  · exact hg.2.2 e he

theorem next_step (laws : PathLaws t h o F) (m : Marks) (p : Problem) (hg : Good t o m)
    (hp : pmin (probs t o m) = some p) :
    (apply t m p).1 = true ∧ (apply t m p).2 = next t o m ∧ Good t o (apply t m p).2 := by
  have hmem := pmin_mem _ _ hp
  have hfacts := audit_facts t m _ 0 t.len p hmem
  have hreg : p.fix = .add → maskedRegion m p.site = false := by
    intro ha
    cases hr : maskedRegion m p.site
    · rfl
    · obtain ⟨q, hq, hlt⟩ := laws.html_cover m p hg.1 hmem ha hr
      have := pmin_le _ _ hp q hq
      omega
  have hnext : (apply t m p).2 = next t o m := by simp [next, hp]
  refine ⟨apply_ok t m p hg.2.1 hfacts.1 hfacts.2 hreg, hnext, ?_, markInv_apply t m p hg.2.1 hfacts.1 hfacts.2, ?_⟩
  · obtain ⟨k, hk⟩ := hg.1
    exact ⟨k + 1, by rw [hnext, hk]; rfl⟩
  · intro e he
    rcases apply_keys t m p e he with h1 | ⟨e', he', h2⟩
    · rw [h1]; exact sites_lt laws m hg p hmem
    · rw [← h2]; exact hg.2.2 e' he'

theorem good_iter (laws : PathLaws t h o F) (m0 : Marks) (hg : Good t o m0) :
    ∀ r, Good t o (iter t o m0 r) := by
  intro r
  induction r with
  | zero => exact hg
  | succ r ih =>
    show Good t o (next t o (iter t o m0 r))
    cases hp : pmin (probs t o (iter t o m0 r)) with
    | none => simp only [next, hp]; exact ih
    | some p =>
      have := next_step laws _ p ih hp
      rw [← this.2.1]
      exact this.2.2

end

theorem filter_all (l : List Problem) (b : Nat) (h : ∀ q ∈ l, b ≤ q.site) : l.filter (b ≤ ·.site) = l := by
  rw [List.filter_eq_self]
  intro q hq
  simpa using h q hq

theorem no_probs (l : List Problem) (n : Nat) (hlt : ∀ q ∈ l, q.site < n) (hge : ∀ q ∈ l, n ≤ q.site) :
    l = [] := by
  cases l with
  | nil => rfl
  | cons q qs =>
    have := hlt q List.mem_cons_self
    have := hge q List.mem_cons_self
    omega

theorem iter_fix (t : Text) (o : Oracle) (m0 : Marks) (k : Nat) (hk : probs t o (iter t o m0 k) = []) :
    ∀ j, iter t o m0 (k + j) = iter t o m0 k := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← Nat.add_assoc]
    simp only [iter, ih, next, hk, pmin]

theorem path_unique (t : Text) (o : Oracle) (m1 m2 : Marks) (h1 : OnPath t o m1) (h2 : OnPath t o m2)
    (p1 : probs t o m1 = []) (p2 : probs t o m2 = []) : m1 = m2 := by
  obtain ⟨a, rfl⟩ := h1
  obtain ⟨b, rfl⟩ := h2
  rcases Nat.le_total a b with hab | hab
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hab
    exact (iter_fix t o _ a p1 j).symm
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hab
    exact iter_fix t o _ b p2 j

theorem reference_correct {t : Text} {h : Holes} {o : Oracle} {F : Marks} (laws : PathLaws t h o F) :
    ∀ n s y, Good t o s.marks → s.pos = 0 → t.len ≤ s.window → s.out = [] → fillSeq t h o n s = some y →
      y.out = refOut t h o F := by
  intro n
  induction n with
  | zero => intro s y _ _ _ _ h; simp [fillSeq] at h
  | succ n ih =>
    intro s y hg h0 hw ho hf
    simp only [fillSeq] at hf
    have he : seqEnd t s.pos s.window = t.len := by unfold seqEnd; rw [h0]; simp; omega
    have hsettle : settle t s.marks (o.parse s.marks (Frontier.start s.pos) t.len)
        (o.parse s.marks (Frontier.start s.pos) t.len).roots.length s.pos t.len = pmin (probs t o s.marks) := by
      unfold settle boundary
      rw [h0]
      simp only [List.getElem?_eq_none (Nat.le_refl _), List.append_nil, Option.toList]
      congr 1
      apply List.filter_eq_self.mpr
      intro q hq
      simpa using sites_lt laws _ hg q hq
    unfold sstep at hf
    dsimp only at hf
    rw [he] at hf
    simp only [seqComplete, beq_self_eq_true, ite_true, Bool.not_true, Bool.and_false, Bool.false_eq_true,
      ite_false] at hf
    unfold seqApply at hf
    rw [hsettle] at hf
    cases hp : pmin (probs t o s.marks) with
    | none =>
      rw [hp] at hf
      simp only [Bool.false_eq_true, ite_false] at hf
      cases hf
      have hm := path_unique t o s.marks F hg.1 laws.fixpoint.1 (pmin_none _ hp) laws.fixpoint.2
      simp only [seqUpto, List.getElem?_eq_none (Nat.le_refl _), List.take_length, h0, ho, refOut, full, hm]
    | some p =>
      rw [hp] at hf
      have hns := next_step laws _ p hg hp
      simp only [hns.1, ite_true] at hf
      exact ih (PState.mk s.pos s.window (apply t s.marks p).2
        (s.fed + (o.parse s.marks (Frontier.start s.pos) t.len).fed) s.out s.fallbacks s.spent)
        y hns.2.2 h0 hw ho hf

end StrataParse.Restart
