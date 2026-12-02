import StrataParse.RestartRef

namespace StrataParse.Restart

def Equiv (x : Nat) (m m' : Marks) : Prop :=
  m.masks.filter (x ≤ ·.1) = m'.masks.filter (x ≤ ·.1) ∧ maxBelow m.masks x = maxBelow m'.masks x ∧
    ∀ q, x ≤ q → m.inert q = m'.inert q ∧ m.stuck q = m'.stuck q ∧ m.count q = m'.count q

theorem equiv_refl (x : Nat) (m : Marks) : Equiv x m m := ⟨rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩⟩

theorem equiv_symm (x : Nat) (m m' : Marks) (h : Equiv x m m') : Equiv x m' m :=
  ⟨h.1.symm, h.2.1.symm, fun q hq => ⟨(h.2.2 q hq).1.symm, (h.2.2 q hq).2.1.symm, (h.2.2 q hq).2.2.symm⟩⟩

theorem equiv_trans (x : Nat) (a b c : Marks) (h1 : Equiv x a b) (h2 : Equiv x b c) : Equiv x a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, fun q hq =>
    ⟨(h1.2.2 q hq).1.trans (h2.2.2 q hq).1, (h1.2.2 q hq).2.1.trans (h2.2.2 q hq).2.1,
      (h1.2.2 q hq).2.2.trans (h2.2.2 q hq).2.2⟩⟩

theorem maxBelow_mem (l : List (Nat × Mask)) (s : Nat) (f : Nat × Mask) (h : maxBelow l s = some f) :
    f ∈ l ∧ f.1 < s := by
  induction l with
  | nil => simp [maxBelow] at h
  | cons e es ih =>
    simp only [maxBelow] at h
    split at h
    · split at h
      · next hl => cases h; exact ⟨List.mem_cons_self, by simpa using hl⟩
      · cases h
    · next g hg =>
      split at h
      · next hl =>
        cases h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
        exact ⟨List.mem_cons_self, hl.1⟩
      · cases h
        have := ih hg
        exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩

theorem maxBelow_split (l : List (Nat × Mask)) (x s : Nat) (hxs : x ≤ s) :
    maxBelow l s = (maxBelow (l.filter (x ≤ ·.1)) s).or (maxBelow l x) := by
  induction l with
  | nil => rfl
  | cons e es ih =>
    by_cases he : x ≤ e.1
    · rw [List.filter_cons_of_pos (by simpa using he)]
      have hx : maxBelow (e :: es) x = maxBelow es x := by
        simp only [maxBelow]
        split
        · next hn => simp [show ¬e.1 < x by omega, hn]
        · next f hf => simp [show ¬e.1 < x by omega, hf]
      rw [hx]
      cases ha : maxBelow (es.filter (x ≤ ·.1)) s with
      | some a =>
        rw [ha] at ih
        simp only [Option.some_or] at ih
        simp only [maxBelow, ih, ha]
        split <;> simp
      | none =>
        rw [ha] at ih
        simp only [Option.none_or] at ih
        simp only [maxBelow, ih, ha]
        cases hb : maxBelow es x with
        | none => simp
        | some f =>
          have := (maxBelow_mem _ _ _ hb).2
          by_cases hs : e.1 < s
          · simp [hs, show f.1 < e.1 by omega]
          · simp [hs]
    · rw [List.filter_cons_of_neg (by simpa using he)]
      cases ha : maxBelow (es.filter (x ≤ ·.1)) s with
      | some a =>
        rw [ha] at ih
        simp only [Option.some_or] at ih
        have hm := maxBelow_mem _ _ _ ha
        have hax : x ≤ a.1 := by
          have := (List.mem_filter.mp hm.1).2
          simpa using this
        simp only [maxBelow, ih, Option.some_or]
        simp [show ¬a.1 < e.1 by omega]
      | none =>
        rw [ha] at ih
        simp only [Option.none_or] at ih
        simp only [maxBelow, ih, Option.none_or]
        cases hb : maxBelow es x with
        | none => simp [show e.1 < s by omega, show e.1 < x by omega]
        | some f => simp [show e.1 < s by omega, show e.1 < x by omega]

theorem maxBelow_low (l : List (Nat × Mask)) (x : Nat) :
    maxBelow l x = maxBelow (l.filter (·.1 < x)) x := by
  induction l with
  | nil => rfl
  | cons e es ih =>
    by_cases he : e.1 < x
    · rw [List.filter_cons_of_pos (by simpa using he)]
      simp only [maxBelow, ih]
    · rw [List.filter_cons_of_neg (by simpa using he)]
      simp only [maxBelow, ← ih]
      split
      · next hn => simp [he, hn]
      · next f hf => simp [he, hf]

theorem equiv_mono (x y : Nat) (m m' : Marks) (hxy : x ≤ y) (h : Equiv x m m') : Equiv y m m' := by
  refine ⟨?_, ?_, fun q hq => h.2.2 q (by omega)⟩
  · have hf : ∀ l : List (Nat × Mask), l.filter (y ≤ ·.1) = (l.filter (x ≤ ·.1)).filter (y ≤ ·.1) := by
      intro l
      rw [List.filter_filter]
      apply List.filter_congr
      intro e _
      by_cases h1 : y ≤ e.1
      · simp [h1, show x ≤ e.1 by omega]
      · simp [h1]
    rw [hf m.masks, hf m'.masks, h.1]
  · rw [maxBelow_split m.masks x y hxy, maxBelow_split m'.masks x y hxy, h.1, h.2.1]

theorem mask_equiv (x : Nat) (m m' : Marks) (h : Equiv x m m') (k : Nat) (hk : x ≤ k) :
    m.mask k = m'.mask k := by
  have key : ∀ n : Marks, n.mask k = ((n.masks.filter (x ≤ ·.1)).find? (·.1 == k)).map (·.2) := by
    intro n
    unfold Marks.mask
    rw [find_filter]
    intro e _ he
    simp [he, hk]
  rw [key m, key m', h.1]

theorem maskedRegion_equiv (x : Nat) (m m' : Marks) (h : Equiv x m m') (s : Nat) (hs : x ≤ s) :
    maskedRegion m s = maskedRegion m' s := by
  unfold maskedRegion
  rw [maxBelow_split m.masks x s hs, maxBelow_split m'.masks x s hs, h.1, h.2.1]

theorem leafFix_equiv (t : Text) (x : Nat) (m m' : Marks) (h : Equiv x m m') (k : Nat) (hk : x ≤ k)
    (kind : Kind) : leafFix t m k kind = leafFix t m' k kind := by
  unfold leafFix
  rw [mask_equiv x m m' h k hk, (h.2.2 k hk).1, (h.2.2 k hk).2.1]

theorem leafSeen_equiv (x : Nat) (m m' : Marks) (h : Equiv x m m') (k : Nat) (hk : x ≤ k)
    (kind : Kind) : leafSeen m k kind = leafSeen m' k kind := by
  unfold leafSeen
  rw [mask_equiv x m m' h k hk]

theorem leafGrown_equiv (x : Nat) (m m' : Marks) (h : Equiv x m m') (k : Nat) (hk : x ≤ k)
    (kind : Kind) : leafGrown m k kind = leafGrown m' k kind := by
  unfold leafGrown
  rw [mask_equiv x m m' h k hk]

theorem auditLeaf_equiv (t : Text) (x : Nat) (m m' : Marks) (h : Equiv x m m') (l : Leaf)
    (hl : x ≤ t.skip l.start) : auditLeaf t m l = auditLeaf t m' l := by
  unfold auditLeaf
  rw [leafFix_equiv t x m m' h _ hl, leafSeen_equiv x m m' h _ hl]

theorem audit_equiv (t : Text) (x : Nat) (m m' : Marks) (h : Equiv x m m') (leaves : List Leaf)
    (hl : ∀ l ∈ leaves, x ≤ t.skip l.start) (lo hi : Nat) (hlo : x ≤ lo) :
    audit t m leaves lo hi = audit t m' leaves lo hi := by
  have hmap : leaves.map (auditLeaf t m) = leaves.map (auditLeaf t m') :=
    List.map_congr_left (fun l hm => auditLeaf_equiv t x m m' h l (hl l hm))
  have hmasks : ∀ n : Marks, n.masks.filter (fun e => lo ≤ e.1 && e.1 < hi) =
      (n.masks.filter (x ≤ ·.1)).filter (fun e => lo ≤ e.1 && e.1 < hi) := by
    intro n
    rw [List.filter_filter]
    apply List.filter_congr
    intro e _
    by_cases h1 : lo ≤ e.1
    · simp [h1, show x ≤ e.1 by omega]
    · simp [h1]
  unfold audit
  simp only [hmap]
  have hf : ∀ (n : Marks) (seen : List Nat), n.masks.filter (fun e => lo ≤ e.1 && e.1 < hi && !seen.contains e.1) =
      (n.masks.filter (fun e => lo ≤ e.1 && e.1 < hi)).filter (fun e => !seen.contains e.1) := by
    intro n seen
    rw [List.filter_filter]
    apply List.filter_congr
    intro e _
    cases (lo ≤ e.1 && e.1 < hi) <;> cases (!seen.contains e.1) <;> rfl
  rw [hf m, hf m', hmasks m, hmasks m', h.1]

theorem grown_equiv (t : Text) (x : Nat) (m m' : Marks) (h : Equiv x m m') (leaves : List Leaf)
    (hl : ∀ l ∈ leaves, x ≤ t.skip l.start) : grown t m leaves = grown t m' leaves := by
  induction leaves with
  | nil => rfl
  | cons l ls ih =>
    unfold grown at ih ⊢
    simp only [List.any_cons]
    rw [leafGrown_equiv x m m' h _ (hl l List.mem_cons_self) l.kind,
      ih (fun l' hm => hl l' (List.mem_cons_of_mem _ hm))]

theorem filter_comm (l : List (Nat × Mask)) (f g : Nat × Mask → Bool) :
    (l.filter f).filter g = (l.filter g).filter f := by
  rw [List.filter_filter, List.filter_filter]
  apply List.filter_congr
  intro e _
  cases f e <;> cases g e <;> rfl

theorem masks_after (x : Nat) (k : Nat) (hk : x ≤ k) (a : Nat × Mask) (ha : a.1 = k)
    (l l' : List (Nat × Mask)) (g : Nat × Mask → Bool) (h : l.filter (x ≤ ·.1) = l'.filter (x ≤ ·.1)) :
    (a :: l.filter g).filter (x ≤ ·.1) = (a :: l'.filter g).filter (x ≤ ·.1) := by
  rw [List.filter_cons_of_pos (by simp [ha, hk]), List.filter_cons_of_pos (by simp [ha, hk]),
    filter_comm l, filter_comm l', h]

theorem masks_filter (x : Nat) (l l' : List (Nat × Mask)) (g : Nat × Mask → Bool)
    (h : l.filter (x ≤ ·.1) = l'.filter (x ≤ ·.1)) :
    (l.filter g).filter (x ≤ ·.1) = (l'.filter g).filter (x ≤ ·.1) := by
  rw [filter_comm l, filter_comm l', h]

theorem maxBelow_apply (t : Text) (m : Marks) (p : Problem) (x : Nat) (hx : x ≤ p.site) :
    maxBelow (apply t m p).2.masks x = maxBelow m.masks x := by
  rw [maxBelow_low, apply_masks_low t m p x hx, ← maxBelow_low]

theorem inert_upd_equiv {α : Type} (x : Nat) (f f' : Nat → α) (k : Nat) (v : α)
    (h : ∀ q, x ≤ q → f q = f' q) : ∀ q, x ≤ q → upd f k v q = upd f' k v q := by
  intro q hq
  simp only [upd]
  split
  · rfl
  · exact h q hq

theorem change_equiv (t : Text) (x : Nat) (m m' : Marks) (h : Equiv x m m') (p : Problem)
    (hx : x ≤ p.site) :
    (change t m p).1 = (change t m' p).1 ∧
      (change t m p).2.masks.filter (x ≤ ·.1) = (change t m' p).2.masks.filter (x ≤ ·.1) ∧
      (∀ q, x ≤ q → (change t m p).2.inert q = (change t m' p).2.inert q) ∧
      (change t m p).2.stuck = m.stuck ∧ (change t m' p).2.stuck = m'.stuck ∧
      (change t m p).2.count = m.count ∧ (change t m' p).2.count = m'.count := by
  have hm := mask_equiv x m m' h p.site hx
  have hr := maskedRegion_equiv x m m' h p.site hx
  have hi := (h.2.2 p.site hx).1
  refine ⟨?_, ?_, ?_, change_stuck t m p, change_stuck t m' p, change_count t m p, change_count t m' p⟩
  · unfold change
    cases p.fix with
    | remove => simp only [hm]
    | inert => simp only [hi]
    | shrink e =>
      simp only
      rw [hm]
      cases m'.mask p.site <;> rfl
    | add =>
      simp only [hm, hr]
      split <;> (try split) <;> rfl
  · unfold change
    cases p.fix with
    | remove => exact masks_filter x _ _ _ h.1
    | inert => exact masks_filter x _ _ _ h.1
    | shrink e =>
      simp only
      cases ha : m.mask p.site <;> cases hb : m'.mask p.site <;> rw [ha, hb] at hm <;>
        (try simp at hm)
      · exact h.1
      · exact masks_after x p.site hx _ rfl _ _ _ h.1
    | add =>
      simp only
      rw [hm, hr]
      split
      · exact h.1
      · split
        · exact masks_after x p.site hx _ rfl _ _ _ h.1
        · exact h.1
  · intro q hq
    unfold change
    cases p.fix with
    | remove => exact (h.2.2 q hq).1
    | inert => exact inert_upd_equiv x m.inert m'.inert p.site true (fun q hq => (h.2.2 q hq).1) q hq
    | shrink e =>
      simp only
      split <;> split <;> exact (h.2.2 q hq).1
    | add =>
      simp only
      split <;> split <;> (try split) <;> (try split) <;> exact (h.2.2 q hq).1

theorem apply_equiv (t : Text) (x : Nat) (m m' : Marks) (h : Equiv x m m') (p : Problem)
    (hx : x ≤ p.site) : (apply t m p).1 = (apply t m' p).1 ∧ Equiv x (apply t m p).2 (apply t m' p).2 := by
  have hc := (h.2.2 p.site hx).2.2
  have hs := (h.2.2 p.site hx).2.1
  let m1 : Marks := { m with count := upd m.count p.site (m'.count p.site + 1) }
  let m1' : Marks := { m' with count := upd m'.count p.site (m'.count p.site + 1) }
  have h1 : Equiv x m1 m1' := ⟨h.1, h.2.1, fun q hq => ⟨(h.2.2 q hq).1, (h.2.2 q hq).2.1, by
    show upd m.count p.site (m'.count p.site + 1) q = upd m'.count p.site (m'.count p.site + 1) q
    simp only [upd]; split <;> simp_all [(h.2.2 q hq).2.2]⟩⟩
  have hce := change_equiv t x m1 m1' h1 p hx
  have hcore : (applyCore t m p).1 = (applyCore t m' p).1 ∧
      (applyCore t m p).2.masks.filter (x ≤ ·.1) = (applyCore t m' p).2.masks.filter (x ≤ ·.1) ∧
      ∀ q, x ≤ q → (applyCore t m p).2.inert q = (applyCore t m' p).2.inert q := by
    unfold applyCore
    rw [hc]
    split
    · refine ⟨by simp [hs], masks_filter x _ _ _ h.1, fun q hq => (h.2.2 q hq).1⟩
    · dsimp only
      exact ⟨hce.1, hce.2.1, hce.2.2.1⟩
  have hfst : (apply t m p).1 = (apply t m' p).1 := by rw [apply_fst, apply_fst, hcore.1]
  refine ⟨hfst, ?_, ?_, ?_⟩
  · rw [apply_masks, apply_masks]; exact hcore.2.1
  · rw [maxBelow_apply t m p x hx, maxBelow_apply t m' p x hx]; exact h.2.1
  · intro q hq
    refine ⟨?_, ?_, ?_⟩
    · unfold apply
      dsimp only
      rw [hcore.1]
      split
      · simp only [clearAfter]
        split
        · rfl
        · exact hcore.2.2 q hq
      · exact hcore.2.2 q hq
    · rw [apply_stuck, apply_stuck, hc]
      split
      · exact inert_upd_equiv x m.stuck m'.stuck p.site true (fun q hq => (h.2.2 q hq).2.1) q hq
      · exact (h.2.2 q hq).2.1
    · rw [apply_count, apply_count, hc]
      exact inert_upd_equiv x m.count m'.count p.site _ (fun q hq => (h.2.2 q hq).2.2) q hq

end StrataParse.Restart
