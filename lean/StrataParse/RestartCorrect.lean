import StrataParse.RestartRef

namespace StrataParse.Restart

def phaseView (o : Oracle) (t : Text) (m : Marks) (pos upto : Nat) : View :=
  o.parse m (Frontier.start pos) (phaseEnd t upto)

structure CorrectLaws (t : Text) (h : Holes) (o : Oracle) (F : Marks) (valid : Marks → Frontier → Prop) :
    Prop extends PathLaws t h o F where
  uncapped : ∀ m, OnPath t o m → ∀ q, m.stuck q = false
  choose_some : ∀ m f e p, valid m f → f.at_ < t.len →
    chosen t m (o.parse m f e) f.at_ e = some p →
    pmin ((probs t o m).filter (f.at_ ≤ ·.site)) = some p
  choose_none : ∀ m f e, valid m f → f.at_ < t.len →
    chosen t m (o.parse m f e) f.at_ e = none → (e = t.len ∨ (o.parse m f e).leaves ≠ []) →
    ∀ q ∈ probs t o m, f.at_ ≤ q.site → settledAt t (o.parse m f e).leaves (e == t.len) ≤ q.site
  restart_fix : ∀ m f e p, valid m f → f.at_ < t.len →
    chosen t m (o.parse m f e) f.at_ e = some p →
    ∃ f', restartFor o m f e (o.parse m f e).leaves p = some f' ∧
      valid (apply t m p).2 f' ∧ f.at_ ≤ f'.at_ ∧ f'.at_ ≤ p.site
  restart_adv : ∀ m f e k, valid m f → f.at_ < t.len →
    chosen t m (o.parse m f e) f.at_ e = none → e ≠ t.len →
    (o.parse m f e).leaves.length = k + 1 →
    ∃ f', o.restart m f e k = some f' ∧ valid m f' ∧ f.at_ ≤ f'.at_ ∧
      f'.at_ ≤ settledAt t (o.parse m f e).leaves false
  start_valid : ∀ m b, OnPath t o m → (∀ q ∈ probs t o m, b ≤ q.site) → bnd t h o F b → b < t.len →
    valid m (Frontier.start b)
  top_bnd : ∀ m f, valid m f → f.topLevel = true → bnd t h o F f.at_
  phase_b : ∀ m pos upto out, OnPath t o m → bnd t h o F pos → bnd t h o F upto → pos < upto →
    upto ≤ t.len → (∀ q ∈ probs t o m, upto ≤ q.site) →
    cleanAt t pos upto (phaseRoots (phaseView o t m pos upto) upto) = true ∧
    (audit t m (phaseView o t m pos upto).leaves pos upto).any (·.site < upto) = false ∧
    commit t h (phaseRoots (phaseView o t m pos upto) upto) upto true pos out = (upto, out ++ seg t h o F pos upto)
  no_grow : ∀ m pos upto, OnPath t o m → bnd t h o F pos → bnd t h o F upto → pos < upto →
    upto ≤ t.len → (∀ q ∈ probs t o m, upto ≤ q.site) →
    grown t m (phaseView o t m pos upto).leaves = false
  verify_ok : ∀ m pos upto, OnPath t o m → bnd t h o F pos → bnd t h o F upto → pos < upto →
    upto ≤ t.len → (∀ q ∈ probs t o m, upto ≤ q.site) →
    (probe o m pos (phaseEnd t upto) (sitesIn m.inert pos upto)).1 = true

section
variable {t : Text} {h : Holes} {o : Oracle} {F : Marks} {valid : Marks → Frontier → Prop}

def DI (t : Text) (o : Oracle) (valid : Marks → Frontier → Prop) (m0 : Marks) (pos : Nat) (s : DState) : Prop :=
  Good t o s.marks ∧ valid s.marks s.frontier ∧ pos ≤ s.frontier.at_ ∧ s.frontier.at_ ≤ t.len ∧
    (∀ q ∈ probs t o s.marks, s.frontier.at_ ≤ q.site ∧ s.lastFix ≤ q.site) ∧
    ∃ r, s.marks = iter t o m0 r

def UptoOk (t : Text) (h : Holes) (o : Oracle) (F : Marks) (m0 : Marks) (pos : Nat) (m : Marks) (x : Nat) :
    Prop :=
  Good t o m ∧ bnd t h o F x ∧ (∀ q ∈ probs t o m, x ≤ q.site) ∧ x ≤ t.len ∧ pos ≤ x ∧
    ∃ r, m = iter t o m0 r

theorem dstep_correct (laws : CorrectLaws t h o F valid) (target pos : Nat) (m0 : Marks) (s : DState)
    (hd : DI t o valid m0 pos s) :
    (∃ m fed x, dstep t o target s = .inl (.upto m fed x) ∧ UptoOk t h o F m0 pos m x) ∨
      ∃ s', dstep t o target s = .inr s' ∧ DI t o valid m0 pos s' := by
  obtain ⟨hg, hv, hpos, hfl, hpr, r, hr⟩ := hd
  unfold dstep
  dsimp only
  split
  · next hl =>
    left
    exact ⟨_, _, _, rfl, hg, laws.bnd_len, fun q hq => by have := (hpr q hq).1; omega,
      Nat.le_refl _, by omega, r, hr⟩
  · next hl =>
    have hlt : s.frontier.at_ < t.len := by omega
    split
    · next p hp =>
      have hcs := laws.choose_some _ _ _ p hv hlt hp
      rw [filter_all _ _ (fun q hq => (hpr q hq).1)] at hcs
      have hns := next_step laws.toPathLaws _ p hg hcs
      have hpm := pmin_mem _ _ hcs
      obtain ⟨f', hf', hv', hge', hle'⟩ := laws.restart_fix _ _ _ p hv hlt hp
      have hmono := laws.monotone _ p hg.1 hcs
      have hsite := sites_lt laws.toPathLaws _ hg p hpm
      have hiter : (apply t s.marks p).2 = iter t o m0 (r + 1) := by rw [hns.2.1, hr]; rfl
      split
      · next hl => exfalso; have := (hpr p hpm).2; omega
      · rw [hf']
        simp only
        rw [ite_eq_right_of_eq_false _ _ (by simp [hns.1])]
        rw [ite_eq_right_of_eq_false _ _ (by simp [laws.uncapped _ hns.2.2.1])]
        split
        · next hc =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          left
          exact ⟨_, _, _, rfl, hns.2.2, laws.top_bnd _ _ hv' hc.1,
            fun q hq => by have := hmono q hq; omega, by omega, by omega, r + 1, hiter⟩
        · right
          refine ⟨_, rfl, hns.2.2, hv', by simp; omega, by simp; omega, ?_, r + 1, hiter⟩
          intro q hq
          have := hmono q hq
          simp only
          omega
    · next hp =>
      have hcn := laws.choose_none _ _ _ hv hlt hp
      split
      · next he =>
        left
        refine ⟨_, _, _, rfl, hg, laws.bnd_len, fun q hq => ?_, Nat.le_refl _, by omega, r, hr⟩
        have := hcn (Or.inl (by simpa using he)) q hq (hpr q hq).1
        simp only [he] at this
        unfold settledAt at this
        split at this <;> simp_all
      · next he =>
        have hne : windowEnd t s.frontier.at_ s.width s.reach ≠ t.len := by simpa using he
        split
        · right
          exact ⟨_, rfl, hg, hv, hpos, hfl, hpr, r, hr⟩
        · next k hk =>
          obtain ⟨f', hf', hv', hge', hle'⟩ := laws.restart_adv _ _ _ k hv hlt hp hne hk
          have hset : settledAt t (o.parse s.marks s.frontier (windowEnd t s.frontier.at_ s.width s.reach)).leaves false
              ≤ t.len := by
            unfold settledAt
            split
            · next l hl =>
              have := laws.term.leaves_in _ _ _ l (List.mem_of_getLast? hl)
              have := laws.term.text.lineStart_le l.start
              simp only [Bool.false_eq_true, ite_false]
              omega
            · exact Nat.le_refl _
          have hge : ∀ q ∈ probs t o s.marks, f'.at_ ≤ q.site := by
            intro q hq
            have := hcn (Or.inr (by intro h; rw [h] at hk; simp at hk)) q hq (hpr q hq).1
            have hf : (windowEnd t s.frontier.at_ s.width s.reach == t.len) = false := by simpa using hne
            rw [hf] at this
            omega
          rw [hf']
          simp only
          split
          · split
            · next hc =>
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
              left
              exact ⟨_, _, _, rfl, hg, laws.top_bnd _ _ hv' hc.1, hge, by omega, by omega, r, hr⟩
            · right
              refine ⟨_, rfl, hg, hv', by simp; omega, by simp; omega, ?_, r, hr⟩
              intro q hq
              exact ⟨hge q hq, (hpr q hq).2⟩
          · right
            exact ⟨_, rfl, hg, hv, hpos, hfl, hpr, r, hr⟩

theorem decide_correct (laws : CorrectLaws t h o F valid) (target pos : Nat) (m0 : Marks) :
    ∀ n s, DI t o valid m0 pos s →
      decide t o target n s = .fuel ∨
        ∃ m fed x, decide t o target n s = .upto m fed x ∧ UptoOk t h o F m0 pos m x := by
  intro n
  induction n with
  | zero => intro s _; left; rfl
  | succ n ih =>
    intro s hd
    simp only [decide]
    rcases dstep_correct laws target pos m0 s hd with ⟨m, fed, x, hs, hu⟩ | ⟨s', hs, hd'⟩
    · rw [hs]; right; exact ⟨m, fed, x, rfl, hu⟩
    · rw [hs]; exact ih s' hd'

def RI (t : Text) (h : Holes) (o : Oracle) (F : Marks) (s : PState) : Prop :=
  Good t o s.marks ∧ Above s.pos s.marks ∧ bnd t h o F s.pos ∧ s.pos ≤ t.len ∧
    (∀ q ∈ probs t o s.marks, s.pos ≤ q.site) ∧ s.out = seg t h o F 0 s.pos ∧ s.fallbacks = 0 ∧ 1 ≤ s.window

theorem good_keys (m : Marks) (hg : Good t o m) : KeysLe t.len m :=
  fun e he => Nat.le_of_lt (hg.2.2 e he)

theorem sitesIn_false (f : Nat → Bool) (hf : ∀ q, f q = false) (lo hi : Nat) : sitesIn f lo hi = [] := by
  unfold sitesIn
  apply List.filter_eq_nil_iff.mpr
  intro q _
  simp [hf q]

theorem phaseB_correct (laws : CorrectLaws t h o F valid) (s : PState) (m : Marks) (fed x : Nat)
    (hr : RI t h o F s) (hu : UptoOk t h o F s.marks s.pos m x) (hpx : s.pos < x) :
    ∃ s', phaseB t h o s m fed x = .inl s' ∧ RI t h o F s' := by
  obtain ⟨hg, hab, hb, hle, hpr, hout, hfb, hw⟩ := hr
  obtain ⟨hg', hbx, hpx', hxl, _, r, hrm⟩ := hu
  have hpb := laws.phase_b m s.pos x s.out hg'.1 hb hbx hpx hxl hpx'
  have hng := laws.no_grow m s.pos x hg'.1 hb hbx hpx hxl hpx'
  have hvo := laws.verify_ok m s.pos x hg'.1 hb hbx hpx hxl hpx'
  have hst := sitesIn_false m.stuck (laws.uncapped m hg'.1) s.pos x
  have hcheck : checksPass t m (phaseView o t m s.pos x) s.pos x = true := by
    unfold checksPass
    simp only [hpb.1, hpb.2.1, hng, hst, Bool.not_false, Bool.and_true, List.isEmpty_nil]
  unfold phaseB
  dsimp only
  unfold phaseView at hcheck hpb hvo
  rw [ite_eq_right_of_eq_false _ _ (by simp [hcheck])]
  rw [ite_eq_right_of_eq_false _ _ (by simp [hvo])]
  rw [hpb.2.2]
  refine ⟨_, rfl, ?_⟩
  have hab' : Above x s.marks := above_mono _ _ _ (Nat.le_of_lt hpx) hab
  obtain ⟨i, hir, hres, habi, hlow⟩ := cut_path t o laws.monotone s.marks x hg.1 hab' r
  have hrest : restore m s.marks x = iter t o s.marks i := by
    rw [restore_saved _ _ _ hab', hrm, hres]
  refine ⟨?_, ?_, hbx, hxl, ?_, ?_, hfb, hw⟩
  · simp only; rw [hrest]; exact good_iter laws.toPathLaws _ hg i
  · simp only; rw [hrest]; exact habi
  · simp only
    rw [hrest]
    by_cases hlt : i < r
    · exact (hlow hlt).1
    · have : i = r := by omega
      rw [this, ← hrm]
      exact hpx'
  · simp only
    rw [hout]
    exact laws.chunk s.pos x hb hbx (Nat.le_of_lt hpx)

theorem fill_correct (laws : CorrectLaws t h o F valid) (n : Nat) (s s' : PState)
    (hr : RI t h o F s) (hpos : s.pos < t.len) (hf : fill t h o n s = some s') : RI t h o F s' := by
  have hdi : DI t o valid s.marks s.pos ⟨s.marks, s.fed, Frontier.start s.pos, 0, s.pos, s.pos⟩ :=
    ⟨hr.1, laws.start_valid _ _ hr.1.1 hr.2.2.2.2.1 hr.2.2.1 hpos, Nat.le_refl _,
      by simp [Frontier.start]; omega, fun q hq => ⟨hr.2.2.2.2.1 q hq, hr.2.2.2.2.1 q hq⟩, 0, rfl⟩
  unfold fill at hf
  dsimp only at hf
  rcases decide_correct laws (s.pos + s.window) s.pos s.marks n _ hdi with hd | ⟨m, fed, x, hd, hu⟩
  · rw [hd] at hf; cases hf
  · rw [hd] at hf
    dsimp only at hf
    have hok := decide_ok t o laws.term (s.pos + s.window) n _
      ⟨good_keys _ hr.1, Nat.le_of_lt hpos⟩ (by rw [hd]; simp)
    rw [hd] at hok
    have hpx : s.pos < x := by
      have := hr.2.2.2.2.2.2.2
      rcases hok.2 with h1 | h1 <;> omega
    obtain ⟨s'', hpb, hri⟩ := phaseB_correct laws s m fed x hr hu hpx
    rw [hpb] at hf
    cases hf
    exact hri

theorem run_correct (laws : CorrectLaws t h o F valid) :
    ∀ n s x, RI t h o F s → run t h o n s = some x → RI t h o F x ∧ t.len ≤ x.pos := by
  intro n
  induction n with
  | zero => intro s x _ h; simp [run] at h
  | succ n ih =>
    intro s x hr hx
    simp only [run] at hx
    split at hx
    · next hl => cases hx; exact ⟨hr, hl⟩
    · next hl =>
      split at hx
      · cases hx
      · next y hy =>
        exact ih y x (fill_correct laws n s y hr (by omega) hy) hx

theorem restart_matches_sequential (laws : CorrectLaws t h o F valid)
    (w w' n n' : Nat) (x y : PState) (hw : 1 ≤ w) (hw' : t.len ≤ w')
    (hx : run t h o n ⟨0, w, emptyMarks, 0, [], 0, 0⟩ = some x)
    (hy : fillSeq t h o n' ⟨0, w', emptyMarks, 0, [], 0, 0⟩ = some y) :
    x.out = y.out ∧ x.fallbacks = 0 := by
  have hri : RI t h o F ⟨0, w, emptyMarks, 0, [], 0, 0⟩ :=
    ⟨good_empty t o, above_empty 0, bnd_zero t h o F, Nat.zero_le _, fun q _ => Nat.zero_le _,
      (seg_nil t h o F).symm, rfl, hw⟩
  obtain ⟨hrx, hlx⟩ := run_correct laws n _ x hri hx
  obtain ⟨_, _, _, hle, _, hout, hfb, _⟩ := hrx
  have hpos : x.pos = t.len := by omega
  refine ⟨?_, hfb⟩
  rw [hout, hpos, reference_correct laws.toPathLaws n' _ y (good_empty t o) rfl hw' rfl hy, laws.ref_seg]

end

end StrataParse.Restart
