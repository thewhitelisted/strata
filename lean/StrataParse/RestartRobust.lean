import StrataParse.RestartEquiv

namespace StrataParse.Restart

def Settles (t : Text) (o : Oracle) (m : Marks) (pos w : Nat) : Prop :=
  seqComplete t (o.parse m (Frontier.start pos) (seqEnd t pos w)) (seqEnd t pos w) ≠ 0 ∨
    seqEnd t pos w = t.len

def ExactPre (t : Text) (h : Holes) (o : Oracle) (F : Marks) (m : Marks) (pos w : Nat) : Prop :=
  OnPath t o m ∧ bnd t h o F pos ∧ (∀ q ∈ probs t o m, pos ≤ q.site) ∧ pos < t.len ∧ Settles t o m pos w

def xview (o : Oracle) (t : Text) (m : Marks) (pos w : Nat) : View := o.parse m (Frontier.start pos) (seqEnd t pos w)

def xcomplete (o : Oracle) (t : Text) (m : Marks) (pos w : Nat) : Nat :=
  seqComplete t (xview o t m pos w) (seqEnd t pos w)

def xsettle (o : Oracle) (t : Text) (m : Marks) (pos w : Nat) : Option Problem :=
  settle t m (xview o t m pos w) (xcomplete o t m pos w) pos (seqEnd t pos w)

structure RobustLaws (t : Text) (h : Holes) (o : Oracle) (F : Marks) : Prop extends PathLaws t h o F where
  skip_ge : ∀ p, p ≤ t.skip p
  restart_le : ∀ m f e k f', o.restart m f e k = some f' → f'.at_ ≤ t.len
  parse_local : ∀ m m' pos e, Equiv pos m m' →
    o.parse m (Frontier.start pos) e = o.parse m' (Frontier.start pos) e ∧
      ∀ l ∈ (o.parse m (Frontier.start pos) e).leaves, pos ≤ l.start
  exact_settle : ∀ m pos w, ExactPre t h o F m pos w →
    (∀ p, xsettle o t m pos w = some p → pmin (probs t o m) = some p) ∧
      (xsettle o t m pos w = none →
        ∀ q ∈ probs t o m, seqUpto t (xview o t m pos w) (xcomplete o t m pos w) ≤ q.site)
  exact_commit : ∀ m pos w out, ExactPre t h o F m pos w → xsettle o t m pos w = none →
    let c := commit t h ((xview o t m pos w).roots.take (xcomplete o t m pos w))
      (seqUpto t (xview o t m pos w) (xcomplete o t m pos w)) false pos out
    c.2 = out ++ seg t h o F pos c.1 ∧ bnd t h o F c.1 ∧ pos < c.1 ∧
      c.1 ≤ seqUpto t (xview o t m pos w) (xcomplete o t m pos w)
  exact_keep : ∀ m pos w out p r, ExactPre t h o F m pos w → xsettle o t m pos w = some p →
    (apply t m p).1 = true →
    0 < keepCount t ((xview o t m pos w).roots.take (xcomplete o t m pos w)) p.site →
    ((xview o t m pos w).roots.take (xcomplete o t m pos w))[keepCount t
      ((xview o t m pos w).roots.take (xcomplete o t m pos w)) p.site]? = some r →
    let c := commit t h (((xview o t m pos w).roots.take (xcomplete o t m pos w)).take
      (keepCount t ((xview o t m pos w).roots.take (xcomplete o t m pos w)) p.site))
      (t.lineStart r.start) false pos out
    c.2 = out ++ seg t h o F pos c.1 ∧ bnd t h o F c.1 ∧ pos ≤ c.1 ∧ c.1 ≤ p.site
  check_ref : ∀ s m fed upto mp s', OnPath t o mp → Equiv s.pos s.marks mp →
    (∀ q ∈ probs t o mp, s.pos ≤ q.site) → bnd t h o F s.pos → s.pos < upto → upto ≤ t.len →
    phaseB t h o s m fed upto = .inl s' →
    s'.out = s.out ++ seg t h o F s.pos upto ∧ bnd t h o F upto ∧ s'.pos = upto ∧
      ∃ mq, OnPath t o mq ∧ (∀ q ∈ probs t o mq, upto ≤ q.site) ∧ Equiv upto s'.marks mq

section
variable {t : Text} {h : Holes} {o : Oracle} {F : Marks}

def XI (t : Text) (h : Holes) (o : Oracle) (F : Marks) (s : PState) : Prop :=
  s.pos ≤ t.len ∧ bnd t h o F s.pos ∧ s.out = seg t h o F 0 s.pos ∧ 1 ≤ s.window ∧
    ∃ mp, OnPath t o mp ∧ Equiv s.pos s.marks mp ∧ ∀ q ∈ probs t o mp, s.pos ≤ q.site

def Deg (t : Text) (h : Holes) (o : Oracle) (F : Marks) (s : PState) : Prop :=
  s.pos = t.len ∧ ∃ u, u < t.len ∧ bnd t h o F u ∧ s.out = seg t h o F 0 u ++ [.unrendered u t.len]

theorem onPath_good (laws : PathLaws t h o F) (m : Marks) (hm : OnPath t o m) : Good t o m := by
  obtain ⟨k, rfl⟩ := hm
  exact good_iter laws emptyMarks (good_empty t o) k

theorem unrender_deg (s : PState) (hpos : s.pos < t.len) (hb : bnd t h o F s.pos)
    (ho : s.out = seg t h o F 0 s.pos) : Deg t h o F (unrender t s) :=
  ⟨rfl, s.pos, hpos, hb, by simp only [unrender, ho]⟩

theorem settle_equiv (laws : RobustLaws t h o F) (m m' : Marks) (pos e : Nat) (heq : Equiv pos m m')
    (v : View) (hl : ∀ l ∈ v.leaves, pos ≤ l.start) (hr : ∀ r ∈ v.roots, pos ≤ r.start) (complete : Nat) :
    settle t m v complete pos e = settle t m' v complete pos e := by
  have hskip : ∀ l ∈ v.leaves, pos ≤ t.skip l.start :=
    fun l hm => Nat.le_trans (hl l hm) (laws.skip_ge _)
  unfold settle boundary
  rw [audit_equiv t pos m m' heq _ hskip pos e (Nat.le_refl _)]
  congr 3
  split
  · next r hr' =>
    split
    · next k _ =>
      rw [auditLeaf_equiv t pos m m' heq ⟨r.start, k⟩
        (Nat.le_trans (hr r (List.mem_of_getElem? hr')) (laws.skip_ge _))]
    · rfl
  · rfl

theorem xstep_robust (laws : RobustLaws t h o F) (s : PState) (w : Nat) (hx : XI t h o F s)
    (hpos : s.pos < t.len) :
    (∃ s', xstep t h o s w = .inl s' ∧ Deg t h o F s') ∨
      ∃ s' w', xstep t h o s w = .inr (s', w') ∧ XI t h o F s' := by
  obtain ⟨hle, hb, ho, hw, mp, hmp, heq, hpr⟩ := hx
  have hgood := onPath_good laws.toPathLaws mp hmp
  have hpl := laws.parse_local s.marks mp s.pos (seqEnd t s.pos w) heq
  have hleaves : ∀ l ∈ (o.parse mp (Frontier.start s.pos) (seqEnd t s.pos w)).leaves, s.pos ≤ l.start := by
    rw [← hpl.1]; exact hpl.2
  have hroots : ∀ r ∈ (o.parse mp (Frontier.start s.pos) (seqEnd t s.pos w)).roots, s.pos ≤ r.start :=
    fun r hr => (laws.term.roots_in mp s.pos _ r hr).1
  unfold xstep
  split
  · exact Or.inl ⟨_, rfl, unrender_deg s hpos hb ho⟩
  · dsimp only
    rw [hpl.1]
    split
    · right
      exact ⟨_, _, rfl, hle, hb, ho, hw, mp, hmp, heq, hpr⟩
    · next hc =>
      split
      · exact Or.inl ⟨_, rfl, unrender_deg _ hpos hb ho⟩
      · rw [settle_equiv laws s.marks mp s.pos _ heq _ hleaves hroots]
        have hpre : ExactPre t h o F mp s.pos w := ⟨hmp, hb, hpr, hpos, by
          unfold Settles
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', not_and] at hc
          by_cases h0 : seqComplete t (o.parse mp (Frontier.start s.pos) (seqEnd t s.pos w)) (seqEnd t s.pos w) = 0
          · right; simpa using hc h0
          · left; exact h0⟩
        have hes := laws.exact_settle mp s.pos w hpre
        simp only [xsettle, xcomplete, xview] at hes
        split
        · next p hp =>
          have hpm := hes.1 p hp
          have hns := next_step laws.toPathLaws mp p hgood hpm
          have hae := apply_equiv t s.pos s.marks mp heq p (hpr p (pmin_mem _ _ hpm))
          have hmono := laws.monotone mp p hmp hpm
          have hok : (apply t s.marks p).1 = true := by rw [hae.1]; exact hns.1
          have hpath' : OnPath t o (apply t mp p).2 := by
            rw [hns.2.1]; exact (good_iter laws.toPathLaws mp hgood 1).1
          have hsp := hpr p (pmin_mem _ _ hpm)
          have hsl := sites_lt laws.toPathLaws mp hgood p (pmin_mem _ _ hpm)
          rw [ite_eq_left_of_eq_true _ _ (by simpa using hok)]
          right
          refine ⟨_, _, rfl, ?_⟩
          split
          · next r hr =>
            split
            · next hk =>
              have hkp := laws.exact_keep mp s.pos w s.out p r hpre
                (by simp only [xsettle, xcomplete, xview]; exact hp) hns.1
                (by simp only [xcomplete, xview]; exact hk)
                (by simp only [xcomplete, xview]; exact hr)
              simp only [xcomplete, xview] at hkp
              obtain ⟨hout, hbu, hge, hlep⟩ := hkp
              refine ⟨by simp only; omega, hbu, ?_, hw, (apply t mp p).2, hpath',
                equiv_mono _ _ _ _ hge hae.2, fun q hq => by have := hmono q hq; simp only; omega⟩
              have hch := laws.chunk _ _ hb hbu hge
              rw [← ho] at hch
              simp only
              rw [hout]
              exact hch
            · exact ⟨hle, hb, ho, hw, (apply t mp p).2, hpath', hae.2,
                fun q hq => by have := hmono q hq; simp only; omega⟩
          · exact ⟨hle, hb, ho, hw, (apply t mp p).2, hpath', hae.2,
              fun q hq => by have := hmono q hq; simp only; omega⟩
        · next hp =>
          right
          have hcm := laws.exact_commit mp s.pos w s.out hpre (by simp only [xsettle, xcomplete, xview]; exact hp)
          simp only [xcomplete, xview] at hcm
          obtain ⟨hout, hbu, hgt, hup⟩ := hcm
          have hnone := hes.2 hp
          have hupl : seqUpto t (o.parse mp (Frontier.start s.pos) (seqEnd t s.pos w))
              (seqComplete t (o.parse mp (Frontier.start s.pos) (seqEnd t s.pos w)) (seqEnd t s.pos w))
              ≤ t.len := by
            unfold seqUpto
            split
            · next r hr =>
              have := laws.term.roots_in mp s.pos _ r (List.mem_of_getElem? hr)
              have := laws.term.text.lineStart_le r.start
              omega
            · exact Nat.le_refl _
          refine ⟨_, _, rfl, by simp only; omega, hbu, ?_, hw, mp, hmp,
            equiv_mono _ _ _ _ (Nat.le_of_lt hgt) heq, fun q hq => by have := hnone q hq; simp only; omega⟩
          have hch := laws.chunk _ _ hb hbu (Nat.le_of_lt hgt)
          rw [← ho] at hch
          simp only
          rw [hout]
          exact hch

def LowEq (x : Nat) (a b : Marks) : Prop :=
  a.masks.filter (·.1 < x) = b.masks.filter (·.1 < x) ∧
    ∀ q, q < x → a.inert q = b.inert q ∧ a.stuck q = b.stuck q ∧ a.count q = b.count q

theorem lowEq_trans (x : Nat) (a b c : Marks) (h1 : LowEq x a b) (h2 : LowEq x b c) : LowEq x a c :=
  ⟨h1.1.trans h2.1, fun q hq => ⟨(h1.2 q hq).1.trans (h2.2 q hq).1, (h1.2 q hq).2.1.trans (h2.2 q hq).2.1,
    (h1.2 q hq).2.2.trans (h2.2 q hq).2.2⟩⟩

theorem lowEq_apply (x : Nat) (m : Marks) (p : Problem) (hx : x ≤ p.site) : LowEq x (apply t m p).2 m := by
  refine ⟨apply_masks_low t m p x hx, fun q hq => ⟨apply_inert_low t m p q (by omega), ?_, ?_⟩⟩
  · rw [apply_stuck]; split <;> simp [upd, show q ≠ p.site by omega]
  · rw [apply_count]; simp [upd, show q ≠ p.site by omega]

theorem restore_equiv (x : Nat) (d m0 : Marks) (h : LowEq x d m0) : Equiv x (restore d m0 x) m0 := by
  have hlow : ∀ l : List (Nat × Mask), (l.filter (·.1 < x)).filter (x ≤ ·.1) = [] := by
    intro l
    apply List.filter_eq_nil_iff.mpr
    intro e he
    have := (List.mem_filter.mp he).2
    simp at this ⊢
    omega
  have hhigh : ∀ l : List (Nat × Mask), (l.filter (x ≤ ·.1)).filter (x ≤ ·.1) = l.filter (x ≤ ·.1) := by
    intro l
    rw [List.filter_filter]
    apply List.filter_congr
    intro e _
    simp
  have hhl : ∀ l : List (Nat × Mask), (l.filter (x ≤ ·.1)).filter (·.1 < x) = [] := by
    intro l
    apply List.filter_eq_nil_iff.mpr
    intro e he
    have := (List.mem_filter.mp he).2
    simp at this ⊢
    omega
  have hll : ∀ l : List (Nat × Mask), (l.filter (·.1 < x)).filter (·.1 < x) = l.filter (·.1 < x) := by
    intro l
    rw [List.filter_filter]
    apply List.filter_congr
    intro e _
    simp
  refine ⟨?_, ?_, fun q hq => ?_⟩
  · simp only [restore, List.filter_append, hlow, hhigh, List.nil_append]
  · rw [maxBelow_low, maxBelow_low m0.masks]
    simp only [restore, List.filter_append, hhl, hll, List.append_nil, h.1]
  · simp [restore, show ¬q < x by omega]

def DLow (len x : Nat) (m0 : Marks) (d : DState) : Prop :=
  LowEq x d.marks m0 ∧ x ≤ d.lastFix ∧ d.frontier.at_ ≤ len

def OutLow (len x : Nat) (m0 : Marks) : DOut → Prop
  | .fuel => True
  | .fail m _ => LowEq x m m0
  | .upto m _ u => LowEq x m m0 ∧ u ≤ len

theorem restartFor_le (hr : ∀ m f e k f', o.restart m f e k = some f' → f'.at_ ≤ t.len)
    (m : Marks) (f : Frontier) (e : Nat) (leaves : List Leaf) (p : Problem) (f' : Frontier)
    (hf : f.at_ ≤ t.len) (h : restartFor o m f e leaves p = some f') : f'.at_ ≤ t.len := by
  unfold restartFor at h
  split at h
  · exact hr _ _ _ _ _ h
  · cases h; exact hf

theorem dstep_low (hr : ∀ m f e k f', o.restart m f e k = some f' → f'.at_ ≤ t.len)
    (target x : Nat) (m0 : Marks) (d : DState) (hd : DLow t.len x m0 d) :
    (∃ out, dstep t o target d = .inl out ∧ OutLow t.len x m0 out) ∨
      ∃ d', dstep t o target d = .inr d' ∧ DLow t.len x m0 d' := by
  obtain ⟨hl, hf, hat⟩ := hd
  unfold dstep
  dsimp only
  split
  · exact Or.inl ⟨_, rfl, hl, Nat.le_refl _⟩
  · split
    · next p hp =>
      split
      · exact Or.inl ⟨_, rfl, hl⟩
      · next hlt =>
        have hpx : x ≤ p.site := by omega
        have ha := lowEq_trans x _ _ _ (lowEq_apply (t := t) x d.marks p hpx) hl
        split
        · exact Or.inl ⟨_, rfl, hl⟩
        · next f hrf =>
          have hfl := restartFor_le hr _ _ _ _ _ _ hat hrf
          split
          · exact Or.inl ⟨_, rfl, ha⟩
          · split
            · exact Or.inl ⟨_, rfl, ha⟩
            · split
              · exact Or.inl ⟨_, rfl, ha, hfl⟩
              · exact Or.inr ⟨_, rfl, ha, hpx, hfl⟩
    · split
      · exact Or.inl ⟨_, rfl, hl, Nat.le_refl _⟩
      · split
        · exact Or.inr ⟨_, rfl, hl, hf, hat⟩
        · split
          · exact Or.inl ⟨_, rfl, hl⟩
          · next nx hnx =>
            have hnl := hr _ _ _ _ _ hnx
            split
            · split
              · exact Or.inl ⟨_, rfl, hl, hnl⟩
              · exact Or.inr ⟨_, rfl, hl, hf, hnl⟩
            · exact Or.inr ⟨_, rfl, hl, hf, hat⟩

theorem decide_low (hr : ∀ m f e k f', o.restart m f e k = some f' → f'.at_ ≤ t.len)
    (target x : Nat) (m0 : Marks) :
    ∀ n d, DLow t.len x m0 d → OutLow t.len x m0 (decide t o target n d) := by
  intro n
  induction n with
  | zero => intro d _; trivial
  | succ n ih =>
    intro d hd
    simp only [decide]
    rcases dstep_low (t := t) (o := o) hr target x m0 d hd with ⟨out, hs, ho⟩ | ⟨d', hs, hd'⟩
    · rw [hs]; exact ho
    · rw [hs]; exact ih d' hd'

theorem xstep_window (s : PState) (w : Nat) :
    (∀ s', xstep t h o s w = .inl s' → s'.window = s.window) ∧
      ∀ s' w', xstep t h o s w = .inr (s', w') → s'.window = s.window := by
  unfold xstep
  constructor
  · intro s' hs
    split at hs
    · cases hs; rfl
    · dsimp only at hs
      split at hs
      · cases hs
      · split at hs
        · cases hs; rfl
        · split at hs
          · split at hs <;> cases hs
          · cases hs
  · intro s' w' hs
    split at hs
    · cases hs
    · dsimp only at hs
      split at hs
      · cases hs; rfl
      · split at hs
        · cases hs
        · split at hs
          · split at hs <;> cases hs <;> rfl
          · cases hs; rfl

theorem phaseB_window (s : PState) (m : Marks) (fed upto : Nat) (y : PState)
    (hb : phaseB t h o s m fed upto = .inl y) : y.window = s.window := by
  unfold phaseB at hb
  dsimp only at hb
  split at hb
  · cases hb
  · split at hb
    · cases hb
    · injection hb with hb
      rw [← hb]

theorem fillExact_robust (laws : RobustLaws t h o F) (target : Nat) :
    ∀ n s w s', XI t h o F s → fillExact t h o target n s w = some s' → XI t h o F s' ∨ Deg t h o F s' := by
  intro n
  induction n with
  | zero => intro s w s' _ h; simp [fillExact] at h
  | succ n ih =>
    intro s w s' hx hf
    simp only [fillExact] at hf
    split at hf
    · cases hf; exact Or.inl hx
    · next hd =>
      have hpos : s.pos < t.len := by simp at hd; omega
      rcases xstep_robust laws s w hx hpos with ⟨x, hs, hdeg⟩ | ⟨x, w', hs, hx'⟩
      · rw [hs] at hf; cases hf; exact Or.inr hdeg
      · rw [hs] at hf; exact ih x w' s' hx' hf

theorem fill_robust (laws : RobustLaws t h o F) (n : Nat) (s s' : PState) (hx : XI t h o F s)
    (hpos : s.pos < t.len) (hf : fill t h o n s = some s') : XI t h o F s' ∨ Deg t h o F s' := by
  obtain ⟨hle, hb, ho, hw, mp, hmp, heq, hpr⟩ := hx
  have hexact : ∀ m fed, LowEq s.pos m s.marks →
      fillExact t h o (s.pos + s.window) n
        { s with marks := restore m s.marks s.pos, fed := fed, fallbacks := s.fallbacks + 1 } s.window = some s' →
      XI t h o F s' ∨ Deg t h o F s' := by
    intro m fed hm hfe
    apply fillExact_robust laws _ n _ _ s' _ hfe
    exact ⟨hle, hb, ho, hw, mp, hmp, equiv_trans _ _ _ _ (restore_equiv _ _ _ hm) heq, hpr⟩
  have hlow := decide_low (t := t) (o := o) laws.restart_le (s.pos + s.window) s.pos s.marks n
    ⟨s.marks, s.fed, Frontier.start s.pos, 0, s.pos, s.pos⟩
    ⟨⟨rfl, fun _ _ => ⟨rfl, rfl, rfl⟩⟩, Nat.le_refl _, hle⟩
  unfold fill at hf
  dsimp only at hf
  cases hd : decide t o (s.pos + s.window) n ⟨s.marks, s.fed, Frontier.start s.pos, 0, s.pos, s.pos⟩ with
  | fuel => rw [hd] at hf; cases hf
  | fail m fed =>
    rw [hd] at hf hlow
    dsimp only at hf
    exact hexact m fed hlow hf
  | upto m fed upto =>
    rw [hd] at hf hlow
    dsimp only at hf
    have hkeys : KeysLe t.len s.marks := by
      intro e he
      by_cases hlt : e.1 < s.pos
      · omega
      · have hin : e ∈ s.marks.masks.filter (s.pos ≤ ·.1) := List.mem_filter.mpr ⟨he, by simp; omega⟩
        rw [heq.1] at hin
        exact Nat.le_of_lt ((onPath_good laws.toPathLaws mp hmp).2.2 e (List.mem_filter.mp hin).1)
    have hok := decide_ok t o laws.term (s.pos + s.window) n _ ⟨hkeys, Nat.le_of_lt hpos⟩ (by rw [hd]; simp)
    rw [hd] at hok
    have hpx : s.pos < upto := by rcases hok.2 with h1 | h1 <;> omega
    cases hpb : phaseB t h o s m fed upto with
    | inl y =>
      rw [hpb] at hf
      injection hf with hf
      subst hf
      obtain ⟨hout, hbu, hpu, mq, hmq, hprq, heqq⟩ :=
        laws.check_ref s m fed upto mp y hmp heq hpr hb hpx hlow.2 hpb
      have hul := hlow.2
      left
      have hch := laws.chunk _ _ hb hbu (Nat.le_of_lt hpx)
      rw [← ho] at hch
      refine ⟨by omega, by rw [hpu]; exact hbu, ?_, by rw [phaseB_window s m fed upto y hpb]; exact hw,
        mq, hmq, by rw [hpu]; exact heqq, by rw [hpu]; exact hprq⟩
      rw [hout, hpu]
      exact hch
    | inr fed' =>
      rw [hpb] at hf
      exact hexact m fed' hlow.1 hf

theorem run_robust (laws : RobustLaws t h o F) :
    ∀ n s x, (XI t h o F s ∨ Deg t h o F s) → run t h o n s = some x →
      (XI t h o F x ∨ Deg t h o F x) ∧ t.len ≤ x.pos := by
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
        have hxs : XI t h o F s := by
          rcases hr with hr | hr
          · exact hr
          · exact absurd (by rw [hr.1]; exact Nat.le_refl _) hl
        exact ih y x (fill_robust laws n s y hxs (by omega) hy) hx

theorem output_exact_without_restart_laws (laws : RobustLaws t h o F)
    (w w' n n' : Nat) (x y : PState) (hw : 1 ≤ w) (hw' : t.len ≤ w')
    (hx : run t h o n ⟨0, w, emptyMarks, 0, [], 0, 0⟩ = some x)
    (hy : fillSeq t h o n' ⟨0, w', emptyMarks, 0, [], 0, 0⟩ = some y) :
    x.out = y.out ∨
      ∃ u, u < t.len ∧ bnd t h o F u ∧ x.out = seg t h o F 0 u ++ [.unrendered u t.len] := by
  have hstart : XI t h o F ⟨0, w, emptyMarks, 0, [], 0, 0⟩ :=
    ⟨Nat.zero_le _, bnd_zero t h o F, (seg_nil t h o F).symm, hw, emptyMarks, ⟨0, rfl⟩,
      equiv_refl 0 emptyMarks, fun q _ => Nat.zero_le _⟩
  obtain ⟨hfin, hlen⟩ := run_robust laws n _ x (Or.inl hstart) hx
  have hy' := reference_correct laws.toPathLaws n' _ y (good_empty t o) rfl hw' rfl hy
  rcases hfin with ⟨hle, _, hout, _⟩ | ⟨_, hdeg⟩
  · left
    rw [hout, hy', laws.ref_seg, show x.pos = t.len by omega]
  · right
    exact hdeg

end

end StrataParse.Restart
