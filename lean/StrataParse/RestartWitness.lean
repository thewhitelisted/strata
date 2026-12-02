import StrataParse.RestartWrong
import StrataParse.RestartRobust

namespace StrataParse.Restart

def oneRoot : List Blk := [.root 0 6 0]

theorem iter_empty (t : Text) (o : Oracle) (hp : probs t o emptyMarks = []) :
    ∀ k, iter t o emptyMarks k = emptyMarks := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => simp only [iter, ih, next, hp, pmin]

theorem onPath_empty (t : Text) (o : Oracle) (hp : probs t o emptyMarks = []) (m : Marks)
    (hm : OnPath t o m) : m = emptyMarks := by
  obtain ⟨k, rfl⟩ := hm
  exact iter_empty t o hp k

theorem seg_one (t : Text) (o : Oracle) (hr : refOut t noHoles o emptyMarks = oneRoot) (a b : Nat) :
    seg t noHoles o emptyMarks a b = if a = 0 ∧ 0 < b then oneRoot else [] := by
  unfold seg
  rw [hr]
  by_cases ha : a = 0 <;> by_cases hb : 0 < b <;> simp [oneRoot, Blk.start, ha, hb] <;> omega

theorem bnd_one (t : Text) (o : Oracle) (hr : refOut t noHoles o emptyMarks = oneRoot) (b : Nat) :
    bnd t noHoles o emptyMarks b ↔ b = 0 ∨ 6 ≤ b := by
  unfold bnd
  rw [hr]
  simp only [oneRoot, List.mem_singleton, forall_eq, Blk.start, Blk.stop]
  omega

theorem one_path (t : Text) (o : Oracle) (hterm : TermLaws t o) (hlen : t.len = 6)
    (hp : probs t o emptyMarks = []) (hr : refOut t noHoles o emptyMarks = oneRoot)
    (hfirst : ∀ l ∈ (full t o emptyMarks).leaves, l.kind ≠ .other → t.skip l.start < t.len) :
    PathLaws t noHoles o emptyMarks where
  term := hterm
  fixpoint := ⟨⟨0, rfl⟩, hp⟩
  first_lt := by
    intro m hm
    rw [onPath_empty t o hp m hm]
    exact hfirst
  monotone := by
    intro m p hm hpm
    rw [onPath_empty t o hp m hm, hp] at hpm
    cases hpm
  html_cover := by
    intro m p hm hpm
    rw [onPath_empty t o hp m hm, hp] at hpm
    cases hpm
  bnd_len := (bnd_one t o hr _).mpr (Or.inr (by omega))
  chunk := by
    intro a b ha hb hab
    rw [bnd_one t o hr] at ha hb
    rw [seg_one t o hr, seg_one t o hr, seg_one t o hr]
    by_cases ha0 : a = 0
    · subst ha0
      simp
    · have : 6 ≤ a := by omega
      simp [ha0, show 0 < a by omega, show 0 < b by omega]
  ref_seg := by
    rw [seg_one t o hr, hlen, hr]
    simp

theorem restore_clean (m s : Marks) (x : Nat) (hm : ∀ e ∈ m.masks, ¬ e.1 < x) (hs : Equiv 0 s emptyMarks) :
    Equiv x (restore m s x) emptyMarks := by
  have hsm : s.masks = [] := by
    have h1 := hs.1
    simp only [emptyMarks, List.filter_nil, Nat.zero_le, decide_true] at h1
    rwa [List.filter_eq_self.mpr (fun _ _ => rfl)] at h1
  have hmm : m.masks.filter (·.1 < x) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro e he
    simpa using hm e he
  have hrm : (restore m s x).masks = [] := by
    simp only [restore, hmm, hsm, List.filter_nil, List.append_nil]
  refine ⟨by rw [hrm]; rfl, by rw [hrm]; rfl, fun q hq => ?_⟩
  have := hs.2.2 q (Nat.zero_le _)
  simp only [restore, show ¬ q < x by omega, ite_false]
  exact this

def T6n : Text := { T6 with opening := fun _ => none }

theorem T6n_len : T6n.len = 6 := rfl

theorem T6n_opening (p : Nat) : T6n.opening p = none := rfl

theorem T6n_skip (p : Nat) : T6n.skip p = p := rfl

theorem T6n_laws : TextLaws T6n := ⟨T6_laws.1, T6_laws.2, T6_laws.3⟩

def splitOracle : Oracle where
  parse := fun _ f e =>
    if f.at_ < min e 6 then ⟨[⟨f.at_, .para⟩], [⟨f.at_, min e 6, 0, none⟩], 1⟩ else ⟨[], [], 1⟩
  restart := fun _ _ _ _ => some ⟨2, true, 0, 0, false⟩
  verify := fun _ _ _ _ => (true, 0)

theorem splitOracle_term : TermLaws T6n splitOracle where
  text := T6n_laws
  skip_le := fun p hp => hp
  leaves_in := by
    intro m f e l hl
    simp only [splitOracle] at hl
    split at hl <;> simp at hl
    subst hl
    simp [T6n, T6]
    omega
  roots_in := by
    intro m pos e r hr
    simp only [splitOracle] at hr
    split at hr <;> simp at hr
    subst hr
    simp [T6n, T6, Frontier.start] at *
    omega

theorem split_probs : probs T6n splitOracle emptyMarks = [] := rfl

theorem split_ref : refOut T6n noHoles splitOracle emptyMarks = oneRoot := rfl

theorem split_path : PathLaws T6n noHoles splitOracle emptyMarks :=
  one_path T6n splitOracle splitOracle_term rfl split_probs split_ref (by
    intro l hl _
    simp [full, splitOracle, T6n, T6, Frontier.start] at hl
    subst hl
    decide)

theorem split_settle (w : Nat) : xsettle splitOracle T6n emptyMarks 0 w = none := by
  simp only [xsettle, xview, xcomplete, settle, splitOracle]
  split <;> by_cases h6 : seqEnd T6n 0 w = 6 <;>
    simp [audit, auditLeaf, leafFix, leafSeen, boundary, emptyMarks, Marks.mask, pmin, seqComplete, h6,
      T6n_len, T6n_opening, T6n_skip, Frontier.start]

theorem mask_of_mem (m : Marks) (e : Nat × Mask) (he : e ∈ m.masks) : (m.mask e.1).isSome = true := by
  unfold Marks.mask
  rw [Option.isSome_map]
  exact List.find?_isSome.mpr ⟨e, he, by simp⟩

theorem split_pos (pos upto : Nat) (hb : bnd T6n noHoles splitOracle emptyMarks pos) (hpu : pos < upto)
    (hul : upto ≤ T6n.len) : pos = 0 := by
  rw [bnd_one _ _ split_ref] at hb
  rw [T6n_len] at hul
  omega

theorem split_exact_pos (m : Marks) (pos w : Nat) (hpre : ExactPre T6n noHoles splitOracle emptyMarks m pos w) :
    m = emptyMarks ∧ pos = 0 := by
  obtain ⟨hm, hb, -, hlt, -⟩ := hpre
  exact ⟨onPath_empty _ _ split_probs m hm, split_pos pos T6n.len hb hlt (Nat.le_refl _)⟩

theorem split_robust : RobustLaws T6n noHoles splitOracle emptyMarks where
  toPathLaws := split_path
  skip_ge := fun p => Nat.le_refl p
  restart_le := by
    intro m f e k f' h
    simp only [splitOracle, Option.some.injEq] at h
    subst h
    simp [T6n_len]
  parse_local := by
    intro m m' pos e _
    refine ⟨rfl, ?_⟩
    intro l hl
    simp only [splitOracle] at hl
    split at hl <;> simp at hl
    subst hl
    simp [Frontier.start]
  exact_settle := by
    intro m pos w hpre
    obtain ⟨rfl, rfl⟩ := split_exact_pos m pos w hpre
    rw [split_settle]
    refine ⟨fun p hp => ?_, fun _ q hq => ?_⟩
    · cases hp
    · rw [split_probs] at hq
      cases hq
  exact_commit := by
    intro m pos w out hpre _
    have hs := hpre.2.2.2.2
    obtain ⟨rfl, rfl⟩ := split_exact_pos m pos w hpre
    have he : seqEnd T6n 0 w = 6 := by
      rcases hs with hs | hs
      · by_cases hne : seqEnd T6n 0 w = 6
        · exact hne
        · exfalso
          apply hs
          simp only [seqComplete, splitOracle, T6n_len]
          simp only [hne, beq_iff_eq, ite_false]
          split <;> simp
      · rwa [T6n_len] at hs
    dsimp only
    simp only [xview, xcomplete, he, seg_one _ _ split_ref, bnd_one _ _ split_ref]
    simp [splitOracle, Frontier.start, seqComplete, commit, commitRoots, walkBack, seqUpto,
      oneRoot, noHoles, T6n, T6]
  exact_keep := by
    intro m pos w out p r hpre hs
    obtain ⟨rfl, rfl⟩ := split_exact_pos m pos w hpre
    rw [split_settle] at hs
    cases hs
  check_ref := by
    intro s m fed upto mp s' hmp heq _ hb hpu hul hpb
    rw [onPath_empty _ _ split_probs mp hmp] at heq
    have hp0 := split_pos s.pos upto hb hpu hul
    obtain ⟨pos, window, marks, sfed, out, fb, spent⟩ := s
    simp only at hp0 heq hpu hpb ⊢
    subst hp0
    have hu : upto = 1 ∨ upto = 2 ∨ upto = 3 ∨ upto = 4 ∨ upto = 5 ∨ upto = 6 := by
      rw [T6n_len] at hul
      omega
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try (simp [phaseB, checksPass, cleanAt, phaseEnd, phaseRoots, splitOracle, lastLine,
      Frontier.start, T6n, T6] at hpb; done)
    simp only [phaseB] at hpb
    split at hpb
    · cases hpb
    · next hchk =>
      split at hpb
      · cases hpb
      · injection hpb with hpb
        subst hpb
        have hc : checksPass T6n m (splitOracle.parse m (Frontier.start 0) (phaseEnd T6n 6)) 0 6 = true := by
          simpa using hchk
        simp only [checksPass, Bool.and_eq_true, Bool.not_eq_true'] at hc
        have hany : (audit T6n m [⟨0, .para⟩] 0 6).any (·.site < 6) = false := by
          simpa [splitOracle, phaseEnd, T6n_len, Frontier.start] using hc.1.1.2
        have hno : ∀ e ∈ m.masks, ¬ e.1 < 6 := by
          intro e he hlt
          rw [List.any_eq_false] at hany
          cases hm0 : m.mask 0 with
          | some mk =>
            exact hany ⟨0, .inert⟩ (by simp [audit, auditLeaf, leafFix, hm0, T6n_skip]) (by simp)
          | none =>
            have hne : e.1 ≠ 0 := by
              intro h0
              have := mask_of_mem m e he
              rw [h0, hm0] at this
              cases this
            exact hany ⟨e.1, .remove⟩ (by
              simp [audit, auditLeaf, leafFix, leafSeen, hm0, T6n_skip, T6n_opening]
              exact ⟨⟨e.2, he⟩, hlt⟩) (by simp [hlt])
        refine ⟨?_, (bnd_one _ _ split_ref _).mpr (Or.inr (Nat.le_refl _)), ?_, emptyMarks, ⟨0, rfl⟩, ?_, ?_⟩
        all_goals first
          | exact restore_clean m marks 6 hno heq
          | (intro q hq; rw [split_probs] at hq; cases hq)
          | (simp only [seg_one _ _ split_ref]
             simp [splitOracle, phaseEnd, phaseRoots, Frontier.start, commit, commitRoots, oneRoot, noHoles, T6n, T6])

def phaseBWith (checks : Text → Marks → View → Nat → Nat → Bool) (t : Text) (h : Holes) (o : Oracle)
    (s : PState) (m : Marks) (fed upto : Nat) : PState ⊕ Nat :=
  let e := phaseEnd t upto
  let v := o.parse m (Frontier.start s.pos) e
  let fed := fed + v.fed
  if !checks t m v s.pos upto then .inr fed
  else
    let pr := probe o m s.pos e (sitesIn m.inert s.pos upto)
    if !pr.1 then .inr (fed + pr.2)
    else
      let c := commit t h (phaseRoots v upto) upto true s.pos s.out
      .inl { s with pos := c.1, out := c.2, marks := restore m s.marks upto, fed := fed + pr.2 }

theorem phaseB_with : phaseB = phaseBWith checksPass := rfl

def fillWith (checks : Text → Marks → View → Nat → Nat → Bool) (t : Text) (h : Holes) (o : Oracle) (n : Nat)
    (s : PState) : Option PState :=
  let target := s.pos + s.window
  let exactly := fun (m : Marks) (fed : Nat) =>
    fillExact t h o target n
      { s with marks := restore m s.marks s.pos, fed := fed, fallbacks := s.fallbacks + 1 } s.window
  match decide t o target n ⟨s.marks, s.fed, Frontier.start s.pos, 0, s.pos, s.pos⟩ with
  | .fuel => none
  | .fail m fed => exactly m fed
  | .upto m fed upto =>
    match phaseBWith checks t h o s m fed upto with
    | .inl s' => some s'
    | .inr fed => exactly m fed

def runWith (checks : Text → Marks → View → Nat → Nat → Bool) (t : Text) (h : Holes) (o : Oracle) :
    Nat → PState → Option PState
  | 0, _ => none
  | n + 1, s =>
    if t.len ≤ s.pos then some s
    else
      match fillWith checks t h o n s with
      | none => none
      | some s' => runWith checks t h o n s'

theorem run_with (t : Text) (h : Holes) (o : Oracle) : run t h o = runWith checksPass t h o := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => funext s; simp only [run, runWith, ih]; rfl

def checksNoClean (t : Text) (m : Marks) (v : View) (pos upto : Nat) : Bool :=
  !(audit t m v.leaves pos upto).any (·.site < upto) && !grown t m v.leaves && (sitesIn m.stuck pos upto).isEmpty

def checksNoGrown (t : Text) (m : Marks) (v : View) (pos upto : Nat) : Bool :=
  cleanAt t pos upto (phaseRoots v upto) && !(audit t m v.leaves pos upto).any (·.site < upto) &&
    (sitesIn m.stuck pos upto).isEmpty

def start1 : PState := ⟨0, 1, emptyMarks, 0, [], 0, 0⟩

def start6 : PState := ⟨0, 6, emptyMarks, 0, [], 0, 0⟩

theorem not_unrendered_tail (a b : Blk) (hb : ∀ u v, b ≠ .unrendered u v) (l : List Blk) (u v : Nat) :
    [a, b] ≠ l ++ [.unrendered u v] := by
  intro h
  have := congrArg List.getLast? h
  simp at this
  exact hb u v this

theorem wrong_phase_b_without_cleanAt_splits_a_block :
    RobustLaws T6n noHoles splitOracle emptyMarks ∧
      (run T6n noHoles splitOracle 8 start1).map (·.out) = some oneRoot ∧
      (fillSeq T6n noHoles splitOracle 8 start6).map (·.out) = some oneRoot ∧
      (runWith checksNoClean T6n noHoles splitOracle 8 start1).map (·.out) = some [.root 0 4 0, .root 4 6 0] ∧
      ∀ u, [.root 0 4 0, .root 4 6 0] ≠ seg T6n noHoles splitOracle emptyMarks 0 u ++ [.unrendered u T6n.len] :=
  ⟨split_robust, rfl, rfl, rfl, fun u => not_unrendered_tail _ _ (fun _ _ h => by cases h) _ u _⟩

def T6g : Text := { T6 with opening := fun p => if p = 0 then some ⟨none, 3⟩ else none }

theorem T6g_len : T6g.len = 6 := rfl

theorem T6g_skip (p : Nat) : T6g.skip p = p := rfl

theorem T6g_laws : TextLaws T6g := ⟨T6_laws.1, T6_laws.2, T6_laws.3⟩

def shrunk (mk : Mask) : Prop := mk.close = none ∧ mk.stop < 6

instance (mk : Mask) : Decidable (shrunk mk) := inferInstanceAs (Decidable (_ ∧ _))

def growOracle : Oracle where
  parse := fun m f e =>
    if f.at_ = 0 then
      match m.mask 0 with
      | some mk =>
        if shrunk mk then
          ⟨[⟨0, .html 6 false⟩],
            [(⟨0, min (min e 6) 2, 0, none⟩ : Root), ⟨2, min e 6, 0, none⟩].filter (fun r => r.start < r.stop), 1⟩
        else ⟨[⟨0, .html 6 true⟩], [(⟨0, min e 6, 0, none⟩ : Root)].filter (fun r => r.start < r.stop), 1⟩
      | none =>
        if e < 6 then ⟨[⟨0, .para⟩], [(⟨0, min e 6, 0, none⟩ : Root)].filter (fun r => r.start < r.stop), 1⟩
        else ⟨[⟨0, .other⟩], [⟨0, 6, 0, none⟩], 1⟩
    else if f.at_ < min e 6 then ⟨[⟨f.at_, .other⟩], [⟨f.at_, min e 6, 0, none⟩], 1⟩
    else ⟨[], [], 1⟩
  restart := fun _ _ _ _ => some ⟨2, true, 0, 0, false⟩
  verify := fun _ _ _ _ => (true, 0)

theorem grow_runs :
    (run T6g noHoles growOracle 8 start1).map (·.out) = some oneRoot ∧
      (fillSeq T6g noHoles growOracle 8 start6).map (·.out) = some oneRoot ∧
      (runWith checksNoGrown T6g noHoles growOracle 8 start1).map (·.out) = some [.root 0 2 0, .root 2 6 0] :=
  ⟨rfl, rfl, rfl⟩

theorem grow_term : TermLaws T6g growOracle where
  text := T6g_laws
  skip_le := fun p hp => hp
  leaves_in := by
    intro m f e l hl
    simp only [growOracle] at hl
    split at hl
    · split at hl
      · split at hl <;> simp at hl <;> subst hl <;> simp [T6g_len]
      · split at hl <;> simp at hl <;> subst hl <;> simp [T6g_len]
    · split at hl <;> simp at hl
      subst hl
      simp [T6g_len]
      omega
  roots_in := by
    intro m pos e r hr
    simp only [growOracle, Frontier.start] at hr
    rw [T6g_len]
    split at hr
    · subst pos
      split at hr
      · split at hr <;> simp at hr
        · rcases hr with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp at * <;> omega
        · rcases hr with ⟨rfl, h⟩
          simp at *
          omega
      · split at hr <;> simp at hr
        · rcases hr with ⟨rfl, h⟩
          simp at *
          omega
        · subst hr
          simp
    · split at hr <;> simp at hr
      subst hr
      simp
      omega

theorem grow_probs : probs T6g growOracle emptyMarks = [] := rfl

theorem grow_ref : refOut T6g noHoles growOracle emptyMarks = oneRoot := rfl

theorem grow_path : PathLaws T6g noHoles growOracle emptyMarks :=
  one_path T6g growOracle grow_term rfl grow_probs grow_ref (by
    intro l hl hk
    simp [full, growOracle, Frontier.start, T6g_len, emptyMarks, Marks.mask] at hl
    subst hl
    exact absurd rfl hk)

theorem grow_seqEnd (w : Nat) : 2 ≤ seqEnd T6g 0 w ∧ seqEnd T6g 0 w ≤ 6 := by
  unfold seqEnd
  split
  · simp [T6g_len]
  · simp only [T6g, T6]
    split
    · simp
    · split <;> simp

theorem grow_settle (w : Nat) : xsettle growOracle T6g emptyMarks 0 w = none := by
  have he := grow_seqEnd w
  simp only [xsettle, xview, xcomplete, settle, growOracle, Frontier.start, emptyMarks, Marks.mask]
  by_cases h6 : seqEnd T6g 0 w < 6
  · have hne : seqEnd T6g 0 w ≠ 6 := by omega
    simp [h6, audit, auditLeaf, leafFix, leafSeen, boundary, seqComplete, T6g_len, hne,
      show min (seqEnd T6g 0 w) 6 = seqEnd T6g 0 w by omega, show 0 < seqEnd T6g 0 w by omega]
    rw [List.filter_eq_nil_iff.mpr (fun _ _ => by simp [T6g, T6])]
    rfl
  · have h6' : seqEnd T6g 0 w = 6 := by omega
    simp [h6', audit, auditLeaf, leafFix, leafSeen, boundary, pmin, seqComplete, T6g_len]

theorem grow_pos (pos upto : Nat) (hb : bnd T6g noHoles growOracle emptyMarks pos) (hpu : pos < upto)
    (hul : upto ≤ T6g.len) : pos = 0 := by
  rw [bnd_one _ _ grow_ref] at hb
  rw [T6g_len] at hul
  omega

theorem grow_exact_pos (m : Marks) (pos w : Nat) (hpre : ExactPre T6g noHoles growOracle emptyMarks m pos w) :
    m = emptyMarks ∧ pos = 0 := by
  obtain ⟨hm, hb, -, hlt, -⟩ := hpre
  exact ⟨onPath_empty _ _ grow_probs m hm, grow_pos pos T6g.len hb hlt (Nat.le_refl _)⟩

theorem grow_robust : RobustLaws T6g noHoles growOracle emptyMarks where
  toPathLaws := grow_path
  skip_ge := fun p => Nat.le_refl p
  restart_le := by
    intro m f e k f' h
    simp only [growOracle, Option.some.injEq] at h
    subst h
    simp [T6g_len]
  parse_local := by
    intro m m' pos e heq
    constructor
    · simp only [growOracle, Frontier.start]
      split
      · next h0 =>
        subst h0
        rw [mask_equiv 0 m m' heq 0 (Nat.le_refl _)]
      · rfl
    · intro l hl
      simp only [growOracle, Frontier.start] at hl
      split at hl
      · next h0 =>
        subst h0
        exact Nat.zero_le _
      · split at hl <;> simp at hl
        subst hl
        exact Nat.le_refl _
  exact_settle := by
    intro m pos w hpre
    obtain ⟨rfl, rfl⟩ := grow_exact_pos m pos w hpre
    rw [grow_settle]
    refine ⟨fun p hp => ?_, fun _ q hq => ?_⟩
    · cases hp
    · rw [grow_probs] at hq
      cases hq
  exact_commit := by
    intro m pos w out hpre _
    have hs := hpre.2.2.2.2
    obtain ⟨rfl, rfl⟩ := grow_exact_pos m pos w hpre
    have hb := grow_seqEnd w
    have he : seqEnd T6g 0 w = 6 := by
      rcases hs with hs | hs
      · by_cases hne : seqEnd T6g 0 w = 6
        · exact hne
        · exfalso
          apply hs
          simp only [seqComplete, growOracle, T6g_len, Frontier.start, emptyMarks, Marks.mask]
          simp [hne, show seqEnd T6g 0 w < 6 by omega, List.filter_cons]
          split <;> simp
      · rwa [T6g_len] at hs
    dsimp only
    simp only [xview, xcomplete, he, seg_one _ _ grow_ref, bnd_one _ _ grow_ref]
    simp [growOracle, Frontier.start, seqComplete, commit, commitRoots, walkBack, seqUpto,
      oneRoot, noHoles, emptyMarks, Marks.mask, T6g, T6]
  exact_keep := by
    intro m pos w out p r hpre hs
    obtain ⟨rfl, rfl⟩ := grow_exact_pos m pos w hpre
    rw [grow_settle] at hs
    cases hs
  check_ref := by
    intro s m fed upto mp s' hmp heq _ hb hpu hul hpb
    rw [onPath_empty _ _ grow_probs mp hmp] at heq
    have hp0 := grow_pos s.pos upto hb hpu hul
    obtain ⟨pos, window, marks, sfed, out, fb, spent⟩ := s
    simp only at hp0 heq hpu hpb ⊢
    subst hp0
    have hu : upto = 1 ∨ upto = 2 ∨ upto = 3 ∨ upto = 4 ∨ upto = 5 ∨ upto = 6 := by
      rw [T6g_len] at hul
      omega
    cases hm0 : m.mask 0 with
    | some mk =>
      exfalso
      by_cases hs : shrunk mk
      · have h1 := hs.1
        have h2 := hs.2
        rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [phaseB, checksPass, growOracle, Frontier.start, hm0, hs, grown, leafGrown, T6g_skip, h1, h2]
            at hpb
      · rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [phaseB, checksPass, growOracle, Frontier.start, hm0, hs, audit, auditLeaf, leafFix, T6g_skip]
            at hpb
    | none =>
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals try (simp [phaseB, checksPass, cleanAt, phaseEnd, phaseRoots, growOracle, lastLine,
        Frontier.start, hm0, T6g, T6] at hpb; done)
      simp only [phaseB] at hpb
      split at hpb
      · cases hpb
      · next hchk =>
        split at hpb
        · cases hpb
        · injection hpb with hpb
          subst hpb
          have hc : checksPass T6g m (growOracle.parse m (Frontier.start 0) (phaseEnd T6g 6)) 0 6 = true := by
            simpa using hchk
          simp only [checksPass, Bool.and_eq_true, Bool.not_eq_true'] at hc
          have hany : (audit T6g m [⟨0, .other⟩] 0 6).any (·.site < 6) = false := by
            simpa [growOracle, phaseEnd, T6g_len, Frontier.start, hm0] using hc.1.1.2
          have hno : ∀ e ∈ m.masks, ¬ e.1 < 6 := by
            intro e he hlt
            rw [List.any_eq_false] at hany
            have hne : e.1 ≠ 0 := by
              intro h0
              have := mask_of_mem m e he
              rw [h0, hm0] at this
              cases this
            exact hany ⟨e.1, .remove⟩ (by
              simp [audit, auditLeaf, leafFix, leafSeen]
              exact ⟨⟨e.2, he⟩, hlt⟩) (by simp [hlt])
          refine ⟨?_, (bnd_one _ _ grow_ref _).mpr (Or.inr (Nat.le_refl _)), ?_, emptyMarks, ⟨0, rfl⟩, ?_, ?_⟩
          all_goals first
            | exact restore_clean m marks 6 hno heq
            | (intro q hq; rw [grow_probs] at hq; cases hq)
            | (simp only [seg_one _ _ grow_ref]
               simp [growOracle, phaseEnd, phaseRoots, Frontier.start, commit, commitRoots, oneRoot, noHoles, hm0,
                 T6g, T6])

theorem wrong_phase_b_without_the_grown_check_splits_a_block :
    RobustLaws T6g noHoles growOracle emptyMarks ∧
      (run T6g noHoles growOracle 8 start1).map (·.out) = some oneRoot ∧
      (run T6g noHoles growOracle 8 start1).map (·.fallbacks) = some 1 ∧
      (fillSeq T6g noHoles growOracle 8 start6).map (·.out) = some oneRoot ∧
      (runWith checksNoGrown T6g noHoles growOracle 8 start1).map (·.out) = some [.root 0 2 0, .root 2 6 0] ∧
      ∀ u, [.root 0 2 0, .root 2 6 0] ≠ seg T6g noHoles growOracle emptyMarks 0 u ++ [.unrendered u T6g.len] :=
  ⟨grow_robust, rfl, rfl, rfl, rfl, fun u => not_unrendered_tail _ _ (fun _ _ h => by cases h) _ u _⟩

theorem split_falls_back : (run T6n noHoles splitOracle 8 start1).map (·.fallbacks) = some 1 := rfl

def honestSplit : Oracle := { splitOracle with restart := fun _ f _ _ => some f }

def startOnly (m : Marks) (f : Frontier) : Prop := m = emptyMarks ∧ f = Frontier.start 0

theorem honest_term : TermLaws T6n honestSplit :=
  ⟨splitOracle_term.1, splitOracle_term.2, splitOracle_term.3, splitOracle_term.4⟩

theorem honest_probs : probs T6n honestSplit emptyMarks = [] := rfl

theorem honest_ref : refOut T6n noHoles honestSplit emptyMarks = oneRoot := rfl

theorem honest_chosen (e : Nat) : chosen T6n emptyMarks (honestSplit.parse emptyMarks (Frontier.start 0) e) 0 e = none := by
  simp only [chosen, honestSplit, splitOracle, Frontier.start]
  split <;> simp [audit, auditLeaf, leafFix, leafSeen, emptyMarks, Marks.mask, T6n_skip, T6n_opening, pmin]

theorem restart_laws_satisfiable : CorrectLaws T6n noHoles honestSplit emptyMarks startOnly where
  toPathLaws := one_path T6n honestSplit honest_term rfl honest_probs honest_ref (by
    intro l hl _
    simp [full, honestSplit, splitOracle, T6n, T6, Frontier.start] at hl
    subst hl
    decide)
  uncapped := by
    intro m hm q
    rw [onPath_empty _ _ honest_probs m hm]
    rfl
  choose_some := by
    intro m f e p hv _ hc
    obtain ⟨rfl, rfl⟩ := hv
    rw [show (Frontier.start 0).at_ = 0 from rfl, honest_chosen] at hc
    cases hc
  choose_none := by
    intro m f e hv _ _ _ q hq
    obtain ⟨rfl, rfl⟩ := hv
    rw [honest_probs] at hq
    cases hq
  restart_fix := by
    intro m f e p hv _ hc
    obtain ⟨rfl, rfl⟩ := hv
    rw [show (Frontier.start 0).at_ = 0 from rfl, honest_chosen] at hc
    cases hc
  restart_adv := by
    intro m f e k hv _ _ _ _
    obtain ⟨rfl, rfl⟩ := hv
    exact ⟨_, rfl, ⟨rfl, rfl⟩, Nat.le_refl _, Nat.zero_le _⟩
  start_valid := by
    intro m b hm _ hb hlt
    refine ⟨onPath_empty _ _ honest_probs m hm, ?_⟩
    rw [bnd_one _ _ honest_ref] at hb
    rw [T6n_len] at hlt
    have : b = 0 := by omega
    rw [this]
  top_bnd := by
    intro m f hv _
    obtain ⟨rfl, rfl⟩ := hv
    exact bnd_zero _ _ _ _
  phase_b := by
    intro m pos upto out hm hb hbu hpu hul _
    rw [onPath_empty _ _ honest_probs m hm]
    rw [bnd_one _ _ honest_ref] at hb hbu
    rw [T6n_len] at hul
    have h0 : pos = 0 := by omega
    have h6 : upto = 6 := by omega
    subst h0 h6
    simp only [seg_one _ _ honest_ref]
    simp [phaseView, phaseEnd, phaseRoots, cleanAt, commit, commitRoots, audit, auditLeaf, leafFix, leafSeen,
      honestSplit, splitOracle, Frontier.start, emptyMarks, Marks.mask, oneRoot, noHoles, T6n, T6]
  no_grow := by
    intro m pos upto hm _ _ _ _ _
    rw [onPath_empty _ _ honest_probs m hm]
    simp only [phaseView, honestSplit, splitOracle]
    split <;> simp [grown, leafGrown]
  verify_ok := by
    intro m pos upto hm _ _ _ _ _
    rw [onPath_empty _ _ honest_probs m hm]
    simp [probe, sitesIn, emptyMarks]

theorem honest_run :
    (run T6n noHoles honestSplit 8 start1).map (·.out) = some oneRoot ∧
      (run T6n noHoles honestSplit 8 start1).map (·.fallbacks) = some 0 := ⟨rfl, rfl⟩

end StrataParse.Restart
