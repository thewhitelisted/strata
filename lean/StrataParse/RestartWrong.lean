import StrataParse.RestartCorrect

namespace StrataParse.Restart

def T6 : Text where
  len := 6
  nls := fun p => if p < 2 then 2 else if p < 4 then 4 else 6
  lineStart := fun p => if p ≤ 1 then 0 else if p ≤ 3 then 2 else if p ≤ 5 then 4 else 6
  blank := fun _ _ => false
  skip := id
  opening := fun p => if p = 0 then some ⟨none, 6⟩ else none

theorem T6_laws : TextLaws T6 where
  nls_gt := by intro p hp; simp only [T6] at *; split <;> (try split) <;> omega
  nls_le := by intro p; simp only [T6]; split <;> (try split) <;> omega
  lineStart_le := by intro p; simp only [T6]; split <;> (try split) <;> (try split) <;> omega

def noHoles : Holes := ⟨fun _ _ => []⟩

def hangOracle : Oracle where
  parse := fun _ _ _ => ⟨[⟨2, .other⟩], [], 1⟩
  restart := fun _ _ _ _ => some ⟨2, true, 0, 0, false⟩
  verify := fun _ _ _ _ => (true, 0)

theorem hangOracle_laws : TermLaws T6 hangOracle where
  text := T6_laws
  skip_le := by intro p hp; simpa [T6] using hp
  leaves_in := by intro m f e l hl; simp [hangOracle] at hl; subst hl; simp [T6]
  roots_in := by intro m pos e r hr; simp [hangOracle] at hr

def phaseBWalk (t : Text) (h : Holes) (o : Oracle) (n : Nat) (s : PState) (m : Marks) (fed upto : Nat) :
    Option PState :=
  let e := phaseEnd t upto
  let v := o.parse m (Frontier.start s.pos) e
  let fed := fed + v.fed
  let complete := (v.roots.takeWhile (·.start < upto)).length
  if (audit t m v.leaves s.pos upto).any (·.site < upto) then
    fillExact t h o (s.pos + s.window) n
      { s with marks := restore m s.marks s.pos, fed := fed, fallbacks := s.fallbacks + 1 } s.window
  else
    let c := commit t h (v.roots.take complete) upto false s.pos s.out
    some { s with pos := c.1, out := c.2, marks := m, fed := fed }

def fillWalk (t : Text) (h : Holes) (o : Oracle) (n : Nat) (s : PState) : Option PState :=
  match decide t o (s.pos + s.window) n ⟨s.marks, s.fed, Frontier.start s.pos, 0, s.pos, s.pos⟩ with
  | .fuel => none
  | .fail m fed => fillExact t h o (s.pos + s.window) n
      { s with marks := restore m s.marks s.pos, fed := fed, fallbacks := s.fallbacks + 1 } s.window
  | .upto m fed upto => phaseBWalk t h o n s m fed upto

def runWalk (t : Text) (h : Holes) (o : Oracle) : Nat → PState → Option PState
  | 0, _ => none
  | n + 1, s =>
    if t.len ≤ s.pos then some s
    else
      match fillWalk t h o n s with
      | none => none
      | some s' => runWalk t h o n s'

theorem hang_fill (n : Nat) (s : PState) (h0 : s.pos = 0) (h1 : s.window = 1) (hm : s.marks.masks = []) :
    fillWalk T6 noHoles hangOracle n s = none ∨
      ∃ s', fillWalk T6 noHoles hangOracle n s = some s' ∧ s'.pos = 0 ∧ s'.window = 1 ∧ s'.marks.masks = [] := by
  cases n with
  | zero => left; simp [fillWalk, decide]
  | succ n =>
    right
    refine ⟨{ s with pos := 0, fed := s.fed + 1 + 1 }, ?_, rfl, h1, hm⟩
    have hd : decide T6 hangOracle (s.pos + s.window) (n + 1) ⟨s.marks, s.fed, Frontier.start s.pos, 0, s.pos, s.pos⟩
        = .upto s.marks (s.fed + 1) 2 := by
      simp [decide, dstep, h0, h1, hm, windowEnd, T6, hangOracle, chosen, audit, auditLeaf, leafFix,
        leafSeen, Frontier.start, settledAt, pmin]
    simp only [fillWalk, hd]
    simp [phaseBWalk, h0, hm, commit, commitRoots, walkBack, T6, hangOracle, phaseEnd, noHoles, audit,
      auditLeaf, leafFix, leafSeen]

theorem wrong_walkback_commit_never_finishes :
    TermLaws T6 hangOracle ∧ SInv T6 ⟨0, 1, emptyMarks, 0, [], 0, 0⟩ ∧
      ∀ n, runWalk T6 noHoles hangOracle n ⟨0, 1, emptyMarks, 0, [], 0, 0⟩ = none := by
  refine ⟨hangOracle_laws, ⟨fun e he => by simp [emptyMarks] at he, by decide⟩, ?_⟩
  suffices key : ∀ n s, s.pos = 0 → s.window = 1 → s.marks.masks = [] →
      runWalk T6 noHoles hangOracle n s = none from
    fun n => key n _ rfl rfl rfl
  intro n
  induction n with
  | zero => intro s _ _ _; rfl
  | succ n ih =>
    intro s h0 h1 hm
    simp only [runWalk, T6, h0]
    simp only [show ¬ (6 ≤ 0) from by omega, ite_false]
    rcases hang_fill n s h0 h1 hm with hn | ⟨s', hs', hp, hw, hm'⟩
    · rw [show fillWalk { len := 6, nls := _, lineStart := _, blank := _, skip := _, opening := _ } noHoles hangOracle n s
        = fillWalk T6 noHoles hangOracle n s from rfl, hn]
    · rw [show fillWalk { len := 6, nls := _, lineStart := _, blank := _, skip := _, opening := _ } noHoles hangOracle n s
        = fillWalk T6 noHoles hangOracle n s from rfl, hs']
      exact ih s' hp hw hm'

theorem correct_commit_finishes :
    ∃ n x, run T6 noHoles hangOracle n ⟨0, 1, emptyMarks, 0, [], 0, 0⟩ = some x ∧ T6.len ≤ x.pos :=
  run_terminates T6 noHoles hangOracle hangOracle_laws _ ⟨fun e he => by simp [emptyMarks] at he, by decide⟩

def applyNoCap (t : Text) (m : Marks) (p : Problem) : Bool × Marks :=
  let r := change t m p
  if r.1 then (true, clearAfter r.2 p.site) else (false, r.2)

def dstepNoCap (t : Text) (o : Oracle) (target : Nat) (s : DState) : DOut ⊕ DState :=
  let r := s.frontier.at_
  if t.len ≤ r then .inl (.upto s.marks s.fed t.len)
  else
    let e := windowEnd t r s.width s.reach
    let v := o.parse s.marks s.frontier e
    let fed := s.fed + v.fed
    match chosen t s.marks v r e with
    | some p =>
      if p.site < s.lastFix then .inl (.fail s.marks fed)
      else
        match restartFor o s.marks s.frontier e v.leaves p with
        | none => .inl (.fail s.marks fed)
        | some f =>
          let a := applyNoCap t s.marks p
          if !a.1 then .inl (.fail a.2 fed)
          else if f.topLevel && target ≤ f.at_ then .inl (.upto a.2 fed f.at_)
          else .inr ⟨a.2, fed, f, (e - r) / 2, 0, p.site⟩
    | none =>
      if e == t.len then .inl (.upto s.marks fed t.len)
      else
        match v.leaves.length with
        | 0 => .inr ⟨s.marks, fed, s.frontier, (e - r) * 2, t.nls e, s.lastFix⟩
        | k + 1 =>
          match o.restart s.marks s.frontier e k with
          | none => .inl (.fail s.marks fed)
          | some next =>
            if r < next.at_ then
              if next.topLevel && target ≤ next.at_ then .inl (.upto s.marks fed next.at_)
              else .inr ⟨s.marks, fed, next, (e - r) * 2, t.nls e, s.lastFix⟩
            else .inr ⟨s.marks, fed, s.frontier, (e - r) * 2, t.nls e, s.lastFix⟩

def decideNoCap (t : Text) (o : Oracle) (target : Nat) : Nat → DState → DOut
  | 0, _ => .fuel
  | n + 1, s =>
    match dstepNoCap t o target s with
    | .inl out => out
    | .inr s' => decideNoCap t o target n s'

def flipOracle : Oracle where
  parse := fun m _ _ => if (m.mask 0).isSome then ⟨[⟨0, .html 1 true⟩], [], 1⟩ else ⟨[⟨0, .para⟩], [], 1⟩
  restart := fun _ f _ _ => some f
  verify := fun _ _ _ _ => (true, 0)

theorem flipOracle_laws : TermLaws T6 flipOracle where
  text := T6_laws
  skip_le := by intro p hp; simpa [T6] using hp
  leaves_in := by
    intro m f e l hl
    simp only [flipOracle] at hl
    split at hl <;> simp at hl <;> subst hl <;> simp [T6]
  roots_in := by
    intro m pos e r hr
    simp only [flipOracle] at hr
    split at hr <;> simp at hr

def FlipInv (s : DState) : Prop :=
  s.frontier = Frontier.start 0 ∧ s.lastFix = 0 ∧ s.marks.inert 0 = false ∧ s.marks.stuck 0 = false ∧
    (s.marks.masks = [] ∨ s.marks.masks = [(0, ⟨none, 6⟩)])

theorem flip_step (target : Nat) (ht : 1 ≤ target) (s : DState) (h : FlipInv s) :
    ∃ s', dstepNoCap T6 flipOracle target s = .inr s' ∧ FlipInv s' := by
  obtain ⟨hf, hl, hi, hs, hm⟩ := h
  rcases hm with hm | hm
  · refine ⟨⟨(applyNoCap T6 s.marks ⟨0, .add⟩).2, s.fed + 1, Frontier.start 0,
      (windowEnd T6 0 s.width s.reach - 0) / 2, 0, 0⟩, ?_, ?_⟩
    · simp [dstepNoCap, hf, hl, hi, hs, hm, Frontier.start, windowEnd, T6, flipOracle, chosen, audit, auditLeaf,
        leafFix, leafSeen, settledAt, pmin, Marks.mask, restartFor, candidate, containing, applyNoCap, change, maskedRegion,
        maxBelow, insertMask, Fix.trusted]
      omega
    · refine ⟨rfl, rfl, ?_, ?_, Or.inr ?_⟩ <;>
        simp [applyNoCap, clearAfter, change, hm, hi, hs, T6, insertMask, maskedRegion, maxBelow, Marks.mask]
  · refine ⟨⟨(applyNoCap T6 s.marks ⟨0, .remove⟩).2, s.fed + 1, Frontier.start 0,
      (windowEnd T6 0 s.width s.reach - 0) / 2, 0, 0⟩, ?_, ?_⟩
    · simp [dstepNoCap, hf, hl, hm, Frontier.start, windowEnd, T6, flipOracle, chosen, audit, auditLeaf,
        leafFix, leafSeen, settledAt, pmin, Marks.mask, restartFor, candidate, containing, applyNoCap, change, Fix.trusted,
        Marks.unmask]
      omega
    · refine ⟨rfl, rfl, ?_, ?_, Or.inl ?_⟩ <;>
        simp [applyNoCap, clearAfter, change, hm, hi, hs, Marks.unmask, Marks.mask]

theorem wrong_uncapped_fixes_never_finish (target : Nat) (ht : 1 ≤ target) :
    TermLaws T6 flipOracle ∧
      ∀ n s, FlipInv s → decideNoCap T6 flipOracle target n s = .fuel := by
  refine ⟨flipOracle_laws, ?_⟩
  intro n
  induction n with
  | zero => intro s _; rfl
  | succ n ih =>
    intro s h
    obtain ⟨s', hs', h'⟩ := flip_step target ht s h
    simp only [decideNoCap, hs']
    exact ih s' h'

theorem capped_fixes_finish (target : Nat) :
    ∃ n, DOk T6 target (decide T6 flipOracle target n
      ⟨emptyMarks, 0, Frontier.start 0, 0, 0, 0⟩) :=
  decide_terminates T6 flipOracle flipOracle_laws target _ ⟨fun e he => by simp [emptyMarks] at he, by simp [T6]⟩

def cutOracle : Oracle where
  parse := fun m f e =>
    let roots : List Root := if f.at_ < 6 then [⟨f.at_, 6, 0, none⟩] else []
    if (m.mask 0).isSome then ⟨[⟨0, .html (min e 6) false⟩], roots, 1⟩
    else ⟨[⟨0, .para⟩], roots, 1⟩
  restart := fun _ f _ _ => some f
  verify := fun _ _ _ _ => (true, 0)

theorem cutOracle_laws : TermLaws T6 cutOracle where
  text := T6_laws
  skip_le := by intro p hp; simpa [T6] using hp
  leaves_in := by
    intro m f e l hl
    simp only [cutOracle] at hl
    split at hl <;> simp at hl <;> subst hl <;> simp [T6]
  roots_in := by
    intro m pos e r hr
    simp only [cutOracle, Frontier.start] at hr
    split at hr <;> (split at hr <;> simp at hr <;> subst hr <;> simp [T6] <;> omega)

def dstepTrustAll (t : Text) (o : Oracle) (target : Nat) (s : DState) : DOut ⊕ DState :=
  let r := s.frontier.at_
  if t.len ≤ r then .inl (.upto s.marks s.fed t.len)
  else
    let e := windowEnd t r s.width s.reach
    let v := o.parse s.marks s.frontier e
    let fed := s.fed + v.fed
    match pmin (audit t s.marks v.leaves r e) with
    | some p =>
      if p.site < s.lastFix then .inl (.fail s.marks fed)
      else
        match restartFor o s.marks s.frontier e v.leaves p with
        | none => .inl (.fail s.marks fed)
        | some f =>
          let a := apply t s.marks p
          if !a.1 then .inl (.fail a.2 fed)
          else if f.topLevel && target ≤ f.at_ then .inl (.upto a.2 fed f.at_)
          else .inr ⟨a.2, fed, f, (e - r) / 2, 0, p.site⟩
    | none =>
      if e == t.len then .inl (.upto s.marks fed t.len)
      else
        match v.leaves.length with
        | 0 => .inr ⟨s.marks, fed, s.frontier, (e - r) * 2, t.nls e, s.lastFix⟩
        | k + 1 =>
          match o.restart s.marks s.frontier e k with
          | none => .inl (.fail s.marks fed)
          | some next =>
            if r < next.at_ then
              if next.topLevel && target ≤ next.at_ then .inl (.upto s.marks fed next.at_)
              else .inr ⟨s.marks, fed, next, (e - r) * 2, t.nls e, s.lastFix⟩
            else .inr ⟨s.marks, fed, s.frontier, (e - r) * 2, t.nls e, s.lastFix⟩

def decideTrustAll (t : Text) (o : Oracle) (target : Nat) : Nat → DState → DOut
  | 0, _ => .fuel
  | n + 1, s =>
    match dstepTrustAll t o target s with
    | .inl out => out
    | .inr s' => decideTrustAll t o target n s'

def added : Marks := (apply T6 emptyMarks ⟨0, .add⟩).2

def fromAdded : DState := ⟨added, 0, Frontier.start 0, 0, 0, 0⟩

theorem added_is_the_reference_fixpoint :
    probs T6 cutOracle emptyMarks = [⟨0, .add⟩] ∧ probs T6 cutOracle added = [] ∧
      ∀ k, iter T6 cutOracle emptyMarks (k + 1) = added := by
  have h0 : probs T6 cutOracle emptyMarks = [⟨0, .add⟩] := by decide
  have h1 : probs T6 cutOracle added = [] := by decide
  refine ⟨h0, h1, ?_⟩
  intro k
  induction k with
  | zero => simp [iter, next, h0, pmin, added]
  | succ k ih => simp only [iter] at *; rw [ih]; simp [next, h1, pmin]

def keepsMask (d : DOut) : Bool :=
  match d with
  | .upto m _ x => (m.mask 0 == some ⟨none, 6⟩) && !m.stuck 0 && x == 6
  | _ => false

def losesMask (d : DOut) : Bool :=
  match d with
  | .upto m _ _ => m.mask 0 != some ⟨none, 6⟩
  | _ => false

theorem correct_choice_keeps_the_reference_marks :
    keepsMask (decide T6 cutOracle 6 20 fromAdded) = true := by decide

theorem wrong_trusting_every_window_problem_leaves_the_reference :
    TermLaws T6 cutOracle ∧ losesMask (decideTrustAll T6 cutOracle 6 20 fromAdded) = true ∧
      ∀ k, (iter T6 cutOracle emptyMarks k).stuck 0 = false := by
  refine ⟨cutOracle_laws, by decide, ?_⟩
  intro k
  cases k with
  | zero => rfl
  | succ k => rw [added_is_the_reference_fixpoint.2.2 k]; decide

end StrataParse.Restart
