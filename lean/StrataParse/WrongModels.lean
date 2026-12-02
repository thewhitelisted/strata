import StrataParse.Document
import StrataParse.Fold
import StrataParse.Splice
import StrataParse.Events

namespace StrataParse

noncomputable instance (a b : Nat) (l : List Span) : Decidable (Covers a b l) := by
  induction l generalizing a with
  | nil => exact inferInstanceAs (Decidable (a = b))
  | cons s rest ih =>
    have := ih s.stop
    exact inferInstanceAs (Decidable (_ ∧ _ ∧ _))

noncomputable instance (len pos : Nat) (l : List Span) : Decidable (Ordered len pos l) := by
  induction l generalizing pos with
  | nil => exact inferInstanceAs (Decidable (pos ≤ len))
  | cons s rest ih =>
    have := ih s.stop
    exact inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def tilesEmptyGaps (len : Nat) : Nat → List Span → List Span
  | pos, [] => if pos ≤ len then [⟨pos, len⟩] else []
  | pos, b :: bs => (if pos ≤ b.start then [⟨pos, b.start⟩] else []) ++ b :: tilesEmptyGaps len b.stop bs

def tilesNoTail (len : Nat) : Nat → List Span → List Span
  | _, [] => []
  | pos, b :: bs => (if pos < b.start then [⟨pos, b.start⟩] else []) ++ b :: tilesNoTail len b.stop bs

def tilesFromStart (len : Nat) : Nat → List Span → List Span
  | pos, [] => if pos < len then [⟨pos, len⟩] else []
  | pos, b :: bs => (if pos < b.start then [⟨pos, b.start⟩] else []) ++ b :: tilesFromStart len b.start bs

theorem wrong_empty_gaps_fail_partition :
    ¬ ∀ len blocks, Ordered len 0 blocks → Covers 0 len (tilesEmptyGaps len 0 blocks) := by
  intro h
  have := h 1 [⟨0, 1⟩] (by decide)
  revert this
  decide

theorem wrong_missing_tail_fails_partition :
    ¬ ∀ len blocks, Ordered len 0 blocks → Covers 0 len (tilesNoTail len 0 blocks) := by
  intro h
  have := h 2 [⟨0, 1⟩] (by decide)
  revert this
  decide

theorem wrong_gap_from_block_start_fails_partition :
    ¬ ∀ len blocks, Ordered len 0 blocks → Covers 0 len (tilesFromStart len 0 blocks) := by
  intro h
  have := h 3 [⟨0, 1⟩, ⟨2, 3⟩] (by decide)
  revert this
  decide

def toy (s : Bool) (l : Bool) : Bool × List Bool :=
  let s' := if l then !s else s
  (s', [s'])

def always (_ : Nat) (_ : Bool) : Bool := true

def resumeNoStateCheck (e : LineEdit Bool) (oldTrace : List (List Bool)) :
    Nat → Bool → List Bool → List (List Bool)
  | _, _, [] => []
  | j, s, l :: ls =>
    if e.endLine ≤ j then oldTrace.drop (e.toOld j)
    else (toy s l).2 :: resumeNoStateCheck e oldTrace (j + 1) (toy s l).1 ls

def resumeInsideEdit (e : LineEdit Bool) (oldStates : List Bool) (oldTrace : List (List Bool)) :
    Nat → Bool → List Bool → List (List Bool)
  | _, _, [] => []
  | j, s, l :: ls =>
    if oldStates[e.toOld j]? = some s then oldTrace.drop (e.toOld j)
    else (toy s l).2 :: resumeInsideEdit e oldStates oldTrace (j + 1) (toy s l).1 ls

def resumeUnshifted (e : LineEdit Bool) (oldStates : List Bool) (oldTrace : List (List Bool)) :
    Nat → Bool → List Bool → List (List Bool)
  | _, _, [] => []
  | j, s, l :: ls =>
    if e.endLine ≤ j ∧ oldStates[j]? = some s then oldTrace.drop j
    else (toy s l).2 :: resumeUnshifted e oldStates oldTrace (j + 1) (toy s l).1 ls

def flip : LineEdit Bool := ⟨[], [false], [true], [false]⟩

def grow : LineEdit Bool := ⟨[], [], [false], [true, false]⟩

theorem wrong_stop_without_state_check_fails :
    resumeNoStateCheck flip (trace toy false flip.old) 0 false flip.new ≠ trace toy false flip.new := by
  decide

theorem wrong_stop_inside_the_edit_fails :
    resumeInsideEdit flip (states toy false flip.old) (trace toy false flip.old) 0 false flip.new ≠
      trace toy false flip.new := by
  decide

theorem wrong_unshifted_state_comparison_fails :
    resumeUnshifted grow (states toy false grow.old) (trace toy false grow.old) 0 false grow.new ≠
      trace toy false grow.new := by
  decide

theorem wrong_restart_after_the_edit_start_fails :
    reparseTrace toy false flip always 1 ≠ trace toy false flip.new := by
  decide

theorem faithful_model_on_the_same_edits :
    reparseTrace toy false flip always 0 = trace toy false flip.new ∧
      reparseTrace toy false grow always 0 = trace toy false grow.new :=
  ⟨reparse_eq_parse toy false flip always 0 (by decide),
    reparse_eq_parse toy false grow always 0 (by decide)⟩

def toyRel (_ : Unit) (l : Nat) : Unit × List Rel := ((), [⟨0, l⟩])

def unitStop (_ : Nat) (_ : Unit) : Bool := true

def spliceBytesNoShift (e : LineEdit Nat) (r : Nat) : List Blk :=
  match (states toyRel () e.old)[r]? with
  | some s =>
    let fresh := resume toyRel e (states toyRel () e.old) unitStop r s (e.new.drop r)
    place ((offsets id 0 e.old).take r) ((trace toyRel () e.old).take r) ++
      place ((offsets id 0 e.new).drop r) fresh.1 ++
      (match fresh.2 with
        | some j => place ((offsets id 0 e.old).drop (e.toOld j))
            ((trace toyRel () e.old).drop (e.toOld j))
        | none => [])
  | none => place (offsets id 0 e.new) (trace toyRel () e.new)

def longer : LineEdit Nat := ⟨[], [1], [2], [1]⟩

theorem wrong_unshifted_suffix_bytes_fail :
    spliceBytesNoShift longer 0 ≠ place (offsets id 0 longer.new) (trace toyRel () longer.new) := by
  decide

theorem faithful_byte_splice_on_the_same_edit :
    spliceBytes id toyRel () longer unitStop 0 = place (offsets id 0 longer.new) (trace toyRel () longer.new) :=
  splice_eq_parse id toyRel () longer unitStop 0 (by decide)

namespace Model

def override (c : State → List Char → Bool) (o : State → List Char → State) (st : State) (b : List Char) :
    State :=
  if c st b then o st b else step st b

def endsInDollars (b : List Char) : Bool := (b.reverse.dropWhile isSpace).take 2 == ['$', '$']

def looseCloser : State → List Char → State :=
  override (fun st b => st.leaf == .math && endsInDollars b) (fun st _ => ⟨st.containers, .none⟩)

def closerWithoutTrailingSpaces : State → List Char → State :=
  override (fun st b => st.leaf == .math && b.getLast? == some ' ') (fun st _ => st)

def blankEndsMath : State → List Char → State :=
  override (fun st b => st.leaf == .math && b.all isSpace) (fun st _ => ⟨st.containers, .none⟩)

def headingEndsMath : State → List Char → State :=
  override (fun st b => st.leaf == .math && b.head? == some '#') (fun st _ => ⟨st.containers, .none⟩)

def fourDollarsClose : State → List Char → State :=
  override (fun st b => st.leaf == .math && b == "$$$$".toList) (fun st _ => ⟨st.containers, .none⟩)

def lazyMath : State → List Char → State :=
  override (fun st b => st.leaf == .math && decide (matchedOf st b < st.containers.length)) (fun st _ => st)

def openerMustBeAlone : State → List Char → State :=
  override (fun st b => st.leaf == .none && (lineRest st b).take 2 == "$$".toList && decide (2 < (lineRest st b).length))
    (fun st _ => ⟨setLastEmptyFalse st.containers, .para .text⟩)

def openerDoesNotInterrupt : State → List Char → State :=
  override (fun st b => st.leaf.isPara && (lineRest st b).take 2 == "$$".toList) (fun st _ => st)

def oneLineOpens : State → List Char → State :=
  override (fun st b => (lineRest st b).take 2 == "$$".toList) (fun st _ => ⟨setLastEmptyFalse st.containers, .math⟩)

def lastPairDecides : State → List Char → State :=
  override (fun st b => (lineRest st b).take 2 == "$$".toList && endsInDollars (lineRest st b))
    (fun st _ => ⟨setLastEmptyFalse st.containers, .none⟩)

def escapedOpens : State → List Char → State :=
  override (fun st b => (lineRest st b).take 3 == "\\$$".toList)
    (fun st _ => ⟨setLastEmptyFalse st.containers, .math⟩)

def tripleOpens : State → List Char → State :=
  override (fun st b => (lineRest st b).take 3 == "$$$".toList)
    (fun st _ => ⟨setLastEmptyFalse st.containers, .math⟩)

theorem room_nil (l : Leaf) : Room ⟨[], l⟩ := ⟨by simp [maxNesting], fun _ h => by simp at h⟩

theorem room_quote (l : Leaf) : Room ⟨[.quote], l⟩ := ⟨by simp [maxNesting], fun _ h => by simp at h⟩

theorem no_pair {x : List Char} (h : openScan true x = none) : ¬ Pair x := (openScan_none_iff true x).mp h

theorem not_closer {pd : Bool} {s : List Char} (h : closeScan pd s = false) : ¬ Closer pd s := by
  rw [← closeScan_iff, h]
  simp

def qm : State := ⟨[.quote], .math⟩

theorem s2_witness :
    qm.leaf = .math ∧ AllMatch qm "> x $$".toList ∧ Closer false (content qm "> x $$".toList) ∧
      step qm "> x $$".toList = ⟨qm.containers, .none⟩ :=
  ⟨rfl, by decide +kernel, (closeScan_iff false _).mp (by decide +kernel), by decide +kernel⟩

theorem s2_wrong_model_fails :
    ¬ ∀ st b, st.leaf = .math → AllMatch st b →
      ((looseCloser st b = ⟨st.containers, .none⟩ ↔ Closer false (content st b)) ∧
        (¬ Closer false (content st b) → looseCloser st b = st)) := by
  intro h
  have := (h qm "> x$$$".toList rfl (by decide +kernel)).2 (not_closer (by decide +kernel))
  revert this
  decide +kernel

theorem s2_bare_witness :
    qm.leaf = .math ∧ AllMatch qm "> $$ ".toList ∧ Spaces [' '] ∧ content qm "> $$ ".toList = '$' :: '$' :: [' '] :=
  ⟨rfl, by decide +kernel, by decide, by decide +kernel⟩

theorem s2_bare_wrong_model_fails :
    ¬ ∀ st b sp, st.leaf = .math → AllMatch st b → Spaces sp → content st b = '$' :: '$' :: sp →
      closerWithoutTrailingSpaces st b = ⟨st.containers, .none⟩ := by
  intro h
  have := h qm "> $$ ".toList [' '] rfl (by decide +kernel) (by decide) (by decide +kernel)
  revert this
  decide +kernel

theorem s4_witness : qm.leaf = .math ∧ AllMatch qm "> ".toList ∧ Spaces (content qm "> ".toList) :=
  ⟨rfl, by decide +kernel, by decide +kernel⟩

theorem s4_wrong_model_fails :
    ¬ ∀ st b, st.leaf = .math → AllMatch st b → Spaces (content st b) → blankEndsMath st b = st := by
  intro h
  have := h ⟨[], .math⟩ [] rfl rfl (by decide)
  revert this
  decide +kernel

theorem s5_witness :
    qm.leaf = .math ∧ AllMatch qm "> # h".toList ∧ ¬ Closer false (content qm "> # h".toList) :=
  ⟨rfl, by decide +kernel, not_closer (by decide +kernel)⟩

theorem s5_wrong_model_fails :
    ¬ ∀ st b, st.leaf = .math → AllMatch st b → ¬ Closer false (content st b) → headingEndsMath st b = st := by
  intro h
  have := h ⟨[], .math⟩ "# h".toList rfl rfl (not_closer (by decide +kernel))
  revert this
  decide +kernel

theorem ruling1_witness :
    qm.leaf = .math ∧ AllMatch qm "> $$$$".toList ∧ Spaces [] ∧
      content qm "> $$$$".toList = '$' :: '$' :: '$' :: '$' :: [] :=
  ⟨rfl, by decide +kernel, by decide, by decide +kernel⟩

theorem ruling1_wrong_model_fails :
    ¬ ∀ st b sp, st.leaf = .math → AllMatch st b → Spaces sp → content st b = '$' :: '$' :: '$' :: '$' :: sp →
      fourDollarsClose st b = st := by
  intro h
  have := h ⟨[], .math⟩ "$$$$".toList [] rfl rfl (by decide) rfl
  revert this
  decide +kernel

def CloserLoose (s : List Char) : Prop := ∃ p sp, s = p ++ '$' :: '$' :: sp ∧ Spaces sp

theorem four_dollars_witness : Spaces ([] : List Char) := by decide

theorem four_dollars_wrong_model_fails :
    ¬ ∀ sp, Spaces sp → ¬ CloserLoose ('$' :: '$' :: '$' :: '$' :: sp) := by
  intro h
  exact h [] (by decide) ⟨['$', '$'], [], rfl, by decide⟩

theorem s7_witness : ∀ l ∈ ["".toList, "- x".toList], ¬ Closer false l := by
  intro l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl <;> exact not_closer (by decide +kernel)

theorem s7_wrong_model_fails :
    ¬ ∀ ls : List (List Char), (∀ l ∈ ls, ¬ Closer false l) →
      after (fun s l => (blankEndsMath s l, ([] : List Unit))) ⟨[], .math⟩ ls = ⟨[], .math⟩ := by
  intro h
  have := h ["".toList, "- x".toList] s7_witness
  revert this
  decide +kernel

theorem s8_witness : qm.leaf = .math ∧ matchedOf qm "x".toList < qm.containers.length := ⟨rfl, by decide +kernel⟩

theorem s8_wrong_model_fails :
    ¬ ∀ st b, st.leaf = .math → matchedOf st b < st.containers.length →
      lazyMath st b = step ⟨st.containers.take (matchedOf st b), .none⟩ b := by
  intro h
  have := h qm "x".toList rfl (by decide +kernel)
  revert this
  decide +kernel

def qn : State := ⟨[.quote], .none⟩

def qp : State := ⟨[.quote], .para .text⟩

theorem s1_witness :
    AllMatch qn "> $$ x".toList ∧ qn.leaf = .none ∧ indentAt qn "> $$ x".toList < 4 ∧ Room qn ∧
      lineRest qn "> $$ x".toList = '$' :: '$' :: " x".toList ∧ " x".toList.head? ≠ some '$' ∧
      ¬ Pair " x".toList ∧ step qn "> $$ x".toList = ⟨[.quote], .math⟩ :=
  ⟨by decide +kernel, rfl, by decide +kernel, room_quote _, by decide +kernel, by decide,
    no_pair (by decide +kernel), by decide +kernel⟩

theorem s1_wrong_model_fails :
    ¬ ∀ st b x, AllMatch st b → st.leaf = .none → indentAt st b < 4 → Room st →
      lineRest st b = '$' :: '$' :: x → x.head? ≠ some '$' → ¬ Pair x →
      openerMustBeAlone st b = ⟨setLastEmptyFalse st.containers, .math⟩ := by
  intro h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := s1_witness
  have := h _ _ _ h1 h2 h3 h4 h5 h6 h7
  revert this
  decide +kernel

theorem s6_witness :
    AllMatch qp "> $$ x".toList ∧ qp.leaf.isPara = true ∧ indentAt qp "> $$ x".toList < 4 ∧ Room qp ∧
      lineRest qp "> $$ x".toList = '$' :: '$' :: " x".toList ∧ " x".toList.head? ≠ some '$' ∧
      ¬ Pair " x".toList ∧ step qp "> $$ x".toList = ⟨[.quote], .math⟩ :=
  ⟨by decide +kernel, rfl, by decide +kernel, room_quote _, by decide +kernel, by decide,
    no_pair (by decide +kernel), by decide +kernel⟩

theorem s6_wrong_model_fails :
    ¬ ∀ st b x, AllMatch st b → st.leaf.isPara = true → indentAt st b < 4 → Room st →
      lineRest st b = '$' :: '$' :: x → x.head? ≠ some '$' → ¬ Pair x →
      openerDoesNotInterrupt st b = ⟨setLastEmptyFalse st.containers, .math⟩ := by
  intro h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := s6_witness
  have := h _ _ _ h1 h2 h3 h4 h5 h6 h7
  revert this
  decide +kernel

theorem clean_x : Clean "x".toList :=
  ⟨by decide, by decide, by decide, by decide +kernel, no_pair (by decide +kernel)⟩

theorem s3_witness :
    AllMatch qn "> $$x$$ ".toList ∧ indentAt qn "> $$x$$ ".toList < 4 ∧
      lineRest qn "> $$x$$ ".toList = '$' :: '$' :: ("x".toList ++ '$' :: '$' :: [' ']) ∧ Spaces [' '] ∧
      step qn "> $$x$$ ".toList = ⟨[.quote], .none⟩ :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide, by decide +kernel⟩

theorem s3_wrong_model_fails :
    ¬ ∀ st b x q, AllMatch st b → NoneOrPara st → indentAt st b < 4 → Room st →
      lineRest st b = '$' :: '$' :: (x ++ '$' :: '$' :: q) → Clean x → Spaces q →
      oneLineOpens st b = ⟨setLastEmptyFalse st.containers, .none⟩ := by
  intro h
  obtain ⟨h1, h2, h3, h4, -⟩ := s3_witness
  have := h _ _ _ _ h1 (Or.inl rfl) h2 (room_quote _) h3 clean_x h4
  revert this
  decide +kernel

theorem ruling2_witness :
    AllMatch qn "> $$x$$ b $$".toList ∧ indentAt qn "> $$x$$ b $$".toList < 4 ∧
      lineRest qn "> $$x$$ b $$".toList = '$' :: '$' :: ("x".toList ++ '$' :: '$' :: " b $$".toList) ∧
      " b $$".toList.head? ≠ some '$' ∧ ¬ Spaces " b $$".toList ∧
      step qn "> $$x$$ b $$".toList = ⟨[.quote], .para .text⟩ :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide, by decide, by decide +kernel⟩

theorem ruling2_wrong_model_fails :
    ¬ ∀ st b x q, AllMatch st b → NoneOrPara st → indentAt st b < 4 → Room st →
      lineRest st b = '$' :: '$' :: (x ++ '$' :: '$' :: q) → Clean x → q.head? ≠ some '$' → ¬ Spaces q →
      lastPairDecides st b = asText st b := by
  intro h
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := ruling2_witness
  have := h _ _ _ _ h1 (Or.inl rfl) h2 (room_quote _) h3 clean_x h4 h5
  revert this
  decide +kernel

theorem s9_open_witness :
    AllMatch qn "> \\$$ x".toList ∧ indentAt qn "> \\$$ x".toList < 4 ∧
      lineRest qn "> \\$$ x".toList = '\\' :: '$' :: '$' :: " x".toList ∧
      step qn "> \\$$ x".toList = ⟨[.quote], .para .text⟩ :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem s9_open_wrong_model_fails :
    ¬ ∀ st b t, AllMatch st b → NoneOrPara st → indentAt st b < 4 → Room st →
      lineRest st b = '\\' :: '$' :: '$' :: t → escapedOpens st b = asText st b := by
  intro h
  obtain ⟨h1, h2, h3, -⟩ := s9_open_witness
  have := h _ _ _ h1 (Or.inl rfl) h2 (room_quote _) h3
  revert this
  decide +kernel

def CloserNoEscape (s : List Char) : Prop :=
  ∃ p sp, s = p ++ '$' :: '$' :: sp ∧ Spaces sp ∧ p.getLast? ≠ some '$'

theorem s9_close_witness : backslashRun ([] : List Char) % 2 = 0 ∧ Spaces ([] : List Char) := ⟨rfl, by decide⟩

theorem s9_close_wrong_model_fails :
    ¬ ∀ p sp, backslashRun p % 2 = 0 → Spaces sp → ¬ CloserNoEscape (p ++ '\\' :: '$' :: '$' :: sp) := by
  intro h
  exact h [] [] rfl (by decide) ⟨['\\'], [], rfl, by decide, by decide⟩

theorem s9_keep_witness :
    qm.leaf = .math ∧ AllMatch qm "> a\\$$".toList ∧ content qm "> a\\$$".toList = "a".toList ++ '\\' :: '$' :: '$' :: [] ∧
      backslashRun "a".toList % 2 = 0 ∧ Spaces ([] : List Char) :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide⟩

theorem s9_keep_wrong_model_fails :
    ¬ ∀ st b p sp, st.leaf = .math → AllMatch st b → content st b = p ++ '\\' :: '$' :: '$' :: sp →
      backslashRun p % 2 = 0 → Spaces sp → looseCloser st b = st := by
  intro h
  obtain ⟨h1, h2, h3, h4, h5⟩ := s9_keep_witness
  have := h _ _ _ _ h1 h2 h3 h4 h5
  revert this
  decide +kernel

theorem s10_run_witness :
    AllMatch qn "> $$$x$$$".toList ∧ indentAt qn "> $$$x$$$".toList < 4 ∧
      lineRest qn "> $$$x$$$".toList = '$' :: "$$x$$$".toList ∧ runOf ('$' :: "$$x$$$".toList) '$' ≠ 2 ∧
      ¬ (runOf ('$' :: "$$x$$$".toList) '$' = 4 ∧ Spaces ("$$x$$$".toList.drop 3)) ∧
      step qn "> $$$x$$$".toList = ⟨[.quote], .para .text⟩ :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem s10_run_wrong_model_fails :
    ¬ ∀ st b t, AllMatch st b → NoneOrPara st → indentAt st b < 4 → Room st →
      lineRest st b = '$' :: t → runOf ('$' :: t) '$' ≠ 2 → ¬ (runOf ('$' :: t) '$' = 4 ∧ Spaces (t.drop 3)) →
      tripleOpens st b = asText st b := by
  intro h
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := s10_run_witness
  have := h _ _ _ h1 (Or.inl rfl) h2 (room_quote _) h3 h4 h5
  revert this
  decide +kernel

theorem s10_four_witness :
    AllMatch qn "> $$$$ ".toList ∧ indentAt qn "> $$$$ ".toList < 4 ∧
      lineRest qn "> $$$$ ".toList = '$' :: '$' :: '$' :: '$' :: [' '] ∧ Spaces [' '] ∧
      step qn "> $$$$ ".toList = ⟨[.quote], .none⟩ :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide, by decide +kernel⟩

theorem s10_four_wrong_model_fails :
    ¬ ∀ st b sp, AllMatch st b → NoneOrPara st → indentAt st b < 4 → Room st →
      lineRest st b = '$' :: '$' :: '$' :: '$' :: sp → Spaces sp →
      oneLineOpens st b = ⟨setLastEmptyFalse st.containers, .none⟩ := by
  intro h
  obtain ⟨h1, h2, h3, h4, -⟩ := s10_four_witness
  have := h _ _ _ h1 (Or.inl rfl) h2 (room_quote _) h3 h4
  revert this
  decide +kernel

theorem s10_exact_witness : "x".toList.getLast? ≠ some '$' ∧ Spaces ([] : List Char) := ⟨by decide, by decide⟩

theorem s10_exact_wrong_model_fails :
    ¬ ∀ p sp n, 1 ≤ n → n ≠ 2 → p.getLast? ≠ some '$' → Spaces sp →
      ¬ CloserLoose (p ++ List.replicate n '$' ++ sp) := by
  intro h
  exact h "x".toList [] 3 (by decide) (by decide) (by decide) (by decide) ⟨"x$".toList, [], rfl, by decide⟩

theorem s10_keep_witness :
    qm.leaf = .math ∧ AllMatch qm "> x$$$".toList ∧
      content qm "> x$$$".toList = "x".toList ++ List.replicate 3 '$' ++ [] :=
  ⟨rfl, by decide +kernel, by decide +kernel⟩

theorem s10_keep_wrong_model_fails :
    ¬ ∀ st b p sp n, st.leaf = .math → AllMatch st b → content st b = p ++ List.replicate n '$' ++ sp →
      1 ≤ n → n ≠ 2 → p.getLast? ≠ some '$' → Spaces sp → looseCloser st b = st := by
  intro h
  obtain ⟨h1, h2, h3⟩ := s10_keep_witness
  have := h _ _ _ _ _ h1 h2 h3 (by decide) (by decide) (by decide) (by decide)
  revert this
  decide +kernel

theorem triple_dollar_line_wrong_model_fails : tripleOpens ⟨[], .none⟩ "$$$x$$$".toList ≠ ⟨[], .para .text⟩ := by
  decide +kernel

theorem opener_with_triple_dollars_wrong_model_fails :
    lastPairDecides ⟨[], .none⟩ "$$ x$$$".toList ≠ ⟨[], .math⟩ := by
  decide +kernel

theorem triple_dollars_do_not_close_wrong_model_fails : looseCloser ⟨[], .math⟩ "x$$$".toList ≠ ⟨[], .math⟩ := by
  decide +kernel

theorem ruling2_example_wrong_model_fails : lastPairDecides ⟨[], .none⟩ "$$ a $$ b $$".toList ≠ ⟨[], .para .text⟩ := by
  decide +kernel

def scanLoose (_ : Bool) (s : List Char) : Bool := endsInDollars s

theorem closeScan_wrong_model_fails : ¬ ∀ pd s, scanLoose pd s = true ↔ Closer pd s := by
  intro h
  exact not_closer (pd := false) (s := "x$$$".toList) (by decide +kernel) ((h false _).mp (by decide +kernel))

def openScanAnyPair (_ : Bool) (s : List Char) : Option Bool :=
  if contains s "$$".toList then some true else none

theorem openScan_wrong_model_fails : ¬ ∀ pd s, openScanAnyPair pd s = none ↔ ¬ PairAt Any pd s := by
  intro h
  have hn : ¬ PairAt Any true "$$$".toList := (openScan_none_iff true _).mp (by decide +kernel)
  have := (h true _).mpr hn
  revert this
  decide +kernel

def contentStartPastMarker (st : State) (b : List Char) : Nat := contentStart st b + 1

theorem prev_ok_wrong_model_fails : ¬ ∀ st b, prevNotDollar b (contentStartPastMarker st b) = true := by
  intro h
  have := h ⟨[], .none⟩ "$x".toList
  revert this
  decide +kernel

def blockAtPastIndent (st : State) (b : List Char) : Nat := blockAt st b + 1

theorem prev_ok_block_wrong_model_fails : ¬ ∀ st b, prevNotDollar b (blockAtPastIndent st b) = true := by
  intro h
  have := h ⟨[], .none⟩ "$x".toList
  revert this
  decide +kernel

def stepWithNoCap (cap : Nat) (st : State) (b : List Char) : State :=
  if b.head? = some '>' then ⟨st.containers ++ [.quote], st.leaf⟩ else stepWith cap st b

theorem depth_witness : ([.quote] : List Container).length ≤ 1 := by decide

theorem depth_wrong_model_fails :
    ¬ ∀ cap st b, st.containers.length ≤ cap → (stepWithNoCap cap st b).containers.length ≤ cap := by
  intro h
  have := h 1 ⟨[.quote], .none⟩ ">".toList depth_witness
  revert this
  decide

theorem nesting_wrong_model_fails :
    ¬ ∀ lines : List (List Char),
      (after (fun s l => (stepWithNoCap maxNesting s l, ([] : List Unit))) State.init lines).containers.length ≤
        maxNesting := by
  intro h
  have := h (List.replicate 65 ">".toList)
  revert this
  decide +kernel

def traceSkippingBlank (lines : List (List Char)) : List (List Unit) :=
  StrataParse.trace stepOut State.init (lines.filter (· ≠ []))

theorem steps_wrong_model_fails : ¬ ∀ lines, (traceSkippingBlank lines).length = lines.length := by
  intro h
  have := h [[]]
  revert this
  decide +kernel

theorem clean_escaped_pair : Clean "a\\$$b".toList :=
  ⟨by decide, by decide, by decide, by decide +kernel, no_pair (by decide +kernel)⟩

theorem s3_escaped_pair_inside_witness :
    AllMatch qn "> $$a\\$$b$$".toList ∧ indentAt qn "> $$a\\$$b$$".toList < 4 ∧
      lineRest qn "> $$a\\$$b$$".toList = '$' :: '$' :: ("a\\$$b".toList ++ '$' :: '$' :: []) ∧ Spaces [] ∧
      step qn "> $$a\\$$b$$".toList = ⟨[.quote], .none⟩ :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide, by decide +kernel⟩

def escapeBlindFirstPair : State → List Char → State :=
  override (fun st b => (lineRest st b).take 2 == "$$".toList && contains (lineRest st b) "\\$$".toList)
    (fun st b => asText st b)

theorem s3_escaped_pair_inside_wrong_model_fails :
    escapeBlindFirstPair qn "> $$a\\$$b$$".toList ≠ ⟨[.quote], .none⟩ := by
  decide +kernel

def blankEndsMathEvents (st : State) (b : List Char) : List Event :=
  if st.leaf = .math ∧ b = [] then [.mathLine 0 0, .mathEnd 0] else eventsWith maxNesting st b

theorem s7_events_witness : ∀ l ∈ [([] : List Char)], ¬ Closer false l := by
  intro l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  subst hl
  exact not_closer (by decide +kernel)

theorem s7_events_wrong_model_fails :
    ¬ ∀ ls : List (List Char), (∀ l ∈ ls, ¬ Closer false l) →
      ∀ l ∈ ls, blankEndsMathEvents ⟨[], .math⟩ l = [.mathLine 0 l.length] := by
  intro h
  have := h [[]] s7_events_witness [] (by simp)
  revert this
  decide +kernel

def lazyMathEvents (st : State) (b : List Char) : List Event :=
  if st.leaf = .math ∧ matchedOf st b < st.containers.length then [.mathLine 0 b.length]
  else eventsWith maxNesting st b

theorem s8_events_witness : (eventsWith maxNesting qm "x".toList).head? = some .close := by decide +kernel

theorem s8_events_wrong_model_fails :
    ¬ ∀ st b, st.leaf = .math → matchedOf st b < st.containers.length →
      (lazyMathEvents st b).head? = some .close := by
  intro h
  have := h qm "x".toList rfl (by decide +kernel)
  revert this
  decide +kernel

def setextAfterClosedMath (st : State) (b : List Char) : State × List Event :=
  if st.leaf = .none ∧ (lineRest st b).take 3 = "---".toList then (⟨st.containers, .none⟩, [.setext 2])
  else advance st b

theorem s11_witness :
    AllMatch qn "> --- ".toList ∧ qn.leaf = .none ∧ indentAt qn "> --- ".toList < 4 ∧ Room qn ∧
      lineRest qn "> --- ".toList = '-' :: '-' :: '-' :: [' '] ∧ Spaces [' '] ∧
      advance qn "> --- ".toList = (⟨[.quote], .none⟩, [.rule 2]) :=
  ⟨by decide +kernel, rfl, by decide +kernel, room_quote _, by decide +kernel, by decide, by decide +kernel⟩

theorem s11_wrong_model_fails :
    ¬ ∀ st b sp, AllMatch st b → st.leaf = .none → indentAt st b < 4 → Room st →
      lineRest st b = '-' :: '-' :: '-' :: sp → Spaces sp →
      setextAfterClosedMath st b = (⟨setLastEmptyFalse st.containers, .none⟩, s11Events st b) := by
  intro h
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := s11_witness
  have := h _ _ _ h1 h2 h3 h4 h5 h6
  revert this
  decide +kernel

theorem s11_after_closed_one_line_block :
    advance ⟨[], .none⟩ "$$x$$".toList = (⟨[], .none⟩, [.math 0, .mathLine 2 3, .mathEnd 3]) ∧
      advance ⟨[], .none⟩ "---".toList = (⟨[], .none⟩, [.rule 0]) := by
  decide +kernel

end Model

end StrataParse
