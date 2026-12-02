import StrataParse.Rules

namespace StrataParse.Model

def blockAt (st : State) (b : List Char) : Nat := (nonspace b (cursorOf st b)).1

def indentAt (st : State) (b : List Char) : Nat := indentOf b (cursorOf st b)

def lineRest (st : State) (b : List Char) : List Char := b.drop (blockAt st b)

def Room (st : State) : Prop := st.containers.length < maxNesting ∧ ∀ k, st.containers.getLast? ≠ some (.list k)

def Clean (x : List Char) : Prop :=
  x ≠ [] ∧ x.head? ≠ some '$' ∧ x.getLast? ≠ some '$' ∧ backslashRun x % 2 = 0 ∧ ¬ Pair x

theorem openScan_none_iff (pd : Bool) (s : List Char) : openScan pd s = none ↔ ¬ PairAt Any pd s := by
  match s with
  | [] => simp [openScan, pair_nil]
  | x :: r =>
    by_cases h1 : x = '\\'
    · subst h1
      rw [openScan, pair_cons_backslash]
      exact openScan_none_iff _ _
    · by_cases h2 : x = '$'
      · subst h2
        rw [openScan, pair_cons_dollar]
        by_cases hc : (runOf ('$' :: r) '$' == 2 && !pd) = true
        · simp only [hc, ↓reduceIte]
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hc
          simp [hc, Any]
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]
          rw [openScan_none_iff true]
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true, not_and] at hc
          constructor
          · rintro h (⟨a, b, -⟩ | h')
            · exact hc a b
            · exact h h'
          · intro h h'
            exact h (Or.inr h')
      · rw [pair_cons_other h1 h2]
        have : openScan pd (x :: r) = openScan false r := by
          rw [openScan.eq_def]; simp
        rw [this]
        exact openScan_none_iff false r
termination_by s.length
decreasing_by
  all_goals simp_wf
  all_goals omega

theorem takeWhile_append_of_not {p : Char → Bool} :
    ∀ {x : List Char} (t : List Char), (∃ a ∈ x, p a = false) → (x ++ t).takeWhile p = x.takeWhile p
  | [], _, ⟨_, h, _⟩ => by simp at h
  | y :: x, t, ⟨a, ha, hpa⟩ => by
    by_cases hy : p y = true
    · simp only [List.cons_append, List.takeWhile_cons, hy, ↓reduceIte, List.cons.injEq, true_and]
      rcases List.mem_cons.mp ha with rfl | ha
      · simp [hy] at hpa
      · exact takeWhile_append_of_not t ⟨a, ha, hpa⟩
    · simp [hy]

theorem dropWhile_ne_nil {p : Char → Bool} :
    ∀ {x : List Char}, (∃ a ∈ x, p a = false) → x.dropWhile p ≠ []
  | [], ⟨_, h, _⟩ => by simp at h
  | y :: x, ⟨a, ha, hpa⟩ => by
    by_cases hy : p y = true
    · simp only [List.dropWhile_cons, hy, ↓reduceIte]
      rcases List.mem_cons.mp ha with rfl | ha
      · simp [hy] at hpa
      · exact dropWhile_ne_nil ⟨a, ha, hpa⟩
    · simp [hy]

theorem exists_not_dollar {x : List Char} (hx : x ≠ []) (hl : x.getLast? ≠ some '$') :
    ∃ a ∈ x, (a == '$') = false := by
  refine ⟨x.getLast hx, List.getLast_mem hx, ?_⟩
  rw [List.getLast?_eq_some_getLast hx] at hl
  simpa using hl

theorem runOf_le (l : List Char) (c : Char) : runOf l c ≤ l.length := by
  unfold runOf
  induction l with
  | nil => simp
  | cons y r ih =>
    by_cases h : (y == c) = true
    · simp only [List.takeWhile_cons, h, ↓reduceIte, List.length_cons]; omega
    · simp [h]

theorem backslashRun_two (y : Char) (r : List Char) :
    backslashRun ('\\' :: y :: r) % 2 = backslashRun r % 2 := by
  have := backslashRun_append ['\\', y] r
  simp only [List.cons_append, List.nil_append] at this
  rw [this]
  split
  · rw [backslashRun_all (q := r) ‹_›]
    by_cases hy : y = '\\'
    · subst hy
      have : backslashRun ['\\', '\\'] = 2 := rfl
      omega
    · have : backslashRun ['\\', y] = 0 := by
        have := backslashRun_append ['\\'] [y]
        simp only [List.cons_append, List.nil_append] at this
        rw [this]; simp [hy, backslashRun_single_ne hy]
      omega
  · rfl

theorem dollar_split (r : List Char) :
    '$' :: r = ('$' :: r).takeWhile (· == '$') ++ r.drop (runOf ('$' :: r) '$' - 1) := by
  have hn1 : 1 ≤ runOf ('$' :: r) '$' := by simp [runOf]
  have hD : r.drop (runOf ('$' :: r) '$' - 1) = ('$' :: r).drop (runOf ('$' :: r) '$') := by
    obtain ⟨k, hk⟩ : ∃ k, runOf ('$' :: r) '$' = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hn1).symm⟩
    rw [hk]; simp
  rw [hD]
  unfold runOf
  rw [drop_takeWhile_length]
  exact List.takeWhile_append_dropWhile.symm

theorem openScan_append (t : List Char) (x : List Char) (pd : Bool) (hx : x ≠ [])
    (hl : x.getLast? ≠ some '$') (hb : backslashRun x % 2 = 0) (hn : ¬ PairAt Any pd x) :
    openScan pd (x ++ t) = openScan false t := by
  match x, hx with
  | y :: r, _ =>
    by_cases h1 : y = '\\'
    · subst h1
      match hr0 : r with
      | [] => exact absurd hb (by rw [backslashRun_single_bs]; decide)
      | z :: r' =>
        have e : openScan pd ('\\' :: z :: r' ++ t) = openScan (some z == some '$') (r' ++ t) := by
          rw [List.cons_append, List.cons_append, openScan]
          rfl
        rw [e]
        by_cases hr : r' = []
        · subst hr
          have : z ≠ '$' := by intro e; subst e; simp at hl
          have hz : (z == '$') = false := by simpa using this
          simp only [List.nil_append, Option.some_beq_some, hz]
        · rw [pair_cons_backslash] at hn
          exact openScan_append t r' _ hr (getLast?_cons_ne (getLast?_cons_ne hl (by simp)) hr)
            (by rw [← backslashRun_two z r']; exact hb) hn
    · by_cases h2 : y = '$'
      · subst h2
        have hne := exists_not_dollar (x := '$' :: r) (by simp) hl
        have hrun : runOf ('$' :: (r ++ t)) '$' = runOf ('$' :: r) '$' := by
          unfold runOf
          rw [← List.cons_append, takeWhile_append_of_not t hne]
        have hsplit := dollar_split r
        have hT := dollars_of_takeWhile ('$' :: r)
        generalize hD : r.drop (runOf ('$' :: r) '$' - 1) = D at hsplit
        have hDne : D ≠ [] := by
          have := dropWhile_ne_nil hne
          rw [← drop_takeWhile_length] at this
          intro h
          apply this
          have hn1 : 1 ≤ runOf ('$' :: r) '$' := by simp [runOf]
          obtain ⟨k, hk⟩ : ∃ k, runOf ('$' :: r) '$' = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hn1).symm⟩
          unfold runOf at hk hD
          rw [hk] at hD ⊢
          simpa [← hD] using h
        rw [pair_cons_dollar, hD] at hn
        rw [List.cons_append, openScan, hrun]
        have hc : ¬ ((runOf ('$' :: r) '$' == 2 && !pd) = true) := by
          intro h
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at h
          exact hn (Or.inl ⟨h.1, h.2, trivial⟩)
        rw [Bool.eq_false_iff.mpr hc]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hle : runOf ('$' :: r) '$' - 1 ≤ r.length := by
          have := runOf_le ('$' :: r) '$'
          simp only [List.length_cons] at this
          omega
        rw [List.drop_append_of_le_length hle]
        have hl' : D.getLast? ≠ some '$' := by
          rw [hsplit, getLast?_append_ne hDne] at hl; exact hl
        have hb' : backslashRun D % 2 = 0 := by
          rw [hsplit, backslashRun_append, backslashRun_dollars hT] at hb
          split at hb
          · rw [backslashRun_all ‹_›]; simpa using hb
          · exact hb
        have hn' : ¬ PairAt Any true D := fun h => hn (Or.inr h)
        rw [← hD] at hDne hl' hb' hn'
        exact openScan_append t _ true hDne hl' hb' hn'
      · have e : openScan pd (y :: (r ++ t)) = openScan false (r ++ t) := by
          rw [openScan.eq_def]; simp
        rw [List.cons_append, e]
        by_cases hr : r = []
        · subst hr; rfl
        · rw [pair_cons_other h1 h2] at hn
          exact openScan_append t r false hr (getLast?_cons_ne hl hr)
            (by rwa [backslashRun_cons_ne h1] at hb) hn
termination_by x.length
decreasing_by
  all_goals simp_wf
  all_goals (first | omega | (subst_vars; simp only [List.length_cons] at *; omega))

theorem makeRoom_start (st : State) (hr : Room st) :
    Line.makeRoom maxNesting ⟨st, st.containers.length, true⟩ none =
      (⟨⟨setLastEmptyFalse st.containers, .none⟩, st.containers.length, false⟩, true) := by
  unfold Line.makeRoom Line.closeUnmatched
  simp only [↓reduceIte, List.take_length]
  split
  · rename_i k hk
    exact absurd hk (hr.2 k)
  · simp only [setLastEmptyFalse_length, Prod.mk.injEq, true_and]
    exact decide_eq_true hr.1

theorem makeRoom_start_closed (st : State) (hr : Room st) :
    Line.makeRoom maxNesting (Line.closeUnmatched ⟨st, st.containers.length, true⟩) none =
      (⟨⟨setLastEmptyFalse st.containers, .none⟩, st.containers.length, false⟩, true) := by
  rw [makeRoom_congr (closeUnmatched_idem _), makeRoom_start st hr]

theorem blank_false_of_rest {st : State} {b t : List Char} {d : Char} (hs : lineRest st b = d :: t) :
    ((nonspace b (cursorOf st b)).1 == b.length) = false := by
  unfold lineRest blockAt at hs
  have : (nonspace b (cursorOf st b)).1 < b.length := lt_length_of_drop_head (x := d) (by rw [hs]; rfl)
  simp only [beq_eq_false_iff_ne, ne_eq]
  omega

theorem blankAt_false_of_rest {st : State} {b t : List Char} {d : Char} (hs : lineRest st b = d :: t) :
    blankAt b (cursorOf st b) = false := blank_false_of_rest hs

def Plain (d : Char) : Prop := d = '$' ∨ d = '\\'

theorem plain_facts {d : Char} (hd : Plain d) (b t : List Char) (at_ : Nat) (hs : b.drop at_ = d :: t) :
    (d :: t).head? ≠ some '>' ∧ atx b at_ = none ∧ openFence b at_ = none ∧
      (∀ x, htmlStartAt b at_ x = none) ∧ isSetext (d :: t) = false ∧ isThematic (d :: t) = false ∧
      (∀ i, markerKind (d :: t) i = none) := by
  have hg : b[at_]? = some d := by rw [← List.head?_drop, hs]; rfl
  rcases hd with rfl | rfl <;>
    refine ⟨by simp, by simp [atx, hs, runOf], by simp [openFence, hg], fun x => by simp [htmlStartAt, hg],
      by simp [isSetext], by simp [isThematic], fun i => by simp [markerKind] <;> decide⟩

theorem listMarker_plain {st : State} {b t : List Char} {d : Char} (hd : Plain d) (hs : lineRest st b = d :: t)
    (i : Bool) : listMarker b (cursorOf st b) i = none := by
  have hm := (plain_facts hd b t _ hs).2.2.2.2.2.2 i
  unfold listMarker
  unfold lineRest blockAt at hs
  simp only [hs, hm]
  split <;> rfl

def asText (st : State) (b : List Char) : State :=
  match st.leaf with
  | .para d => ⟨st.containers, .para (d.feed (lineRest st b))⟩
  | _ => ⟨setLastEmptyFalse st.containers, .para (Defs.start.feed (lineRest st b))⟩

def NoneOrPara (st : State) : Prop := st.leaf = .none ∨ st.leaf.isPara = true

theorem dollar_line (st : State) (b t : List Char) (d : Char) (hd : Plain d) (ha : AllMatch st b)
    (hl : NoneOrPara st) (hi : indentAt st b < 4) (hs : lineRest st b = d :: t)
    (hr : Room st) :
    step st b =
      match mathOpen b (blockAt st b) with
      | some .openBlock => ⟨setLastEmptyFalse st.containers, .math⟩
      | some .closed => ⟨setLastEmptyFalse st.containers, .none⟩
      | none => asText st b := by
  obtain ⟨f1, f2, f3, f4, f5, f6, -⟩ := plain_facts hd b t _ hs
  have hlm := listMarker_plain hd hs
  have hnb := blankAt_false_of_rest hs
  have hnb' := blank_false_of_rest hs
  obtain ⟨lf, hlf, hle⟩ : ∃ lf, st.leaf = lf ∧ (lf = .none ∨ ∃ dd, lf = .para dd) := by
    refine ⟨st.leaf, rfl, ?_⟩
    rcases hl with h | h
    · exact Or.inl h
    · revert h; cases st.leaf <;> simp [Leaf.isPara]
  have hleaf : leafStep b st (cursorOf st b) = .inr st := by
    rcases hle with rfl | ⟨dd, rfl⟩ <;> simp [leafStep, hlf, hnb]
  unfold step stepWith
  rw [matchContainers_eq]
  unfold AllMatch at ha
  simp only [ha, beq_self_eq_true, ↓reduceIte, hleaf]
  unfold indentAt at hi
  unfold asText
  unfold lineRest at hs ⊢
  unfold blockAt at hs f2 f3 f4 ⊢
  have hi' : ¬ 4 ≤ indentOf b (cursorOf st b) := by omega
  rw [openBlocks]
  simp only [hi', ↓reduceIte, hs, f1, f2, f3, f4, f5, f6, dite_false, Option.isSome_none, Bool.false_eq_true]
  cases hmo : mathOpen b (nonspace b (cursorOf st b)).1 with
  | some m =>
    simp only [makeRoom_start st hr]
    cases m <;> rfl
  | none =>
    have hmr := makeRoom_start_closed st hr
    rcases hle with rfl | ⟨dd, rfl⟩
    · have e1 : Leaf.isPara .none = false := rfl
      rw [hlf, e1, Bool.and_false, hlm]
      simp [hnb', hmr, Line.setLeaf]
    · have e2 : Leaf.isPara (.para dd) = true := rfl
      rw [hlf, e2, Bool.and_true, hlm]
      simp [hnb', Line.setLeaf, Leaf.feed]

theorem prev_ok_block (st : State) (b : List Char) : prevNotDollar b (blockAt st b) = true :=
  good_block_prev b _ (good_cursor b st.containers)

theorem runOf_two {x : List Char} (h : x.head? ≠ some '$') : runOf ('$' :: '$' :: x) '$' = 2 := by
  simp [runOf, takeWhile_dollar_nil h]

theorem mathOpen_opens (b : List Char) (at_ : Nat) (x : List Char) (hs : b.drop at_ = '$' :: '$' :: x)
    (hx : x.head? ≠ some '$') (hp : prevNotDollar b at_ = true) (hn : ¬ Pair x) :
    mathOpen b at_ = some .openBlock := by
  have : openScan true x = none := (openScan_none_iff true x).mpr hn
  unfold mathOpen
  simp [hs, runOf_two hx, hp, this]

theorem openScan_pair (q : List Char) (hq : q.head? ≠ some '$') :
    openScan false ('$' :: '$' :: q) = some (restBlank q) := by
  rw [openScan]
  simp [runOf_two hq]

theorem mathOpen_one_line (b : List Char) (at_ : Nat) (x q : List Char)
    (hs : b.drop at_ = '$' :: '$' :: (x ++ '$' :: '$' :: q)) (hc : Clean x) (hq : q.head? ≠ some '$')
    (hp : prevNotDollar b at_ = true) :
    mathOpen b at_ = if restBlank q = true then some .closed else none := by
  obtain ⟨hx, hh, hl, hb, hn⟩ := hc
  have hxh : (x ++ '$' :: '$' :: q).head? ≠ some '$' := by
    cases x with
    | nil => exact absurd rfl hx
    | cons y r => simpa using hh
  have ho := openScan_append ('$' :: '$' :: q) x true hx hl hb hn
  rw [openScan_pair q hq] at ho
  unfold mathOpen
  simp only [hs, runOf_two hxh, hp, List.drop_succ_cons, List.drop_zero, ho]
  cases restBlank q <;> simp

theorem mathOpen_run (b : List Char) (at_ : Nat) (t : List Char) (hs : b.drop at_ = '$' :: t)
    (h2 : runOf ('$' :: t) '$' ≠ 2) (h4 : ¬ (runOf ('$' :: t) '$' = 4 ∧ Spaces (t.drop 3))) :
    mathOpen b at_ = none := by
  unfold mathOpen
  have h4' : ¬ (runOf ('$' :: t) '$' = 4 ∧ restBlank (t.drop 3) = true) := by rwa [restBlank_iff]
  simp only [hs, List.drop_succ_cons]
  simp_all

theorem mathOpen_four (b : List Char) (at_ : Nat) (sp : List Char)
    (hs : b.drop at_ = '$' :: '$' :: '$' :: '$' :: sp) (hsp : Spaces sp) : mathOpen b at_ = some .closed := by
  have hr : runOf ('$' :: '$' :: '$' :: '$' :: sp) '$' = 4 := by
    simp [runOf, takeWhile_dollar_nil (spaces_head hsp)]
  have hb : restBlank sp = true := (restBlank_iff sp).mpr hsp
  unfold mathOpen
  simp [hs, hr, hb]

theorem mathOpen_backslash (b : List Char) (at_ : Nat) (t : List Char) (hs : b.drop at_ = '\\' :: t) :
    mathOpen b at_ = none := by
  unfold mathOpen
  simp [hs, runOf]

theorem s1_opener_opens_math (st : State) (b x : List Char) (ha : AllMatch st b) (hl : st.leaf = .none)
    (hi : indentAt st b < 4) (hr : Room st) (hs : lineRest st b = '$' :: '$' :: x)
    (hx : x.head? ≠ some '$') (hn : ¬ Pair x) :
    step st b = ⟨setLastEmptyFalse st.containers, .math⟩ := by
  rw [dollar_line st b ('$' :: x) '$' (Or.inl rfl) ha (Or.inl hl) hi hs hr,
    mathOpen_opens b _ x hs hx (prev_ok_block st b) hn]

theorem s6_opener_interrupts_paragraph (st : State) (b x : List Char) (ha : AllMatch st b)
    (hl : st.leaf.isPara = true) (hi : indentAt st b < 4) (hr : Room st) (hs : lineRest st b = '$' :: '$' :: x)
    (hx : x.head? ≠ some '$') (hn : ¬ Pair x) :
    step st b = ⟨setLastEmptyFalse st.containers, .math⟩ := by
  rw [dollar_line st b ('$' :: x) '$' (Or.inl rfl) ha (Or.inr hl) hi hs hr,
    mathOpen_opens b _ x hs hx (prev_ok_block st b) hn]

theorem s3_one_line_display_block (st : State) (b x q : List Char) (ha : AllMatch st b)
    (hl : NoneOrPara st) (hi : indentAt st b < 4) (hr : Room st)
    (hs : lineRest st b = '$' :: '$' :: (x ++ '$' :: '$' :: q)) (hc : Clean x) (hq : Spaces q) :
    step st b = ⟨setLastEmptyFalse st.containers, .none⟩ := by
  rw [dollar_line st b _ '$' (Or.inl rfl) ha hl hi hs hr,
    mathOpen_one_line b _ x q hs hc (spaces_head hq) (prev_ok_block st b), (restBlank_iff q).mpr hq]
  rfl

theorem ruling2_first_pair_decides (st : State) (b x q : List Char) (ha : AllMatch st b)
    (hl : NoneOrPara st) (hi : indentAt st b < 4) (hr : Room st)
    (hs : lineRest st b = '$' :: '$' :: (x ++ '$' :: '$' :: q)) (hc : Clean x) (hq : q.head? ≠ some '$')
    (ht : ¬ Spaces q) : step st b = asText st b := by
  have hb : restBlank q = false := by
    cases h : restBlank q
    · rfl
    · exact absurd ((restBlank_iff q).mp h) ht
  rw [dollar_line st b _ '$' (Or.inl rfl) ha hl hi hs hr,
    mathOpen_one_line b _ x q hs hc hq (prev_ok_block st b), hb]
  rfl

theorem s9_escaped_dollars_never_open (st : State) (b t : List Char) (ha : AllMatch st b)
    (hl : NoneOrPara st) (hi : indentAt st b < 4) (hr : Room st)
    (hs : lineRest st b = '\\' :: '$' :: '$' :: t) : step st b = asText st b := by
  rw [dollar_line st b _ '\\' (Or.inr rfl) ha hl hi hs hr, mathOpen_backslash b _ _ hs]

theorem s10_dollar_run_other_than_two_is_text (st : State) (b t : List Char) (ha : AllMatch st b)
    (hl : NoneOrPara st) (hi : indentAt st b < 4) (hr : Room st)
    (hs : lineRest st b = '$' :: t) (h2 : runOf ('$' :: t) '$' ≠ 2)
    (h4 : ¬ (runOf ('$' :: t) '$' = 4 ∧ Spaces (t.drop 3))) : step st b = asText st b := by
  rw [dollar_line st b _ '$' (Or.inl rfl) ha hl hi hs hr, mathOpen_run b _ t hs h2 h4]

theorem s10_four_dollars_are_an_empty_block (st : State) (b sp : List Char) (ha : AllMatch st b)
    (hl : NoneOrPara st) (hi : indentAt st b < 4) (hr : Room st)
    (hs : lineRest st b = '$' :: '$' :: '$' :: '$' :: sp) (hsp : Spaces sp) :
    step st b = ⟨setLastEmptyFalse st.containers, .none⟩ := by
  rw [dollar_line st b _ '$' (Or.inl rfl) ha hl hi hs hr, mathOpen_four b _ sp hs hsp]

theorem rev_dropWhile_spaces (A sp : List Char) (hsp : Spaces sp)
    (hA : ∀ x, A.getLast? = some x → isSpace x = false) :
    (A ++ sp).reverse.dropWhile isSpace = A.reverse := by
  rw [List.reverse_append, List.dropWhile_append_of_pos (fun a ha => hsp a (List.mem_reverse.mp ha))]
  cases hr : A.reverse with
  | nil => rfl
  | cons y r =>
    have : A.getLast? = some y := by rw [← List.head?_reverse, hr]; rfl
    simp [hA y this]

theorem closer_tail {pd : Bool} {s : List Char} (h : Closer pd s) :
    ∃ p, s.reverse.dropWhile isSpace = '$' :: '$' :: p.reverse ∧ p.getLast? ≠ some '$' ∧
      backslashRun p % 2 = 0 := by
  obtain ⟨p, q, hs, ⟨-, hq⟩, hl, hb, -⟩ := h
  refine ⟨p, ?_, hl, hb⟩
  have := rev_dropWhile_spaces (p ++ ['$', '$']) q hq (fun x hx => by
    rw [List.getLast?_append] at hx
    simp at hx
    subst hx
    rfl)
  rw [hs, show p ++ '$' :: '$' :: q = p ++ ['$', '$'] ++ q by simp, this]
  simp

theorem s10_closer_is_exactly_two (pd : Bool) (p sp : List Char) (n : Nat) (hn : 1 ≤ n) (h2 : n ≠ 2)
    (hp : p.getLast? ≠ some '$') (hsp : Spaces sp) : ¬ Closer pd (p ++ List.replicate n '$' ++ sp) := by
  intro h
  obtain ⟨p', e, hl', -⟩ := closer_tail h
  have hlast : ∀ x, (p ++ List.replicate n '$').getLast? = some x → isSpace x = false := by
    intro x hx
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [List.getLast?_append, List.replicate_succ', List.getLast?_append] at hx
    simp at hx
    subst hx
    rfl
  rw [rev_dropWhile_spaces _ sp hsp hlast, List.reverse_append, List.reverse_replicate] at e
  have := congrArg (List.takeWhile (· == '$')) e
  rw [List.takeWhile_append_of_pos (fun a ha => by simp [List.eq_of_mem_replicate ha])] at this
  rw [takeWhile_dollar_nil (by rwa [List.head?_reverse])] at this
  simp only [List.takeWhile_cons, BEq.rfl, ↓reduceIte, List.append_nil] at this
  rw [takeWhile_dollar_nil (by rwa [List.head?_reverse])] at this
  have := congrArg List.length this
  simp at this
  omega

theorem s9_escaped_closer_does_not_close (pd : Bool) (p sp : List Char) (hb : backslashRun p % 2 = 0)
    (hsp : Spaces sp) : ¬ Closer pd (p ++ '\\' :: '$' :: '$' :: sp) := by
  intro h
  obtain ⟨p', e, -, hb'⟩ := closer_tail h
  have hlast : ∀ x, (p ++ ['\\', '$', '$']).getLast? = some x → isSpace x = false := by
    intro x hx
    rw [List.getLast?_append] at hx
    simp at hx
    subst hx
    rfl
  rw [show p ++ '\\' :: '$' :: '$' :: sp = p ++ ['\\', '$', '$'] ++ sp by simp,
    rev_dropWhile_spaces _ sp hsp hlast] at e
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.cons.injEq, true_and] at e
  have hp' : p' = p ++ ['\\'] := by
    rw [← List.reverse_reverse p', ← e]
    simp
  rw [hp', backslashRun_append] at hb'
  simp at hb'
  omega

theorem s9_escaped_closer_keeps_math (st : State) (b p sp : List Char) (hm : st.leaf = .math)
    (ha : AllMatch st b) (hc : content st b = p ++ '\\' :: '$' :: '$' :: sp) (hb : backslashRun p % 2 = 0)
    (hsp : Spaces sp) : step st b = st :=
  s5_markdown_inside_math_is_raw st b hm ha (by rw [hc]; exact s9_escaped_closer_does_not_close false p sp hb hsp)

theorem s10_inexact_closer_keeps_math (st : State) (b p sp : List Char) (n : Nat) (hm : st.leaf = .math)
    (ha : AllMatch st b) (hc : content st b = p ++ List.replicate n '$' ++ sp) (hn : 1 ≤ n) (h2 : n ≠ 2)
    (hp : p.getLast? ≠ some '$') (hsp : Spaces sp) : step st b = st :=
  s5_markdown_inside_math_is_raw st b hm ha (by rw [hc]; exact s10_closer_is_exactly_two false p sp n hn h2 hp hsp)

theorem triple_dollar_line_is_a_paragraph : step ⟨[], .none⟩ "$$$x$$$".toList = ⟨[], .para .text⟩ := by
  decide +kernel

theorem opener_with_triple_dollars_stays_open : step ⟨[], .none⟩ "$$ x$$$".toList = ⟨[], .math⟩ := by
  decide +kernel

theorem triple_dollars_do_not_close : step ⟨[], .math⟩ "x$$$".toList = ⟨[], .math⟩ := by
  decide +kernel

theorem ruling2_example : step ⟨[], .none⟩ "$$ a $$ b $$".toList = ⟨[], .para .text⟩ := by
  decide +kernel

instance (st : State) (b : List Char) : Decidable (AllMatch st b) := inferInstanceAs (Decidable (_ = _))

instance (s : List Char) : Decidable (Spaces s) := inferInstanceAs (Decidable (∀ x ∈ s, isSpace x = true))

end StrataParse.Model
