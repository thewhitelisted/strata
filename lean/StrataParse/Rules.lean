import StrataParse.Cursor

namespace StrataParse.Model

def cursorOf (st : State) (b : List Char) : Cur := (matchContainers b st.containers ⟨0, 0, false⟩ 0).1

def matchedOf (st : State) (b : List Char) : Nat := (matchContainers b st.containers ⟨0, 0, false⟩ 0).2

def AllMatch (st : State) (b : List Char) : Prop := matchedOf st b = st.containers.length

def contentStart (st : State) (b : List Char) : Nat :=
  (cursorOf st b).pos + (if (cursorOf st b).part then 1 else 0)

def content (st : State) (b : List Char) : List Char := b.drop (contentStart st b)

def PrevOk (st : State) (b : List Char) : Prop := prevNotDollar b (contentStart st b) = true

theorem prev_ok (st : State) (b : List Char) : PrevOk st b :=
  good_content_prev b _ (good_cursor b st.containers)

def Spaces (s : List Char) : Prop := ∀ x ∈ s, isSpace x = true

def leadingBackslashes : List Char → Nat
  | '\\' :: r => leadingBackslashes r + 1
  | _ => 0

def backslashRun (p : List Char) : Nat := leadingBackslashes p.reverse

def PairAt (R : List Char → Prop) (pd : Bool) (s : List Char) : Prop :=
  ∃ p q, s = p ++ '$' :: '$' :: q ∧ (q.head? ≠ some '$' ∧ R q) ∧ p.getLast? ≠ some '$' ∧
    backslashRun p % 2 = 0 ∧ (p = [] → pd = false)

def Closer (pd : Bool) (s : List Char) : Prop := PairAt Spaces pd s

def Any (_ : List Char) : Prop := True

def Pair (s : List Char) : Prop := PairAt Any true s

theorem parse_steps_each_line_once (lines : List (List Char)) :
    (StrataParse.trace stepOut State.init lines).length = lines.length ∧
      (states stepOut State.init lines).length = lines.length + 1 :=
  ⟨trace_length stepOut State.init lines, states_length stepOut State.init lines⟩

theorem leadingBackslashes_append (l₁ l₂ : List Char) :
    leadingBackslashes (l₁ ++ l₂) =
      if l₁.all (· == '\\') then l₁.length + leadingBackslashes l₂ else leadingBackslashes l₁ := by
  induction l₁ with
  | nil => simp
  | cons x r ih =>
    by_cases hx : x = '\\'
    · subst hx
      have e1 : leadingBackslashes ('\\' :: (r ++ l₂)) = leadingBackslashes (r ++ l₂) + 1 := rfl
      have e2 : leadingBackslashes ('\\' :: r) = leadingBackslashes r + 1 := rfl
      have hall : ('\\' :: r).all (· == '\\') = r.all (· == '\\') := by simp
      rw [List.cons_append, e1, ih, e2, hall, List.length_cons]
      by_cases ha : r.all (· == '\\') = true
      · simp only [ha, ↓reduceIte]; omega
      · simp only [Bool.not_eq_true] at ha
        simp only [ha, Bool.false_eq_true, ↓reduceIte]
    · have h1 : leadingBackslashes (x :: (r ++ l₂)) = 0 := by
        unfold leadingBackslashes; split <;> simp_all
      have h2 : leadingBackslashes (x :: r) = 0 := by
        unfold leadingBackslashes; split <;> simp_all
      simp [h1, h2, hx]

theorem backslashRun_append (a q : List Char) :
    backslashRun (a ++ q) = if q.all (· == '\\') then backslashRun a + q.length else backslashRun q := by
  unfold backslashRun
  rw [List.reverse_append, leadingBackslashes_append]
  simp only [List.all_reverse, List.length_reverse]
  split <;> omega

theorem backslashRun_nil : backslashRun [] = 0 := rfl

theorem backslashRun_single_ne {x : Char} (hx : x ≠ '\\') : backslashRun [x] = 0 := by
  unfold backslashRun leadingBackslashes
  split <;> simp_all

theorem backslashRun_single_bs : backslashRun ['\\'] = 1 := rfl

theorem spaces_no_dollar {sp : List Char} (h : Spaces sp) : '$' ∉ sp := by
  intro hm
  have := h _ hm
  simp [isSpace] at this

theorem backslashRun_all {q : List Char} (h : q.all (· == '\\') = true) : backslashRun q = q.length := by
  have := backslashRun_append [] q
  simp only [List.nil_append, h, ↓reduceIte, backslashRun_nil, Nat.zero_add] at this
  exact this

theorem backslashRun_cons_ne {x : Char} (hx : x ≠ '\\') (q : List Char) :
    backslashRun (x :: q) = backslashRun q := by
  have := backslashRun_append [x] q
  simp only [List.singleton_append] at this
  rw [this]
  split
  · rw [backslashRun_single_ne hx, backslashRun_all ‹_›]; simp
  · rfl

theorem backslashRun_dollars {T : List Char} (h : ∀ x ∈ T, x = '$') : backslashRun T = 0 := by
  unfold backslashRun
  cases hr : T.reverse with
  | nil => rfl
  | cons y t =>
    have : y ∈ T := by rw [← List.mem_reverse, hr]; simp
    have hy := h y this
    subst hy
    rfl

theorem getLast?_cons_ne {y : Char} {p : List Char} (h : (y :: p).getLast? ≠ some '$') (hp : p ≠ []) :
    p.getLast? ≠ some '$' := by
  rwa [List.getLast?_cons, List.getLast?_eq_some_getLast hp, Option.getD_some, ← List.getLast?_eq_some_getLast hp] at h

theorem getLast?_cons_of_ne {y : Char} {p : List Char} (h : p.getLast? ≠ some '$') (hp : p ≠ []) :
    (y :: p).getLast? ≠ some '$' := by
  rwa [List.getLast?_cons, List.getLast?_eq_some_getLast hp, Option.getD_some, ← List.getLast?_eq_some_getLast hp]

theorem pair_nil {R : List Char → Prop} (pd : Bool) : ¬ PairAt R pd [] := by
  rintro ⟨p, sp, hs, -⟩
  cases p <;> simp at hs

theorem pair_cons_other {R : List Char → Prop} {x : Char} (h1 : x ≠ '\\') (h2 : x ≠ '$') (pd : Bool)
    (r : List Char) : PairAt R pd (x :: r) ↔ PairAt R false r := by
  constructor
  · rintro ⟨p, sp, hs, hsp, hl, hb, -⟩
    cases p with
    | nil => simp at hs; exact absurd hs.1 h2
    | cons y p' =>
      simp only [List.cons_append, List.cons.injEq] at hs
      obtain ⟨rfl, hr⟩ := hs
      refine ⟨p', sp, hr, hsp, ?_, ?_, fun _ => rfl⟩
      · by_cases hp : p' = []
        · subst hp; simp
        · exact getLast?_cons_ne hl hp
      · rwa [backslashRun_cons_ne h1] at hb
  · rintro ⟨p', sp, hr, hsp, hl, hb, -⟩
    refine ⟨x :: p', sp, by simp [hr], hsp, ?_, ?_, fun h => by simp at h⟩
    · by_cases hp : p' = []
      · subst hp; simpa using h2
      · exact getLast?_cons_of_ne hl hp
    · rwa [backslashRun_cons_ne h1]

theorem pair_cons_backslash {R : List Char → Prop} (pd : Bool) (r : List Char) :
    PairAt R pd ('\\' :: r) ↔ PairAt R (r.head? == some '$') (r.drop 1) := by
  cases r with
  | nil =>
    simp only [List.drop_nil]
    constructor
    · rintro ⟨p, sp, hs, -⟩
      cases p with
      | nil => simp at hs
      | cons y p' => cases p' <;> simp at hs
    · intro h; exact absurd h (pair_nil _)
  | cons y r' =>
    simp only [List.head?_cons, List.drop_succ_cons, List.drop_zero]
    constructor
    · rintro ⟨p, sp, hs, hsp, hl, hb, -⟩
      cases p with
      | nil => simp at hs
      | cons z p0 =>
        simp only [List.cons_append, List.cons.injEq] at hs
        obtain ⟨rfl, hr⟩ := hs
        cases p0 with
        | nil =>
          simp at hr
          exact absurd hb (by rw [backslashRun_single_bs]; decide)
        | cons w p1 =>
          simp only [List.cons_append, List.cons.injEq] at hr
          obtain ⟨rfl, hr⟩ := hr
          refine ⟨p1, sp, hr, hsp, ?_, ?_, ?_⟩
          · by_cases hp : p1 = []
            · subst hp; simp
            · exact getLast?_cons_ne (getLast?_cons_ne hl (by simp)) hp
          · have := backslashRun_append ['\\', y] p1
            simp only [List.cons_append, List.nil_append] at this
            rw [this] at hb
            split at hb
            · rw [backslashRun_all ‹_›]
              by_cases hy : y = '\\'
              · subst hy
                have : backslashRun ['\\', '\\'] = 2 := rfl
                omega
              · have : backslashRun ['\\', y] = 0 := by
                  have := backslashRun_append ['\\'] [y]
                  simp only [List.cons_append, List.nil_append] at this
                  rw [this]; simp [hy, backslashRun_single_ne hy]
                omega
            · exact hb
          · intro hp
            subst hp
            have : y ≠ '$' := by
              intro hy; subst hy; simp at hl
            simpa using this
    · rintro ⟨p1, sp, hr, hsp, hl, hb, hn⟩
      refine ⟨'\\' :: y :: p1, sp, by simp [hr], hsp, ?_, ?_, fun h => by simp at h⟩
      · by_cases hp : p1 = []
        · subst hp
          have : y ≠ '$' := by
            intro hy; subst hy; simp at hn
          simpa using this
        · exact getLast?_cons_of_ne (getLast?_cons_of_ne hl hp) (by simp)
      · have := backslashRun_append ['\\', y] p1
        simp only [List.cons_append, List.nil_append] at this
        rw [this]
        split
        · rw [backslashRun_all ‹_›] at hb
          by_cases hy : y = '\\'
          · subst hy
            have : backslashRun ['\\', '\\'] = 2 := rfl
            omega
          · have : backslashRun ['\\', y] = 0 := by
              have := backslashRun_append ['\\'] [y]
              simp only [List.cons_append, List.nil_append] at this
              rw [this]; simp [hy, backslashRun_single_ne hy]
            omega
        · exact hb

theorem drop_takeWhile_length (p : Char → Bool) :
    ∀ l : List Char, l.drop (l.takeWhile p).length = l.dropWhile p
  | [] => rfl
  | x :: r => by
    by_cases h : p x = true
    · simp [h, drop_takeWhile_length p r]
    · simp [h]

theorem take_takeWhile_length (p : Char → Bool) :
    ∀ l : List Char, l.take (l.takeWhile p).length = l.takeWhile p
  | [] => rfl
  | x :: r => by
    by_cases h : p x = true
    · simp [h, take_takeWhile_length p r]
    · simp [h]

theorem mem_takeWhile {p : Char → Bool} : ∀ {l : List Char} {x : Char}, x ∈ l.takeWhile p → p x = true
  | [], _, h => by simp at h
  | y :: r, x, h => by
    by_cases hy : p y = true
    · simp only [List.takeWhile_cons, hy, ↓reduceIte, List.mem_cons] at h
      rcases h with rfl | h
      · exact hy
      · exact mem_takeWhile h
    · simp [hy] at h

theorem dollars_of_takeWhile (l : List Char) : ∀ x ∈ l.takeWhile (· == '$'), x = '$' := by
  intro x hx
  simpa using mem_takeWhile hx

theorem getLast?_append_ne {a q : List Char} (h : q ≠ []) : (a ++ q).getLast? = q.getLast? := by
  rw [List.getLast?_append]
  cases hq : q.getLast? with
  | none => simp_all
  | some x => rfl

theorem spaces_head_ne_dollar {sp : List Char} (hsp : Spaces sp) : sp.takeWhile (· == '$') = [] := by
  cases sp with
  | nil => rfl
  | cons z t =>
    have hz := hsp z (by simp)
    have : z ≠ '$' := by intro e; subst e; simp [isSpace] at hz
    simp [this]

theorem takeWhile_dollar_nil {q : List Char} (h : q.head? ≠ some '$') : q.takeWhile (· == '$') = [] := by
  cases q with
  | nil => rfl
  | cons z t =>
    have : z ≠ '$' := by intro e; subst e; simp at h
    simp [this]

theorem head_ne_of_run_two {r : List Char} (h : runOf ('$' :: '$' :: r) '$' = 2) : r.head? ≠ some '$' := by
  intro e
  cases r with
  | nil => simp at e
  | cons z t =>
    simp only [List.head?_cons, Option.some.injEq] at e
    subst e
    simp [runOf] at h

theorem restBlank_iff (s : List Char) : restBlank s = true ↔ Spaces s := by
  simp [restBlank, Spaces, List.all_eq_true]

theorem spaces_head {sp : List Char} (h : Spaces sp) : sp.head? ≠ some '$' := by
  cases sp with
  | nil => simp
  | cons z t =>
    have hz := h z (by simp)
    intro e
    simp only [List.head?_cons, Option.some.injEq] at e
    subst e
    simp [isSpace] at hz

theorem pair_cons_dollar {R : List Char → Prop} (pd : Bool) (r : List Char) :
    PairAt R pd ('$' :: r) ↔
      (runOf ('$' :: r) '$' = 2 ∧ pd = false ∧ R r.tail) ∨
        PairAt R true (r.drop (runOf ('$' :: r) '$' - 1)) := by
  have hn1 : 1 ≤ runOf ('$' :: r) '$' := by simp [runOf]
  have hD : r.drop (runOf ('$' :: r) '$' - 1) = ('$' :: r).drop (runOf ('$' :: r) '$') := by
    obtain ⟨k, hk⟩ : ∃ k, runOf ('$' :: r) '$' = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hn1).symm⟩
    rw [hk]; simp
  rw [hD]
  constructor
  · rintro ⟨p, sp, hps, hsp, hl, hb, hn⟩
    by_cases hp : p = []
    · subst hp
      left
      simp only [List.nil_append, List.cons.injEq, true_and] at hps
      subst hps
      refine ⟨?_, hn rfl, ?_⟩
      · simp [runOf, takeWhile_dollar_nil hsp.1]
      · exact hsp.2
    · right
      have hT := dollars_of_takeWhile ('$' :: r)
      have h2 : ('$' :: r).take (runOf ('$' :: r) '$') = ('$' :: r).takeWhile (· == '$') :=
        take_takeWhile_length _ _
      generalize ('$' :: r).takeWhile (· == '$') = T at hT h2
      generalize runOf ('$' :: r) '$' = n at h2 ⊢
      rw [hps] at h2 ⊢
      have hlen : n < p.length := by
        apply Nat.lt_of_not_le
        intro hle
        have hpre : p = T.take p.length := by
          rw [← h2, List.take_take, Nat.min_eq_left hle, List.take_append_of_le_length (Nat.le_refl _)]
          simp
        obtain ⟨y, hy⟩ : ∃ y, p.getLast? = some y := by
          cases hq : p.getLast? with
          | none => exact absurd (List.getLast?_eq_none_iff.mp hq) hp
          | some y => exact ⟨y, rfl⟩
        have hmem : y ∈ p := List.mem_of_getLast? hy
        rw [hpre] at hmem
        exact hl (by rw [hy, hT y (List.mem_of_mem_take hmem)])
      have hne : p.drop n ≠ [] := by
        intro h
        have := congrArg List.length h
        rw [List.length_drop] at this
        simp at this
        omega
      have htake : p.take n = T := by
        rw [← h2, List.take_append_of_le_length (Nat.le_of_lt hlen)]
      have hpp : p = p.take n ++ p.drop n := (List.take_append_drop _ _).symm
      refine ⟨p.drop n, sp, by rw [List.drop_append_of_le_length (Nat.le_of_lt hlen)], hsp, ?_, ?_,
        fun h => absurd h hne⟩
      · rw [hpp, getLast?_append_ne hne] at hl; exact hl
      · rw [hpp, backslashRun_append, htake, backslashRun_dollars hT] at hb
        split at hb
        · rw [backslashRun_all ‹_›]; simpa using hb
        · exact hb
  · rintro (⟨h2, hpd, hrb⟩ | ⟨p'', sp, hD', hsp, hl, hb, hn⟩)
    · cases r with
      | nil => simp [runOf] at h2
      | cons y r2 =>
        by_cases hy : y = '$'
        · subst hy
          exact ⟨[], r2, rfl, ⟨head_ne_of_run_two h2, hrb⟩, by simp, by simp [backslashRun_nil], fun _ => hpd⟩
        · simp [runOf, hy] at h2
    · have hne : p'' ≠ [] := by
        intro h; have := hn h; simp at this
      have hT := dollars_of_takeWhile ('$' :: r)
      have hsplit : '$' :: r = ('$' :: r).takeWhile (· == '$') ++ ('$' :: r).drop (runOf ('$' :: r) '$') := by
        unfold runOf; rw [drop_takeWhile_length]; exact List.takeWhile_append_dropWhile.symm
      refine ⟨('$' :: r).takeWhile (· == '$') ++ p'', sp, ?_, hsp, ?_, ?_, fun h => by simp at h⟩
      · calc '$' :: r = _ := hsplit
          _ = _ := by rw [hD', List.append_assoc]
      · rw [getLast?_append_ne hne]; exact hl
      · rw [backslashRun_append]
        split
        · rw [backslashRun_dollars hT]; rw [backslashRun_all ‹_›] at hb; simpa using hb
        · exact hb

theorem closeScan_iff (pd : Bool) (s : List Char) : closeScan pd s = true ↔ Closer pd s := by
  match s with
  | [] => simp [closeScan, Closer, pair_nil]
  | x :: r =>
    by_cases h1 : x = '\\'
    · subst h1
      unfold Closer
      rw [closeScan, pair_cons_backslash]
      exact closeScan_iff _ _
    · by_cases h2 : x = '$'
      · subst h2
        unfold Closer
        rw [closeScan, pair_cons_dollar, ← restBlank_iff]
        by_cases hc : (runOf ('$' :: r) '$' == 2 && !pd && restBlank r.tail) = true
        · simp only [hc, ↓reduceIte]
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hc
          simp [hc]
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]
          rw [closeScan_iff true]
          simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true, not_and] at hc
          constructor
          · intro h; exact Or.inr h
          · rintro (⟨a, b, c⟩ | h)
            · exact absurd c (hc ⟨a, b⟩)
            · exact h
      · unfold Closer
        rw [pair_cons_other h1 h2]
        have : closeScan pd (x :: r) = closeScan false r := by
          rw [closeScan.eq_def]; simp
        rw [this]
        exact closeScan_iff false r
termination_by s.length
decreasing_by
  all_goals simp_wf
  all_goals omega

theorem closer_spaces {s : List Char} (h : Spaces s) (pd : Bool) : ¬ Closer pd s := by
  rintro ⟨p, sp, rfl, -⟩
  exact spaces_no_dollar h (by simp)

theorem matchContainers_eq (st : State) (b : List Char) :
    matchContainers b st.containers ⟨0, 0, false⟩ 0 = (cursorOf st b, matchedOf st b) := rfl

theorem math_line (st : State) (b : List Char) (hm : st.leaf = .math) (ha : AllMatch st b) :
    step st b =
      if closeScan (!prevNotDollar b (contentStart st b)) (content st b) then ⟨st.containers, .none⟩
      else st := by
  unfold step stepWith
  rw [matchContainers_eq]
  unfold AllMatch at ha
  unfold content
  by_cases hc : closeScan (!prevNotDollar b (contentStart st b)) (b.drop (contentStart st b)) = true
  · simp only [ha, beq_self_eq_true, ↓reduceIte, leafStep, hm, Cur.start]
    unfold contentStart at hc
    simp [hc, contentStart]
  · simp only [ha, beq_self_eq_true, ↓reduceIte, leafStep, hm, Cur.start]
    unfold contentStart at hc
    simp [hc, contentStart]

theorem s2_closer_closes_math (st : State) (b : List Char) (hm : st.leaf = .math) (ha : AllMatch st b) :
    (step st b = ⟨st.containers, .none⟩ ↔ Closer false (content st b)) ∧
      (¬ Closer false (content st b) → step st b = st) := by
  rw [math_line st b hm ha]
  have hp := prev_ok st b
  unfold PrevOk at hp
  rw [hp, Bool.not_true, ← closeScan_iff]
  constructor
  · split
    · simp_all
    · rename_i h
      constructor
      · intro he
        have := congrArg State.leaf he
        simp [hm] at this
      · intro h'
        exact absurd h' h
  · intro h
    simp [h]

theorem s2_bare_line_closes (st : State) (b : List Char) (hm : st.leaf = .math) (ha : AllMatch st b)
    (sp : List Char) (hsp : Spaces sp) (hc : content st b = '$' :: '$' :: sp) :
    step st b = ⟨st.containers, .none⟩ :=
  (s2_closer_closes_math st b hm ha).1.mpr
    ⟨[], sp, by simp [hc], ⟨spaces_head hsp, hsp⟩, by simp, rfl, fun _ => rfl⟩

theorem s4_blank_line_keeps_math (st : State) (b : List Char) (hm : st.leaf = .math) (ha : AllMatch st b)
    (hb : Spaces (content st b)) : step st b = st := by
  rw [math_line st b hm ha]
  have := closer_spaces hb (!prevNotDollar b (contentStart st b))
  rw [← closeScan_iff] at this
  simp [this]

theorem s5_markdown_inside_math_is_raw (st : State) (b : List Char) (hm : st.leaf = .math)
    (ha : AllMatch st b) (hn : ¬ Closer false (content st b)) : step st b = st :=
  (s2_closer_closes_math st b hm ha).2 hn

theorem four_dollars_not_closer (sp : List Char) (hsp : Spaces sp) (pd : Bool) :
    ¬ Closer pd ('$' :: '$' :: '$' :: '$' :: sp) := by
  have hsp' : sp.takeWhile (· == '$') = [] := by
    cases sp with
    | nil => rfl
    | cons z t =>
      have hz := hsp z (by simp)
      have : z ≠ '$' := by intro e; subst e; simp [isSpace] at hz
      simp [this]
  have hrun : runOf ('$' :: '$' :: '$' :: '$' :: sp) '$' = 4 := by
    simp [runOf, hsp']
  unfold Closer
  rw [pair_cons_dollar, hrun]
  rintro (⟨h, -⟩ | h)
  · exact absurd h (by decide)
  · exact closer_spaces hsp true (show PairAt Spaces true sp by simpa using h)

theorem ruling1_four_dollars_keep_math_open (st : State) (b : List Char) (hm : st.leaf = .math)
    (ha : AllMatch st b) (sp : List Char) (hsp : Spaces sp)
    (hc : content st b = '$' :: '$' :: '$' :: '$' :: sp) : step st b = st := by
  rw [math_line st b hm ha, hc]
  have := four_dollars_not_closer sp hsp (!prevNotDollar b (contentStart st b))
  rw [← closeScan_iff] at this
  simp [this]

theorem top_level_all_match (b : List Char) (leaf : Leaf) : AllMatch ⟨[], leaf⟩ b := rfl

theorem top_level_content (b : List Char) (leaf : Leaf) : content ⟨[], leaf⟩ b = b := rfl

theorem s7_unclosed_math_runs_to_the_end (ls : List (List Char)) (h : ∀ l ∈ ls, ¬ Closer false l) :
    after stepOut ⟨[], .math⟩ ls = ⟨[], .math⟩ := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    have hl : step ⟨[], .math⟩ l = ⟨[], .math⟩ :=
      s5_markdown_inside_math_is_raw _ l rfl (top_level_all_match l _)
        (by rw [top_level_content]; exact h l (by simp))
    simp only [after, stepOut, hl]
    exact ih (fun l' hl' => h l' (by simp [hl']))

theorem closeUnmatched_idem (l : Line) : l.closeUnmatched.closeUnmatched = l.closeUnmatched := by
  unfold Line.closeUnmatched
  split <;> simp_all

theorem makeRoom_congr {l l' : Line} (h : l.closeUnmatched = l'.closeUnmatched) (cap : Nat)
    (item : Option ListKind) : l.makeRoom cap item = l'.makeRoom cap item := by
  unfold Line.makeRoom
  rw [h]

theorem openBlocks_close (cap : Nat) (b : List Char) (l l' : Line) (c : Cur) (o : Bool)
    (h : l.closeUnmatched = l'.closeUnmatched) :
    openBlocks cap b false l c false false o = openBlocks cap b false l' c false false o := by
  rw [openBlocks, openBlocks]
  simp only [makeRoom_congr h, h, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

theorem matchContainers_ge (b : List Char) :
    ∀ (cs : List Container) (c : Cur) (k : Nat), k ≤ (matchContainers b cs c k).2
  | [], _, _ => by simp [matchContainers]
  | .quote :: rest, c, k => by
    unfold matchContainers
    dsimp only
    split
    · exact Nat.le_trans (Nat.le_succ k) (matchContainers_ge b rest _ (k + 1))
    · exact Nat.le_refl _
  | .list _ :: rest, c, k => by
    unfold matchContainers
    exact Nat.le_trans (Nat.le_succ k) (matchContainers_ge b rest _ (k + 1))
  | .item w e :: rest, c, k => by
    unfold matchContainers
    split
    · exact Nat.le_refl _
    · split
      · exact Nat.le_trans (Nat.le_succ k) (matchContainers_ge b rest _ (k + 1))
      · split
        · exact Nat.le_trans (Nat.le_succ k) (matchContainers_ge b rest _ (k + 1))
        · exact Nat.le_refl _

theorem take_step {α : Type} (x : α) (rest : List α) (k r : Nat) (h : k + 1 ≤ r) :
    (x :: rest).take (r - k) = x :: rest.take (r - (k + 1)) := by
  obtain ⟨j, hj⟩ : ∃ j, r - k = j + 1 := ⟨r - (k + 1), by omega⟩
  rw [hj, List.take_succ_cons]
  congr 2
  omega

theorem matchContainers_take (b : List Char) :
    ∀ (cs : List Container) (c : Cur) (k : Nat),
      matchContainers b (cs.take ((matchContainers b cs c k).2 - k)) c k = matchContainers b cs c k := by
  intro cs
  induction cs with
  | nil => intro c k; simp [matchContainers]
  | cons x rest ih =>
    intro c k
    cases x with
    | quote =>
      by_cases hq : (indentOf b c ≤ 3 && b[(nonspace b c).1]? == some '>') = true
      · have hr : ∀ r, matchContainers b (.quote :: r) c k =
            matchContainers b r (if peekSpace b (advBytes (toNonspace b c) 1) then
              advCols b 1 (advBytes (toNonspace b c) 1) else advBytes (toNonspace b c) 1) (k + 1) := by
          intro r; simp only [matchContainers]; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hq; simp [hq]
        rw [hr rest, take_step _ _ _ _ (matchContainers_ge b rest _ (k + 1)), hr, ih]
      · have hr : ∀ r, matchContainers b (.quote :: r) c k = (c, k) := by
          intro r; simp only [matchContainers]; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hq; simp [hq]
        rw [hr rest]
        simp [matchContainers]
    | list kind =>
      have hr : ∀ r, matchContainers b (.list kind :: r) c k = matchContainers b r c (k + 1) := by
        intro r; simp [matchContainers]
      rw [hr rest, take_step _ _ _ _ (matchContainers_ge b rest _ (k + 1)), hr, ih]
    | item w e =>
      by_cases h1 : (e && blankAt b c) = true
      · have hr : ∀ r, matchContainers b (.item w e :: r) c k = (c, k) := by
          intro r; simp [matchContainers, h1]
        rw [hr rest]
        simp [matchContainers]
      · by_cases h2 : w ≤ indentOf b c
        · have hr : ∀ r, matchContainers b (.item w e :: r) c k =
              matchContainers b r (advCols b w c) (k + 1) := by
            intro r; simp [matchContainers, h1, h2]
          rw [hr rest, take_step _ _ _ _ (matchContainers_ge b rest _ (k + 1)), hr, ih]
        · by_cases h3 : (blankAt b c && !e) = true
          · have hr : ∀ r, matchContainers b (.item w e :: r) c k =
                matchContainers b r (toNonspace b c) (k + 1) := by
              intro r; simp [matchContainers, h1, h2, h3]
            rw [hr rest, take_step _ _ _ _ (matchContainers_ge b rest _ (k + 1)), hr, ih]
          · have hr : ∀ r, matchContainers b (.item w e :: r) c k = (c, k) := by
              intro r; simp [matchContainers, h1, h2, h3]
            rw [hr rest]
            simp [matchContainers]

theorem s8_unmatched_container_ends_math (st : State) (b : List Char) (hm : st.leaf = .math)
    (hlt : matchedOf st b < st.containers.length) :
    step st b = step ⟨st.containers.take (matchedOf st b), .none⟩ b := by
  have htake := matchContainers_take b st.containers ⟨0, 0, false⟩ 0
  simp only [Nat.sub_zero] at htake
  unfold step stepWith
  rw [matchContainers_eq, show (⟨st.containers.take (matchedOf st b), .none⟩ : State).containers =
    st.containers.take (matchedOf st b) from rfl]
  unfold matchedOf at hlt ⊢
  unfold cursorOf
  rw [htake]
  have hne : ((matchContainers b st.containers ⟨0, 0, false⟩ 0).2 == st.containers.length) = false := by
    simp; omega
  have heq : ((matchContainers b st.containers ⟨0, 0, false⟩ 0).2 ==
      (st.containers.take (matchContainers b st.containers ⟨0, 0, false⟩ 0).2).length) = true := by
    simp; omega
  simp only [hne, heq, ↓reduceIte, Bool.false_eq_true, leafStep, hm, Bool.not_false,
    Bool.true_and, Bool.false_and, Bool.not_true]
  apply openBlocks_close
  simp [Line.closeUnmatched, List.take_take]

theorem setLastEmptyFalse_length : ∀ cs : List Container, (setLastEmptyFalse cs).length = cs.length
  | [] => rfl
  | [.item _ _] => rfl
  | [.quote] => rfl
  | [.list _] => rfl
  | _ :: c :: cs => by
    simp only [setLastEmptyFalse, List.length_cons]
    rw [setLastEmptyFalse_length (c :: cs)]
    simp

theorem closeUnmatched_len (l : Line) :
    l.closeUnmatched.state.containers.length ≤ l.state.containers.length := by
  unfold Line.closeUnmatched
  split
  · simp only [List.length_take]; exact Nat.min_le_right _ _
  · exact Nat.le_refl _

theorem makeRoom_len (cap : Nat) (l : Line) (i : Option ListKind) :
    (l.makeRoom cap i).1.state.containers.length ≤ l.state.containers.length := by
  have := closeUnmatched_len l
  unfold Line.makeRoom
  simp only [setLastEmptyFalse_length]
  split
  · split
    · simp; omega
    · exact this
  · exact this

theorem makeRoom_ok (cap : Nat) (l : Line) (i : Option ListKind) (h : (l.makeRoom cap i).2 = true) :
    (l.makeRoom cap i).1.state.containers.length < cap := by
  unfold Line.makeRoom at h ⊢
  simpa using h

theorem leafStep_containers (b : List Char) (st : State) (c : Cur) :
    (∀ st', leafStep b st c = .inl (some st') → st'.containers = st.containers) ∧
      (∀ st', leafStep b st c = .inr st' → st'.containers = st.containers) := by
  unfold leafStep
  constructor <;> intro st' h <;> split at h <;> (try dsimp only at h) <;>
    (repeat' split at h) <;> (try simp only [Sum.inl.injEq, Sum.inr.injEq, Option.some.injEq, reduceCtorEq] at h) <;>
    (try subst h) <;> rfl

theorem leafStep_inl {b : List Char} {st st' : State} {c : Cur}
    (h : leafStep b st c = .inl (some st')) : st'.containers = st.containers :=
  (leafStep_containers b st c).1 st' h

theorem leafStep_inr {b : List Char} {st st' : State} {c : Cur}
    (h : leafStep b st c = .inr st') : st'.containers = st.containers :=
  (leafStep_containers b st c).2 st' h

theorem makeRoom_len' {cap : Nat} {l l' : Line} {i : Option ListKind} {ok : Bool}
    (h : l.makeRoom cap i = (l', ok)) : l'.state.containers.length ≤ l.state.containers.length := by
  have := makeRoom_len cap l i
  rw [h] at this
  exact this

theorem makeRoom_ok' {cap : Nat} {l l' : Line} {i : Option ListKind} {ok : Bool}
    (h : l.makeRoom cap i = (l', ok)) (hok : ok = true) : l'.state.containers.length < cap := by
  have := makeRoom_ok cap l i (by rw [h]; exact hok)
  rw [h] at this
  exact this

theorem openBlocks_depth (cap : Nat) (b : List Char) (lc : Bool) (l : Line) (c : Cur) (ml pt o : Bool)
    (h : l.state.containers.length ≤ cap) :
    (openBlocks cap b lc l c ml pt o).containers.length ≤ cap := by
  fun_induction openBlocks cap b lc l c ml pt o
  case case20 =>
    rename_i l1 ok hmr hnok fresh lf hf
    have hok := makeRoom_ok' hmr (by simpa using hnok)
    simp +zetaDelta only [Line.setLeaf] at hf ⊢
    split <;> simp_all [Line.push] <;> omega
  case case21 =>
    rename_i l1 ok hmr hnok fresh lf hf ih
    have hok := makeRoom_ok' hmr (by simpa using hnok)
    apply ih
    simp only [lf, fresh] at hf ⊢
    split <;> simp_all [Line.push] <;> omega
  all_goals (try (rename_i ih; apply ih))
  all_goals (try (have hlen := makeRoom_len' ‹Line.makeRoom _ _ _ = (_, _)›))
  all_goals (try (have hok := makeRoom_ok' ‹Line.makeRoom _ _ _ = (_, _)› (by simpa using ‹¬(!_) = true›)))
  all_goals (try (have hm2 := makeRoom_len cap (Line.closeUnmatched ‹Line›) none))
  all_goals (try (have hm3 := makeRoom_ok cap (Line.closeUnmatched ‹Line›) none))
  all_goals (try (have hc := closeUnmatched_len ‹Line›))
  all_goals (try simp +zetaDelta only [Line.setLeaf, Line.push, List.length_append, List.length_singleton])
  all_goals (repeat' split)
  all_goals (try simp only [Line.push, List.length_append, List.length_singleton, Bool.not_eq_true', Bool.not_eq_false] at *)
  all_goals omega

theorem depth_le_cap (cap : Nat) (st : State) (b : List Char) (h : st.containers.length ≤ cap) :
    (stepWith cap st b).containers.length ≤ cap := by
  unfold stepWith
  rw [matchContainers_eq]
  dsimp only
  split
  · rename_i st' heq
    split at heq
    · rw [leafStep_inl heq]; exact h
    · simp at heq
  · exact h
  · rename_i st' heq
    apply openBlocks_depth
    show st'.containers.length ≤ cap
    split at heq
    · rw [leafStep_inr heq]; exact h
    · simp at heq; subst heq; exact h

theorem nesting_never_exceeds_the_cap (lines : List (List Char)) :
    (after stepOut State.init lines).containers.length ≤ maxNesting := by
  suffices ∀ st, st.containers.length ≤ maxNesting → (after stepOut st lines).containers.length ≤ maxNesting from
    this _ (by simp [State.init, maxNesting])
  induction lines with
  | nil => intro st h; exact h
  | cons l ls ih =>
    intro st h
    exact ih _ (depth_le_cap maxNesting st l h)

end StrataParse.Model
