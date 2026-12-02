import StrataParse.Step

namespace StrataParse.Model

def Good (b : List Char) (c : Cur) : Prop :=
  prevNotDollar b c.pos = true ∧ (c.part = true → b[c.pos]? = some '\t')

theorem prev_of_space {b : List Char} {q : Nat} {x : Char} (h : b[q - 1]? = some x) (hx : isSpace x = true) :
    prevNotDollar b q = true := by
  unfold prevNotDollar
  have : x ≠ '$' := by intro e; subst e; simp [isSpace] at hx
  simp [h, this]

theorem drop_cons_getElem {b : List Char} {p : Nat} {x : Char} {r : List Char} (h : b.drop p = x :: r) :
    b[p]? = some x ∧ b.drop (p + 1) = r := by
  constructor
  · have := congrArg List.head? h
    rwa [List.head?_drop] at this
  · rw [← List.drop_drop, h]
    rfl

theorem nsGo_shape (b : List Char) :
    ∀ (l : List Char) (p col : Nat), b.drop p = l →
      ((nsGo l p col).1 = p ∧ ∀ x, l.head? = some x → isSpace x = false) ∨
        (p < (nsGo l p col).1 ∧ ∃ x, b[(nsGo l p col).1 - 1]? = some x ∧ isSpace x = true)
  | [], p, col, _ => by simp [nsGo]
  | y :: r, p, col, h => by
    have ⟨h1, h2⟩ := drop_cons_getElem h
    by_cases hs : y = ' '
    · subst hs
      right
      simp only [nsGo]
      rcases nsGo_shape b r (p + 1) (col + 1) h2 with ⟨he, -⟩ | ⟨hlt, hx⟩
      · rw [he]
        exact ⟨by omega, ' ', by simpa using h1, rfl⟩
      · exact ⟨by omega, hx⟩
    · by_cases ht : y = '\t'
      · subst ht
        right
        simp only [nsGo]
        rcases nsGo_shape b r (p + 1) (col + 4 - col % 4) h2 with ⟨he, -⟩ | ⟨hlt, hx⟩
        · rw [he]
          exact ⟨by omega, '\t', by simpa using h1, rfl⟩
        · exact ⟨by omega, hx⟩
      · left
        have e : nsGo (y :: r) p col = (p, col) := by
          unfold nsGo
          split <;> simp_all
        rw [e]
        refine ⟨rfl, ?_⟩
        intro x hx
        simp only [List.head?_cons, Option.some.injEq] at hx
        subst hx
        simp [isSpace, hs, ht]

theorem nonspace_prev (b : List Char) (c : Cur) (hg : Good b c) : prevNotDollar b (nonspace b c).1 = true := by
  unfold nonspace
  rcases nsGo_shape b (b.drop c.pos) c.pos c.col rfl with ⟨he, hn⟩ | ⟨-, x, hx, hs⟩
  · rw [he]; exact hg.1
  · exact prev_of_space hx hs

theorem nonspace_moves_part (b : List Char) (c : Cur) (hp : b[c.pos]? = some '\t') :
    c.pos < (nonspace b c).1 := by
  unfold nonspace
  rcases nsGo_shape b (b.drop c.pos) c.pos c.col rfl with ⟨-, hn⟩ | ⟨hlt, -⟩
  · have := hn '\t' (by rw [List.head?_drop]; exact hp)
    simp [isSpace] at this
  · exact hlt

theorem good_toNonspace (b : List Char) (c : Cur) (hg : Good b c) : Good b (toNonspace b c) :=
  ⟨nonspace_prev b c hg, fun h => by simp [toNonspace] at h⟩

theorem nsGo_col_ge (l : List Char) (p col : Nat) : col ≤ (nsGo l p col).2 := by
  fun_induction nsGo l p col <;> (try simp only) <;> omega

theorem nonspace_space (b : List Char) (c : Cur) (h : b[c.pos]? = some ' ') :
    nonspace b ⟨c.pos + 1, c.col + 1, false⟩ = nonspace b c := by
  unfold nonspace
  have : b.drop c.pos = ' ' :: b.drop (c.pos + 1) := by
    rw [List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp h).1]
    congr
    exact (List.getElem?_eq_some_iff.mp h).2
  rw [this]
  rfl

theorem nonspace_tab (b : List Char) (c : Cur) (h : b[c.pos]? = some '\t') :
    nonspace b c = nsGo (b.drop (c.pos + 1)) (c.pos + 1) (c.col + 4 - c.col % 4) := by
  unfold nonspace
  have : b.drop c.pos = '\t' :: b.drop (c.pos + 1) := by
    rw [List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp h).1]
    congr
    exact (List.getElem?_eq_some_iff.mp h).2
  rw [this]
  rfl

theorem nonspace_tab_step (b : List Char) (c : Cur) (h : b[c.pos]? = some '\t') (hc : (c.col + 1) % 4 = 0) :
    nonspace b ⟨c.pos + 1, c.col + 1, false⟩ = nonspace b c := by
  rw [nonspace_tab b c h]
  unfold nonspace
  have : c.col + 4 - c.col % 4 = c.col + 1 := by omega
  rw [this]

theorem nonspace_tab_part (b : List Char) (c : Cur) (h : b[c.pos]? = some '\t') (hc : ¬ (c.col + 1) % 4 = 0) :
    nonspace b ⟨c.pos, c.col + 1, true⟩ = nonspace b c := by
  rw [nonspace_tab b c h, nonspace_tab b ⟨c.pos, c.col + 1, true⟩ h]
  have : c.col + 1 + 4 - (c.col + 1) % 4 = c.col + 4 - c.col % 4 := by omega
  simp only [this]

theorem nonspace_other (b : List Char) (c : Cur) (x : Char) (h : b[c.pos]? = some x) (h1 : x ≠ ' ')
    (h2 : x ≠ '\t') : nonspace b c = (c.pos, c.col) := by
  unfold nonspace
  have : b.drop c.pos = x :: b.drop (c.pos + 1) := by
    rw [List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp h).1]
    congr
    exact (List.getElem?_eq_some_iff.mp h).2
  rw [this]
  unfold nsGo
  split <;> simp_all

theorem good_advCols (b : List Char) : ∀ (n : Nat) (c : Cur), Good b c → n ≤ indentOf b c → Good b (advCols b n c)
  | 0, c, hg, _ => hg
  | n + 1, c, hg, hn => by
    unfold advCols
    split
    · rename_i hb
      split
      · rename_i hc
        have hc' : (c.col + 1) % 4 = 0 := by simpa using hc
        apply good_advCols b n
        · exact ⟨prev_of_space (x := '\t') (by simpa using hb) rfl, fun h => by simp at h⟩
        · unfold indentOf at hn ⊢
          rw [nonspace_tab_step b c hb hc']
          simp only at hn ⊢
          omega
      · rename_i hc
        have hc' : ¬ (c.col + 1) % 4 = 0 := by simpa using hc
        apply good_advCols b n
        · exact ⟨hg.1, fun _ => hb⟩
        · unfold indentOf at hn ⊢
          rw [nonspace_tab_part b c hb hc']
          simp only at hn ⊢
          omega
    · rename_i x hx hb
      by_cases hs : x = ' '
      · subst hs
        apply good_advCols b n
        · exact ⟨prev_of_space (x := ' ') (by simpa using hb) rfl, fun h => by simp at h⟩
        · unfold indentOf at hn ⊢
          rw [nonspace_space b c hb]
          simp only at hn ⊢
          omega
      · have ht : x ≠ '\t' := fun e => hx e
        unfold indentOf at hn
        rw [nonspace_other b c x hb hs ht] at hn
        simp at hn
    · exact hg

theorem indent_pos_of_peek (b : List Char) (c : Cur) (h : peekSpace b c = true) : 1 ≤ indentOf b c := by
  unfold peekSpace at h
  split at h
  · rename_i x hx
    unfold isSpace at h
    unfold indentOf
    by_cases hs : x = ' '
    · subst hs
      rw [← nonspace_space b c hx]
      unfold nonspace
      have := nsGo_col_ge (b.drop (c.pos + 1)) (c.pos + 1) (c.col + 1)
      simp only at this ⊢
      omega
    · have ht : x = '\t' := by simp_all
      subst ht
      rw [nonspace_tab b c hx]
      have := nsGo_col_ge (b.drop (c.pos + 1)) (c.pos + 1) (c.col + 4 - c.col % 4)
      omega
  · simp at h

theorem good_quote (b : List Char) (c : Cur) (hq : b[(nonspace b c).1]? = some '>') :
    Good b (quoteCursor b c) := by
  have h1 : Good b (advBytes (toNonspace b c) 1) := by
    refine ⟨?_, fun h => by simp [advBytes] at h⟩
    unfold prevNotDollar advBytes toNonspace
    simp [hq]
  unfold quoteCursor
  split
  · exact good_advCols b 1 _ h1 (indent_pos_of_peek b _ ‹_›)
  · exact h1

theorem good_matchContainers (b : List Char) :
    ∀ (cs : List Container) (c : Cur) (k : Nat), Good b c → Good b (matchContainers b cs c k).1
  | [], _, _, hg => hg
  | .quote :: rest, c, k, hg => by
    unfold matchContainers
    dsimp only
    split
    · rename_i h
      have hq : b[(nonspace b c).1]? = some '>' := by simp_all
      exact good_matchContainers b rest _ _ (good_quote b c hq)
    · exact hg
  | .list _ :: rest, c, k, hg => by
    unfold matchContainers
    exact good_matchContainers b rest _ _ hg
  | .item w e :: rest, c, k, hg => by
    unfold matchContainers
    split
    · exact hg
    · split
      · exact good_matchContainers b rest _ _ (good_advCols b w c hg ‹_›)
      · split
        · exact good_matchContainers b rest _ _ (good_toNonspace b c hg)
        · exact hg

theorem good_start (b : List Char) : Good b ⟨0, 0, false⟩ := ⟨rfl, fun h => by simp at h⟩

theorem good_cursor (b : List Char) (cs : List Container) : Good b (matchContainers b cs ⟨0, 0, false⟩ 0).1 :=
  good_matchContainers b cs _ 0 (good_start b)

theorem good_content_prev (b : List Char) (c : Cur) (hg : Good b c) :
    prevNotDollar b (c.pos + (if c.part then 1 else 0)) = true := by
  split
  · rename_i hp
    exact prev_of_space (x := '\t') (by simpa using hg.2 hp) rfl
  · simpa using hg.1

theorem good_block_prev (b : List Char) (c : Cur) (hg : Good b c) : prevNotDollar b (nonspace b c).1 = true :=
  nonspace_prev b c hg

end StrataParse.Model
