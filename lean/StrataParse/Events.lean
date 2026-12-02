import StrataParse.Openers

namespace StrataParse.Model

def ClosesMath (evs : List Event) : Prop := ∃ p, Event.mathEnd p ∈ evs

theorem math_events (st : State) (b : List Char) (hm : st.leaf = .math) (ha : AllMatch st b)
    (hn : ¬ Closer false (content st b)) :
    eventsWith maxNesting st b = [.mathLine (contentStart st b) b.length] := by
  have hp := prev_ok st b
  unfold PrevOk at hp
  have hc : closeScan false (content st b) = false := by
    cases h : closeScan false (content st b)
    · rfl
    · exact absurd ((closeScan_iff false _).mp h) hn
  unfold eventsWith
  rw [matchContainers_eq]
  unfold AllMatch at ha
  unfold content contentStart at hc
  unfold contentStart at hp ⊢
  simp only [ha, beq_self_eq_true, ↓reduceIte, leafStep, leafEvents, hm, Cur.start]
  simp [hp, hc]

theorem s7_unclosed_math_emits_no_end (ls : List (List Char)) (h : ∀ l ∈ ls, ¬ Closer false l) :
    ∀ l ∈ ls, eventsWith maxNesting ⟨[], .math⟩ l = [.mathLine 0 l.length] ∧
      ¬ ClosesMath (eventsWith maxNesting ⟨[], .math⟩ l) := by
  intro l hl
  have he := math_events ⟨[], .math⟩ l rfl (top_level_all_match l _) (by rw [top_level_content]; exact h l hl)
  refine ⟨he, ?_⟩
  rw [he]
  rintro ⟨p, hp⟩
  simp at hp

theorem roomEvents_head (l : Line) (i : Option ListKind) (hu : l.unmatched = true) (hl : l.state.leaf ≠ .none) :
    (l.roomEvents i).head? = some .close := by
  unfold Line.roomEvents Line.closeEvents
  have : (l.state.leaf == .none) = false := by simpa using hl
  simp [hu, this]

theorem openEvents_head (cap : Nat) (b : List Char) (l : Line) (c : Cur) (ml o : Bool)
    (hu : l.unmatched = true) (hl : l.state.leaf ≠ .none) :
    (openEvents cap b false l c ml false o).head? = some .close := by
  have hr := roomEvents_head l
  have hc : l.closeEvents.head? = some .close := by
    have := hr none hu hl
    unfold Line.roomEvents at this
    unfold Line.closeEvents at this ⊢
    have h2 : (l.state.leaf == .none) = false := by simpa using hl
    simp [hu, h2]
  rw [openEvents]
  simp only [Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  repeat' split
  all_goals first
    | (simp only [List.head?_append, hr _ hu hl]; rfl)
    | (simp only [List.append_assoc, List.head?_append, hc]; rfl)
    | simp_all

theorem s8_container_end_closes_math_without_end (st : State) (b : List Char) (hm : st.leaf = .math)
    (hlt : matchedOf st b < st.containers.length) :
    (eventsWith maxNesting st b).head? = some .close := by
  unfold eventsWith
  rw [matchContainers_eq]
  unfold matchedOf at hlt
  have hne : ((matchContainers b st.containers ⟨0, 0, false⟩ 0).2 == st.containers.length) = false := by
    simp; omega
  simp only [matchedOf, hne, Bool.false_eq_true, ↓reduceIte, List.nil_append, Bool.not_false, Bool.true_and,
    hm, Leaf.isPara]
  exact openEvents_head _ _ _ _ _ _ rfl (by simp [hm])

theorem dash_facts (b sp : List Char) (at_ : Nat) (hs : b.drop at_ = '-' :: '-' :: '-' :: sp) (hsp : Spaces sp) :
    atx b at_ = none ∧ openFence b at_ = none ∧ mathOpen b at_ = none ∧ (∀ x, htmlStartAt b at_ x = none) ∧
      isThematic ('-' :: '-' :: '-' :: sp) = true := by
  have hg : b[at_]? = some '-' := by rw [← List.head?_drop, hs]; rfl
  refine ⟨by simp [atx, hs, runOf], by simp [openFence, hg], by simp [mathOpen, hs, runOf],
    fun x => by simp [htmlStartAt, hg], ?_⟩
  have hsp' : ∀ x ∈ sp, isSpace x = true := hsp
  simp only [isThematic, Bool.true_or, Bool.or_true, Bool.true_and, List.all_cons, BEq.rfl]
  refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
  · rw [List.all_eq_true]
    intro x hx
    simp [hsp' x hx]
  · simp only [List.filter_cons, BEq.rfl, ↓reduceIte, List.length_cons, decide_eq_true_eq]
    omega

def s11Events (st : State) (b : List Char) : List Event := [.rule (blockAt st b)]

theorem s11_rule_after_closed_math (st : State) (b sp : List Char) (ha : AllMatch st b) (hl : st.leaf = .none)
    (hi : indentAt st b < 4) (hr : Room st) (hs : lineRest st b = '-' :: '-' :: '-' :: sp) (hsp : Spaces sp) :
    advance st b = (⟨setLastEmptyFalse st.containers, .none⟩, s11Events st b) := by
  obtain ⟨f1, f2, f3, f4, f5⟩ := dash_facts b sp _ hs hsp
  have hnb' := blank_false_of_rest hs
  have hlm : ∀ i, listMarker b (cursorOf st b) i = listMarker b (cursorOf st b) i := fun _ => rfl
  have hleaf : leafStep b st (cursorOf st b) = .inr st := by simp [leafStep, hl]
  have hle : leafEvents b st (cursorOf st b) = [] := by simp [leafEvents, hl]
  have e1 : Leaf.isPara .none = false := rfl
  unfold indentAt at hi
  have hi' : ¬ 4 ≤ indentOf b (cursorOf st b) := by omega
  unfold advance step stepWith eventsWith s11Events
  rw [matchContainers_eq]
  unfold AllMatch at ha
  unfold lineRest at hs
  unfold blockAt at hs f1 f2 f3 f4 ⊢
  simp only [ha, beq_self_eq_true, ↓reduceIte, hleaf, hle, hl, e1, List.nil_append, Prod.mk.injEq]
  rw [openBlocks, openEvents]
  simp only [hi', ↓reduceIte, hs, f1, f2, f3, f4, f5, Option.isSome_none, Bool.false_eq_true,
    Bool.and_false, Bool.false_and, List.head?_cons, Option.some.injEq]
  refine ⟨?_, ?_⟩
  · simp [makeRoom_start st hr]
  · simp [makeRoom_start st hr, Line.roomEvents, Line.closeEvents, Line.closeUnmatched, hl]
    split
    · rename_i k hk
      exact absurd hk (hr.2 k)
    · rfl

end StrataParse.Model
