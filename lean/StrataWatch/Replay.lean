import StrataWatch.Count

namespace StrataWatch

def selRemoved : Event → Option (Path × Kind)
  | .removed p kd => some (p, kd)
  | _ => none

def selFrom : Event → Option (Path × Kind)
  | .renamed p _ kd _ => some (p, kd)
  | _ => none

def selTo : Event → Option (Path × Kind)
  | .renamed _ q kd _ => some (q, kd)
  | _ => none

def selCreated : Event → Option (Path × Kind)
  | .created p kd => some (p, kd)
  | _ => none

def selChanged : Event → Option (Path × Kind)
  | .changed p kd => some (p, kd)
  | _ => none

def upd (changed : KTable) (e : Path × Kind) : Path × Kind :=
  match changed.find? (fun c => c.1 == e.1) with
  | some c => (e.1, c.2)
  | none => e

def replay' (k : KTable) (evs : List Event) : Option KTable :=
  let removed := evs.filterMap selRemoved
  let renamedFrom := evs.filterMap selFrom
  let renamedTo := evs.filterMap selTo
  let created := evs.filterMap selCreated
  let changed := evs.filterMap selChanged
  let leaving := removed ++ renamedFrom
  if !(leaving.all (fun e => findK k e.1 == some e.2)) then none
  else if !((dedup (leaving.map (·.1))).length == leaving.length) then none
  else
    let k1 := k.filter (fun e => !(leaving.any (fun l => l.1 == e.1)))
    let arriving := renamedTo ++ created
    if !(arriving.all (fun e => (findK k1 e.1).isNone)) then none
    else if !((dedup (arriving.map (·.1))).length == arriving.length) then none
    else
      let k2 := k1 ++ arriving
      if !(changed.all (fun e => (findK k2 e.1).isSome)) then none
      else if !((dedup (changed.map (·.1))).length == changed.length) then none
      else some (k2.map (upd changed))

theorem replay_eq' (k : KTable) (evs : List Event) : replay k evs = replay' k evs := rfl

def leavingOf (evs : List Event) : KTable := evs.filterMap selRemoved ++ evs.filterMap selFrom

def arrivingOf (evs : List Event) : KTable := evs.filterMap selTo ++ evs.filterMap selCreated

def keptOf (k : KTable) (evs : List Event) : KTable :=
  k.filter (fun e => !((leavingOf evs).any (fun l => l.1 == e.1)))

theorem replay_some (k : KTable) (evs : List Event)
    (c1 : ∀ e ∈ leavingOf evs, findK k e.1 = some e.2)
    (c2 : ((leavingOf evs).map (·.1)).Nodup)
    (c3 : ∀ e ∈ arrivingOf evs, findK (keptOf k evs) e.1 = none)
    (c4 : ((arrivingOf evs).map (·.1)).Nodup)
    (c5 : ∀ e ∈ evs.filterMap selChanged, (findK (keptOf k evs ++ arrivingOf evs) e.1).isSome)
    (c6 : ((evs.filterMap selChanged).map (·.1)).Nodup) :
    replay k evs = some ((keptOf k evs ++ arrivingOf evs).map (upd (evs.filterMap selChanged))) := by
  rw [replay_eq']
  unfold replay'
  have h1 : ((leavingOf evs).all (fun e => findK k e.1 == some e.2)) = true :=
    List.all_eq_true.2 (fun e he => by simp [c1 e he])
  have h2 : ((dedup ((leavingOf evs).map (·.1))).length == (leavingOf evs).length) = true := by
    rw [beq_iff_eq, ← List.length_map (f := fun e : Path × Kind => e.1)]
    exact length_dedup_eq_iff.2 c2
  have h3 : ((arrivingOf evs).all (fun e => (findK (keptOf k evs) e.1).isNone)) = true :=
    List.all_eq_true.2 (fun e he => by simp [c3 e he])
  have h4 : ((dedup ((arrivingOf evs).map (·.1))).length == (arrivingOf evs).length) = true := by
    rw [beq_iff_eq, ← List.length_map (f := fun e : Path × Kind => e.1)]
    exact length_dedup_eq_iff.2 c4
  have h5 : ((evs.filterMap selChanged).all
      (fun e => (findK (keptOf k evs ++ arrivingOf evs) e.1).isSome)) = true :=
    List.all_eq_true.2 c5
  have h6 : ((dedup ((evs.filterMap selChanged).map (·.1))).length ==
      (evs.filterMap selChanged).length) = true := by
    rw [beq_iff_eq, ← List.length_map (f := fun e : Path × Kind => e.1)]
    exact length_dedup_eq_iff.2 c6
  simp only [arrivingOf, keptOf, leavingOf] at h1 h2 h3 h4 h5 ⊢
  simp only [h1, h2, h3, h4, h5, h6, Bool.not_true, Bool.false_eq_true, ite_false]

theorem findK_kinds {t : Table} {p : Path} : findK (kinds t) p = (find t p).map (·.kind) := by
  induction t with
  | nil => simp [findK, kinds, find]
  | cons e es ih =>
    unfold findK kinds find at *
    by_cases h : e.1 = p
    · simp [h]
    · simp only [List.map_cons]
      rw [List.find?_cons_of_neg (by simpa using h), List.find?_cons_of_neg (by simpa using h)]
      exact ih

theorem findK_append {a b : KTable} {p : Path} : findK (a ++ b) p = (findK a p).or (findK b p) := by
  unfold findK
  rw [List.find?_append]
  cases a.find? (fun e => decide (e.1 = p)) <;> simp

theorem findK_cons {e : Path × Kind} {es : KTable} {p : Path} :
    findK (e :: es) p = if e.1 = p then some e.2 else findK es p := by
  unfold findK
  by_cases h : e.1 = p <;> simp [h]

theorem findK_filter_key {t : KTable} {p : Path} {g : Path → Bool} :
    findK (t.filter (fun e => g e.1)) p = if g p then findK t p else none := by
  induction t with
  | nil => simp [findK]
  | cons e es ih =>
    by_cases hg : g e.1 = true
    · rw [List.filter_cons_of_pos (p := fun e : Path × Kind => g e.1) hg, findK_cons, findK_cons, ih]
      by_cases hep : e.1 = p
      · subst hep; simp [hg]
      · simp [hep]
    · rw [List.filter_cons_of_neg (p := fun e : Path × Kind => g e.1) hg, ih, findK_cons]
      by_cases hep : e.1 = p
      · subst hep; simp [hg]
      · simp [hep]

theorem findK_some_of_mem {t : KTable} {p : Path} {kd : Kind} (hn : (t.map (·.1)).Nodup)
    (h : (p, kd) ∈ t) : findK t p = some kd := by
  induction t with
  | nil => simp at h
  | cons e es ih =>
    simp only [List.map_cons, List.nodup_cons] at hn
    unfold findK at ih ⊢
    rcases List.mem_cons.1 h with h | h
    · subst h; simp
    · have hne : e.1 ≠ p := by
        intro hep
        apply hn.1
        simp only [List.mem_map]
        exact ⟨(p, kd), h, hep.symm⟩
      rw [List.find?_cons_of_neg (by simpa using hne)]
      exact ih hn.2 h

theorem findK_none_iff {t : KTable} {p : Path} : findK t p = none ↔ ∀ kd, (p, kd) ∉ t := by
  unfold findK
  simp only [Option.map_eq_none_iff, List.find?_eq_none, decide_eq_true_eq]
  constructor
  · intro h kd hm
    exact h _ hm rfl
  · intro h e he hep
    exact h e.2 (hep ▸ he)

theorem findK_map_upd {t changed : KTable} {p : Path} :
    findK (t.map (upd changed)) p =
      (findK t p).map (fun kd => match changed.find? (fun c => c.1 == p) with
        | some c => c.2
        | none => kd) := by
  induction t with
  | nil => simp [findK]
  | cons e es ih =>
    unfold findK at ih ⊢
    have hk : (upd changed e).1 = e.1 := by unfold upd; split <;> rfl
    simp only [List.map_cons]
    by_cases hep : e.1 = p
    · rw [List.find?_cons_of_pos (by simp [hk, hep]), List.find?_cons_of_pos (by simp [hep])]
      subst hep
      simp only [Option.map_some]
      unfold upd
      split <;> simp
    · rw [List.find?_cons_of_neg (by simp [hk, hep]), List.find?_cons_of_neg (by simp [hep])]
      exact ih

theorem nodup_keys_of_filter {t : KTable} (h : ∀ p, (t.filter (fun e => e.1 == p)).length ≤ 1) :
    (t.map (·.1)).Nodup := by
  induction t with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih (fun p => ?_)⟩
    · intro ha
      obtain ⟨x, hx, hxa⟩ := List.mem_map.1 ha
      have := h a.1
      rw [List.filter_cons_of_pos (by simp), List.length_cons] at this
      have hpos : 0 < (as.filter (fun e => e.1 == a.1)).length :=
        List.length_pos_iff.2 (List.ne_nil_of_mem (List.mem_filter.2 ⟨hx, by simp [hxa]⟩))
      omega
    · have := h p
      rw [List.filter_cons] at this
      split at this <;> (try simp only [List.length_cons] at this) <;> omega

theorem filter_two_le {l : List Event} {P1 P2 P : Event → Bool}
    (hd : ∀ e, ¬ (P1 e = true ∧ P2 e = true)) (h1 : ∀ e, P1 e = true → P e = true)
    (h2 : ∀ e, P2 e = true → P e = true) :
    (l.filter P1).length + (l.filter P2).length ≤ (l.filter P).length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.filter_cons]
    by_cases ha1 : P1 a = true
    · have ha2 : ¬ P2 a = true := fun h => hd a ⟨ha1, h⟩
      simp [ha1, ha2, h1 a ha1]
      omega
    · by_cases ha2 : P2 a = true
      · simp [ha1, ha2, h2 a ha2]
        omega
      · simp only [ha1, ha2, Bool.false_eq_true, ite_false]
        split <;> (try simp only [List.length_cons]) <;> omega

theorem sel_count {l : List Event} {sel : Event → Option (Path × Kind)} {p : Path} :
    ((l.filterMap sel).filter (fun e => e.1 == p)).length ≤
      (l.filter (fun e => (sel e).map (·.1) == some p)).length :=
  filterMap_filter_le (fun a b hf hb => by simp [hf] at hb ⊢; simpa using hb)

section Semantics

variable {sh d : Table} {mv : List (Path × Path)} {x : Path} {kd : Kind}

theorem not_src {x : Path} (h : ¬ mv.any (fun m => m.1 == x) = true) : ∀ y, (x, y) ∉ mv := by
  intro y hy
  apply h
  simp only [List.any_eq_true, beq_iff_eq]
  exact ⟨(x, y), hy, rfl⟩

theorem not_dst {x : Path} (h : ¬ mv.any (fun m => m.2 == x) = true) : ∀ y, (y, x) ∉ mv := by
  intro y hy
  apply h
  simp only [List.any_eq_true, beq_iff_eq]
  exact ⟨(y, x), hy, rfl⟩

theorem src_of {x : Path} (h : mv.any (fun m => m.1 == x) = true) : ∃ y, (x, y) ∈ mv := by
  simp only [List.any_eq_true, beq_iff_eq] at h
  obtain ⟨⟨a, c⟩, hm, rfl⟩ := h
  exact ⟨c, hm⟩

theorem pe_removed_spec (h : Event.removed x kd ∈ pathEvents correct sh d mv x) :
    ∃ o, find sh x = some o ∧ find d x = none ∧ kd = o.kind ∧ ∀ y, (x, y) ∉ mv := by
  cases ho : find sh x with
  | none =>
    cases hn : find d x with
    | none => rw [pe_none ho hn] at h; simp at h
    | some n => rw [pe_new ho hn] at h; split at h <;> simp at h
  | some o =>
    cases hn : find d x with
    | none =>
      rw [pe_gone ho hn] at h
      split at h <;> rename_i hs
      · simp at h
      · simp at h
        exact ⟨o, rfl, rfl, h, not_src hs⟩
    | some n =>
      by_cases hi : o.ino = n.ino ∧ o.kind = n.kind
      · rw [pe_same ho hn hi] at h; split at h <;> simp at h
      · rw [pe_diff ho hn hi] at h
        split at h
        · simp at h
        · split at h <;> simp at h

theorem pe_created_spec (h : Event.created x kd ∈ pathEvents correct sh d mv x) :
    ∃ n, find d x = some n ∧ kd = n.kind ∧ (∀ y, (y, x) ∉ mv) ∧
      (find sh x = none ∨ ∃ y, (x, y) ∈ mv) := by
  cases ho : find sh x with
  | none =>
    cases hn : find d x with
    | none => rw [pe_none ho hn] at h; simp at h
    | some n =>
      rw [pe_new ho hn] at h
      split at h <;> rename_i hs
      · simp at h
      · simp at h
        exact ⟨n, rfl, h, not_dst hs, Or.inl rfl⟩
  | some o =>
    cases hn : find d x with
    | none => rw [pe_gone ho hn] at h; split at h <;> simp at h
    | some n =>
      by_cases hi : o.ino = n.ino ∧ o.kind = n.kind
      · rw [pe_same ho hn hi] at h; split at h <;> simp at h
      · rw [pe_diff ho hn hi] at h
        split at h <;> rename_i hs
        · simp at h
        · split at h <;> rename_i hs2
          · simp at h
            exact ⟨n, rfl, h, not_dst hs, Or.inr (src_of hs2)⟩
          · simp at h

theorem pe_changed_spec (h : Event.changed x kd ∈ pathEvents correct sh d mv x) :
    ∃ o n, find sh x = some o ∧ find d x = some n ∧ kd = n.kind ∧
      ((o.ino = n.ino ∧ o.kind = n.kind) ∨ ((∀ y, (x, y) ∉ mv) ∧ ∀ y, (y, x) ∉ mv)) := by
  cases ho : find sh x with
  | none =>
    cases hn : find d x with
    | none => rw [pe_none ho hn] at h; simp at h
    | some n => rw [pe_new ho hn] at h; split at h <;> simp at h
  | some o =>
    cases hn : find d x with
    | none => rw [pe_gone ho hn] at h; split at h <;> simp at h
    | some n =>
      by_cases hi : o.ino = n.ino ∧ o.kind = n.kind
      · rw [pe_same ho hn hi] at h
        split at h
        · simp at h
          exact ⟨o, n, rfl, rfl, h, Or.inl hi⟩
        · simp at h
      · rw [pe_diff ho hn hi] at h
        split at h <;> rename_i hs
        · simp at h
        · split at h <;> rename_i hs2
          · simp at h
          · simp at h
            exact ⟨o, n, rfl, rfl, h, Or.inr ⟨not_src hs2, not_dst hs⟩⟩

end Semantics

end StrataWatch
