import StrataWatch.Replay

namespace StrataWatch

theorem find?_beq_some {l : KTable} {x : Path} {kd : Kind} (hn : (l.map (·.1)).Nodup)
    (h : (x, kd) ∈ l) : l.find? (fun c => c.1 == x) = some (x, kd) := by
  induction l with
  | nil => simp at h
  | cons e es ih =>
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 h with h | h
    · subst h; simp
    · have hne : e.1 ≠ x := by
        intro hep
        apply hn.1
        simp only [List.mem_map]
        exact ⟨(x, kd), h, hep.symm⟩
      rw [List.find?_cons_of_neg (by simpa using hne)]
      exact ih hn.2 h

theorem find?_beq_none {l : KTable} {x : Path} (h : ∀ kd, (x, kd) ∉ l) :
    l.find? (fun c => c.1 == x) = none := by
  rw [List.find?_eq_none]
  intro e he hex
  simp only [beq_iff_eq] at hex
  exact h e.2 (hex ▸ he)

theorem filter_mono_le {l : List Event} {P1 P : Event → Bool} (h : ∀ e, P1 e = true → P e = true) :
    (l.filter P1).length ≤ (l.filter P).length := by
  have := filter_two_le (l := l) (P1 := P1) (P2 := fun _ => false) (P := P) (by simp) h (by simp)
  have h0 : (l.filter (fun _ => false)).length = 0 := by simp
  omega

section Facts

variable {sh : Table} {fs : Fs} {b : Batch}

theorem sel_mem {sel : Event → Option (Path × Kind)} {l : List Event} {e : Event} {r : Path × Kind}
    (he : e ∈ l) (hs : sel e = some r) : r ∈ l.filterMap sel :=
  List.mem_filterMap.2 ⟨e, he, hs⟩

theorem shape_removed (p : Path) (kd : Kind) :
    ∀ x, ((∃ k, Event.removed p kd = .removed x k) ∨ (∃ k, Event.removed p kd = .created x k) ∨
      (∃ k, Event.removed p kd = .changed x k)) → x = p := by
  rintro x (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩) <;> cases h <;> rfl

theorem shape_created (p : Path) (kd : Kind) :
    ∀ x, ((∃ k, Event.created p kd = .removed x k) ∨ (∃ k, Event.created p kd = .created x k) ∨
      (∃ k, Event.created p kd = .changed x k)) → x = p := by
  rintro x (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩) <;> cases h <;> rfl

theorem shape_changed (p : Path) (kd : Kind) :
    ∀ x, ((∃ k, Event.changed p kd = .removed x k) ∨ (∃ k, Event.changed p kd = .created x k) ∨
      (∃ k, Event.changed p kd = .changed x k)) → x = p := by
  rintro x (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩) <;> cases h <;> rfl

theorem F_rem {x : Path} {kd : Kind} (h : (x, kd) ∈ (normalise sh fs b).events.filterMap selRemoved) :
    x ∈ scope correct sh fs b ∧
      Event.removed x kd ∈ pathEvents correct sh fs.entries
        (moves correct sh fs.entries (scope correct sh fs b)) x := by
  obtain ⟨e, he, hs⟩ := List.mem_filterMap.1 h
  cases e <;> simp [selRemoved] at hs
  obtain ⟨rfl, rfl⟩ := hs
  exact flat_event_at he (shape_removed _ _) (by intros; simp)

theorem F_cre {x : Path} {kd : Kind} (h : (x, kd) ∈ (normalise sh fs b).events.filterMap selCreated) :
    x ∈ scope correct sh fs b ∧
      Event.created x kd ∈ pathEvents correct sh fs.entries
        (moves correct sh fs.entries (scope correct sh fs b)) x := by
  obtain ⟨e, he, hs⟩ := List.mem_filterMap.1 h
  cases e <;> simp [selCreated] at hs
  obtain ⟨rfl, rfl⟩ := hs
  exact flat_event_at he (shape_created _ _) (by intros; simp)

theorem F_chg {x : Path} {kd : Kind} (h : (x, kd) ∈ (normalise sh fs b).events.filterMap selChanged) :
    x ∈ scope correct sh fs b ∧
      Event.changed x kd ∈ pathEvents correct sh fs.entries
        (moves correct sh fs.entries (scope correct sh fs b)) x := by
  obtain ⟨e, he, hs⟩ := List.mem_filterMap.1 h
  cases e <;> simp [selChanged] at hs
  obtain ⟨rfl, rfl⟩ := hs
  exact flat_event_at he (shape_changed _ _) (by intros; simp)

theorem M_meta {x q : Path} (hm : (x, q) ∈ moves correct sh fs.entries (scope correct sh fs b)) :
    ∃ o n, find sh x = some o ∧ find fs.entries q = some n ∧ o.ino = n.ino ∧ o.kind = n.kind ∧
      x ∈ scope correct sh fs b ∧ q ∈ scope correct sh fs b ∧
      inoAt fs.entries x ≠ some o.ino ∧ inoAt sh q ≠ some o.ino := by
  obtain ⟨i, hc⟩ := cand_spec (mem_moves_cand hm)
  obtain ⟨o, ho, hoi⟩ := inoAt_eq_some.1 hc.psh
  obtain ⟨n, hn, hni⟩ := inoAt_eq_some.1 hc.qd
  have hk := hc.kind
  rw [ho, hn] at hk
  simp only [Option.map_some, Option.some.injEq] at hk
  subst hoi
  exact ⟨o, n, ho, hn, hni.symm, hk, hc.ps, hc.qs, hc.pd, hc.qsh⟩

theorem F_from {x : Path} {kd : Kind} (h : (x, kd) ∈ (normalise sh fs b).events.filterMap selFrom) :
    ∃ q, (x, q) ∈ moves correct sh fs.entries (scope correct sh fs b) ∧
      ∃ o n, find sh x = some o ∧ find fs.entries q = some n ∧ kd = n.kind := by
  obtain ⟨e, he, hs⟩ := List.mem_filterMap.1 h
  cases e with
  | renamed a q k c =>
    simp only [selFrom, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    obtain ⟨hm, o, n, ho, hn, hk⟩ := renamed_mem_events he
    exact ⟨q, hm, o, n, ho, hn, hk⟩
  | _ => simp [selFrom] at hs

theorem F_to {q : Path} {kd : Kind} (h : (q, kd) ∈ (normalise sh fs b).events.filterMap selTo) :
    ∃ x, (x, q) ∈ moves correct sh fs.entries (scope correct sh fs b) ∧
      ∃ n, find fs.entries q = some n ∧ kd = n.kind := by
  obtain ⟨e, he, hs⟩ := List.mem_filterMap.1 h
  cases e with
  | renamed a c k t =>
    simp only [selTo, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    obtain ⟨hm, o, n, _, hn, hk⟩ := renamed_mem_events he
    exact ⟨a, hm, n, hn, hk⟩
  | _ => simp [selTo] at hs

theorem M_from {x q : Path} (hm : (x, q) ∈ moves correct sh fs.entries (scope correct sh fs b)) :
    ∃ kd, (x, kd) ∈ leavingOf (normalise sh fs b).events := by
  obtain ⟨o, n, ho, hn, _⟩ := M_meta hm
  exact ⟨n.kind, List.mem_append_right _ (sel_mem (renamed_of_move hm ho hn) rfl)⟩

theorem M_to {x q : Path} (hm : (x, q) ∈ moves correct sh fs.entries (scope correct sh fs b)) :
    ∃ n, find fs.entries q = some n ∧ (q, n.kind) ∈ arrivingOf (normalise sh fs b).events := by
  obtain ⟨o, n, ho, hn, _⟩ := M_meta hm
  exact ⟨n, hn, List.mem_append_left _ (sel_mem (renamed_of_move hm ho hn) rfl)⟩

theorem pe_ev {x : Path} {e : Event} (hx : x ∈ scope correct sh fs b)
    (he : e ∈ pathEvents correct sh fs.entries (moves correct sh fs.entries (scope correct sh fs b)) x) :
    e ∈ (normalise sh fs b).events := pathEvent_mem_events hx he

end Facts

theorem events_replay : EventsReplay normalise := by
  intro sh fs b hsh hd hloc
  have hshk := (shadowWF_parts hsh).1
  have pc := pre_count sh fs b
  have qc := post_count sh fs b
  have c2 : ((leavingOf (normalise sh fs b).events).map (·.1)).Nodup := by
    apply nodup_keys_of_filter
    intro p
    unfold leavingOf
    rw [List.filter_append, List.length_append]
    have a1 := sel_count (l := (normalise sh fs b).events) (sel := selRemoved) (p := p)
    have a2 := sel_count (l := (normalise sh fs b).events) (sel := selFrom) (p := p)
    have a3 := filter_two_le (l := (normalise sh fs b).events) (P1 := fun e => (selRemoved e).map (·.1) == some p)
      (P2 := fun e => (selFrom e).map (·.1) == some p) (P := fun e => preSubject e == some p)
      (by intro e; cases e <;> simp [selRemoved, selFrom])
      (by intro e; cases e <;> simp [selRemoved, preSubject])
      (by intro e; cases e <;> simp [selFrom, preSubject])
    have := pc p
    omega
  have c4 : ((arrivingOf (normalise sh fs b).events).map (·.1)).Nodup := by
    apply nodup_keys_of_filter
    intro p
    unfold arrivingOf
    rw [List.filter_append, List.length_append]
    have a1 := sel_count (l := (normalise sh fs b).events) (sel := selTo) (p := p)
    have a2 := sel_count (l := (normalise sh fs b).events) (sel := selCreated) (p := p)
    have a3 := filter_two_le (l := (normalise sh fs b).events) (P1 := fun e => (selTo e).map (·.1) == some p)
      (P2 := fun e => (selCreated e).map (·.1) == some p) (P := fun e => postSubject e == some p)
      (by intro e; cases e <;> simp [selTo, selCreated])
      (by intro e; cases e <;> simp [selTo, postSubject])
      (by intro e; cases e <;> simp [selCreated, postSubject])
    have := qc p
    omega
  have c6 : (((normalise sh fs b).events.filterMap selChanged).map (·.1)).Nodup := by
    apply nodup_keys_of_filter
    intro p
    have a1 := sel_count (l := (normalise sh fs b).events) (sel := selChanged) (p := p)
    have a3 := filter_mono_le (l := (normalise sh fs b).events) (P1 := fun e => (selChanged e).map (·.1) == some p)
      (P := fun e => preSubject e == some p)
      (by intro e; cases e <;> simp [selChanged, preSubject])
    have := pc p
    omega
  have kept_eq : ∀ x, findK (keptOf (kinds sh) (normalise sh fs b).events) x =
      if (leavingOf (normalise sh fs b).events).any (fun l => l.1 == x) then none else (find sh x).map (·.kind) := by
    intro x
    unfold keptOf
    rw [findK_filter_key (g := fun p => !((leavingOf (normalise sh fs b).events).any (fun l => l.1 == p))), findK_kinds]
    split <;> rename_i h <;> simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at h <;>
      simp [h]
  have leave_iff : ∀ x, (leavingOf (normalise sh fs b).events).any (fun l => l.1 == x) = true ↔ ∃ kd, (x, kd) ∈ leavingOf (normalise sh fs b).events := by
    intro x
    simp only [List.any_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨⟨a, kd⟩, h, rfl⟩; exact ⟨kd, h⟩
    · rintro ⟨kd, h⟩; exact ⟨(x, kd), h, rfl⟩
  have not_leave_changed : ∀ x kd, (x, kd) ∈ (normalise sh fs b).events.filterMap selChanged → ¬ ∃ kd', (x, kd') ∈ leavingOf (normalise sh fs b).events := by
    intro x kd hc ⟨kd', hl⟩
    obtain ⟨hx, hpe⟩ := F_chg hc
    rcases List.mem_append.1 hl with hl | hl
    · obtain ⟨_, hpe'⟩ := F_rem hl
      have := eq_of_mem_le_one hpe hpe' pathEvents_length
      cases this
    · obtain ⟨q, hm, _⟩ := F_from hl
      obtain ⟨o, n, ho, hn, hon, hino⟩ := pe_changed_spec hpe
      obtain ⟨o', n', ho', _, _, _, _, _, hdx, _⟩ := M_meta hm
      rw [ho] at ho'
      cases ho'
      rcases hino with hino | ⟨hns, _⟩
      · exact hdx (by rw [inoAt_of_find hn, hino.1])
      · exact hns q hm
  have c3 : ∀ e ∈ arrivingOf (normalise sh fs b).events, findK (keptOf (kinds sh) (normalise sh fs b).events) e.1 = none := by
    rintro ⟨q, kd⟩ he
    rw [kept_eq]
    split
    · rfl
    · rename_i hnl
      rw [leave_iff] at hnl
      rcases List.mem_append.1 he with he | he
      · obtain ⟨x, hm, _⟩ := F_to he
        rcases moves_closed hm with h | ⟨o', ho', h⟩
        · simp only at h; simp [h]
        · obtain ⟨a, c⟩ := o'
          simp only at h
          subst h
          exact absurd (M_from ho') hnl
      · obtain ⟨_, hpe⟩ := F_cre he
        obtain ⟨_, _, _, _, h | ⟨y, hy⟩⟩ := pe_created_spec hpe
        · simp [h]
        · exact absurd (M_from hy) hnl
  have c1 : ∀ e ∈ leavingOf (normalise sh fs b).events, findK (kinds sh) e.1 = some e.2 := by
    rintro ⟨x, kd⟩ he
    rw [findK_kinds]
    rcases List.mem_append.1 he with he | he
    · obtain ⟨_, hpe⟩ := F_rem he
      obtain ⟨o, ho, _, hk', _⟩ := pe_removed_spec hpe
      simp [ho, hk']
    · obtain ⟨q, hm, o, n, ho, hn, hk'⟩ := F_from he
      obtain ⟨o', n', ho', hn', _, hkind, _⟩ := M_meta hm
      rw [ho] at ho'; cases ho'
      rw [hn] at hn'; cases hn'
      simp [ho, hk', hkind]
  have c5 : ∀ e ∈ (normalise sh fs b).events.filterMap selChanged, (findK (keptOf (kinds sh) (normalise sh fs b).events ++ arrivingOf (normalise sh fs b).events) e.1).isSome := by
    rintro ⟨x, kd⟩ hc
    rw [findK_append, kept_eq]
    have hnl := not_leave_changed x kd hc
    rw [← leave_iff] at hnl
    obtain ⟨_, hpe⟩ := F_chg hc
    obtain ⟨o, n, ho, _⟩ := pe_changed_spec hpe
    simp [hnl, ho]
  refine ⟨_, replay_some (kinds sh) (normalise sh fs b).events c1 c2 c3 c4 c5 c6, fun x => ?_⟩
  rw [findK_map_upd, findK_append, find_normalise_shadow]
  by_cases hA : ∃ ka, (x, ka) ∈ arrivingOf (normalise sh fs b).events
  · obtain ⟨ka, hA⟩ := hA
    have hk0 := c3 _ hA
    rw [hk0, findK_some_of_mem c4 hA]
    have hnc : ∀ kc, (x, kc) ∉ (normalise sh fs b).events.filterMap selChanged := by
      intro kc hc
      obtain ⟨hx, hpe⟩ := F_chg hc
      obtain ⟨o, n, ho, hn, _, hino⟩ := pe_changed_spec hpe
      rcases List.mem_append.1 hA with hA | hA
      · obtain ⟨y, hm, _⟩ := F_to hA
        rcases hino with hino | ⟨_, hnd⟩
        · obtain ⟨o', n', _, hn', hon', _, _, _, _, hsq⟩ := M_meta hm
          rw [hn] at hn'; cases hn'
          exact hsq (by rw [inoAt_of_find ho, hino.1, hon'])
        · exact hnd y hm
      · obtain ⟨_, hpe'⟩ := F_cre hA
        have := eq_of_mem_le_one hpe hpe' pathEvents_length
        cases this
    rw [find?_beq_none hnc]
    have hx : x ∈ scope correct sh fs b := by
      rcases List.mem_append.1 hA with hA | hA
      · obtain ⟨y, hm, _⟩ := F_to hA
        exact (M_meta hm).choose_spec.choose_spec.2.2.2.2.2.1
      · exact (F_cre hA).1
    rw [ite_eq_left hx]
    rcases List.mem_append.1 hA with hA | hA
    · obtain ⟨y, _, n, hn, rfl⟩ := F_to hA
      simp [hn]
    · obtain ⟨_, hpe⟩ := F_cre hA
      obtain ⟨n, hn, rfl, _⟩ := pe_created_spec hpe
      simp [hn]
  · have hA' : ∀ ka, (x, ka) ∉ arrivingOf (normalise sh fs b).events := fun ka h => hA ⟨ka, h⟩
    rw [findK_none_iff.2 hA', Option.or_none]
    by_cases hC : ∃ kc, (x, kc) ∈ (normalise sh fs b).events.filterMap selChanged
    · obtain ⟨kc, hC⟩ := hC
      have hnl := not_leave_changed x kc hC
      rw [← leave_iff] at hnl
      rw [kept_eq, ite_eq_right hnl, find?_beq_some c6 hC]
      obtain ⟨hx, hpe⟩ := F_chg hC
      obtain ⟨o, n, ho, hn, rfl, _⟩ := pe_changed_spec hpe
      simp [ho, hn, hx]
    · have hC' : ∀ kc, (x, kc) ∉ (normalise sh fs b).events.filterMap selChanged := fun kc h => hC ⟨kc, h⟩
      rw [find?_beq_none hC', kept_eq]
      have idm : ∀ o : Option Kind, o.map (fun kd => kd) = o := fun o => by cases o <;> rfl
      by_cases hL : (leavingOf (normalise sh fs b).events).any (fun l => l.1 == x) = true
      · rw [ite_eq_left hL]
        obtain ⟨kl, hl⟩ := (leave_iff x).1 hL
        have hx : x ∈ scope correct sh fs b := by
          rcases List.mem_append.1 hl with hl | hl
          · exact (F_rem hl).1
          · obtain ⟨q, hm, _⟩ := F_from hl
            exact (M_meta hm).choose_spec.choose_spec.2.2.2.2.1
        rw [ite_eq_left hx]
        rcases List.mem_append.1 hl with hl | hl
        · obtain ⟨_, hpe⟩ := F_rem hl
          obtain ⟨o, _, hn, _⟩ := pe_removed_spec hpe
          simp [hn]
        · obtain ⟨q, hm, _⟩ := F_from hl
          obtain ⟨o, n', ho, _, _, _, _, _, hdx, _⟩ := M_meta hm
          cases hn : find fs.entries x with
          | none => rfl
          | some n =>
            exfalso
            have hni : o.ino ≠ n.ino := fun h => hdx (by rw [inoAt_of_find hn, h])
            have hsrc : (moves correct sh fs.entries (scope correct sh fs b)).any (fun m => m.1 == x) = true := by
              simp only [List.any_eq_true, beq_iff_eq]; exact ⟨(x, q), hm, rfl⟩
            by_cases hdst : (moves correct sh fs.entries (scope correct sh fs b)).any (fun m => m.2 == x) = true
            · obtain ⟨⟨y, x'⟩, hy, hyx⟩ := List.any_eq_true.1 hdst
              simp only [beq_iff_eq] at hyx
              subst hyx
              obtain ⟨n'', _, hto⟩ := M_to hy
              exact hA ⟨_, hto⟩
            · have he : Event.created x n.kind ∈ pathEvents correct sh fs.entries
                  (moves correct sh fs.entries (scope correct sh fs b)) x := by
                rw [pe_diff ho hn (fun h => hni h.1), ite_eq_right hdst, ite_eq_left hsrc]; simp
              exact hA ⟨_, List.mem_append_right _ (sel_mem (pe_ev hx he) rfl)⟩
      · rw [ite_eq_right hL, idm]
        have hnl : ¬ ∃ kd, (x, kd) ∈ leavingOf (normalise sh fs b).events := fun h => hL ((leave_iff x).2 h)
        split <;> rename_i hx
        · cases ho : find sh x with
          | none =>
            cases hn : find fs.entries x with
            | none => rfl
            | some n =>
              exfalso
              by_cases hdst : (moves correct sh fs.entries (scope correct sh fs b)).any (fun m => m.2 == x) = true
              · obtain ⟨⟨y, x'⟩, hy, hyx⟩ := List.any_eq_true.1 hdst
                simp only [beq_iff_eq] at hyx
                subst hyx
                obtain ⟨_, _, hto⟩ := M_to hy
                exact hA ⟨_, hto⟩
              · have he : Event.created x n.kind ∈ pathEvents correct sh fs.entries
                    (moves correct sh fs.entries (scope correct sh fs b)) x := by
                  rw [pe_new ho hn, ite_eq_right hdst]; simp
                exact hA ⟨_, List.mem_append_right _ (sel_mem (pe_ev hx he) rfl)⟩
          | some o =>
            cases hn : find fs.entries x with
            | none =>
              exfalso
              by_cases hsrc : (moves correct sh fs.entries (scope correct sh fs b)).any (fun m => m.1 == x) = true
              · obtain ⟨y, hy⟩ := src_of hsrc
                exact hnl (M_from hy)
              · have he : Event.removed x o.kind ∈ pathEvents correct sh fs.entries
                    (moves correct sh fs.entries (scope correct sh fs b)) x := by
                  rw [pe_gone ho hn, ite_eq_right hsrc]; simp
                exact hnl ⟨_, List.mem_append_left _ (sel_mem (pe_ev hx he) rfl)⟩
            | some n =>
              by_cases hi : o.ino = n.ino ∧ o.kind = n.kind
              · simp [hi.2]
              · exfalso
                by_cases hdst : (moves correct sh fs.entries (scope correct sh fs b)).any (fun m => m.2 == x) = true
                · obtain ⟨⟨y, x'⟩, hy, hyx⟩ := List.any_eq_true.1 hdst
                  simp only [beq_iff_eq] at hyx
                  subst hyx
                  obtain ⟨_, _, hto⟩ := M_to hy
                  exact hA ⟨_, hto⟩
                · by_cases hsrc : (moves correct sh fs.entries (scope correct sh fs b)).any (fun m => m.1 == x) = true
                  · obtain ⟨y, hy⟩ := src_of hsrc
                    exact hnl (M_from hy)
                  · have he : Event.changed x n.kind ∈ pathEvents correct sh fs.entries
                        (moves correct sh fs.entries (scope correct sh fs b)) x := by
                      rw [pe_diff ho hn hi, ite_eq_right hdst, ite_eq_right hsrc]; simp
                    exact hC ⟨_, sel_mem (pe_ev hx he) rfl⟩
        · rfl

end StrataWatch
