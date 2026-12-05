import StrataWatch.ReplayProof

namespace StrataWatch

theorem find_view_wanted {d : Table} {p : Path} (h : wanted p = true) : find (view d) p = find d p := by
  rw [view_find, ite_eq_left h]

theorem mem_diffPaths {sh d : Table} {p : Path} (h : find sh p ≠ find (view d) p) :
    p ∈ diffPaths sh d := by
  unfold diffPaths
  rw [mem_dedup, List.mem_filter]
  refine ⟨?_, by simpa using h⟩
  rw [List.mem_append]
  cases hs : find sh p with
  | some m => exact Or.inl (mem_keys.2 ⟨m, find_some_mem hs⟩)
  | none =>
    cases hv : find (view d) p with
    | some m => exact Or.inr (mem_keys.2 ⟨m, find_some_mem hv⟩)
    | none => rw [hs, hv] at h; exact absurd rfl h

theorem wanted_of_diff {sh d : Table} (hsh : shadowWF sh = true) {p : Path}
    (h : find sh p ≠ find (view d) p) : wanted p = true := by
  cases hs : find sh p with
  | some m => exact (shadowWF_parts hsh).2.2 _ (find_some_mem hs)
  | none =>
    rw [view_find] at h
    by_cases hw : wanted p = true
    · exact hw
    · rw [ite_eq_right hw, hs] at h; exact absurd rfl h

theorem covered_mem_scope {sh : Table} {fs : Fs} {b : Batch} {x : Path} (hsh : shadowWF sh = true)
    (hd : diskWF fs.entries = true) (hloc : LocateSound fs) (hc : Covered fs b x)
    (hw : wanted x = true) (hk : x ∈ keys fs.entries ∨ x ∈ keys sh) : x ∈ scope correct sh fs b := by
  rcases hc with h | ⟨r, hr, hp⟩ | ⟨t, ht, hwt, hp⟩ | ⟨t, ht, hwt, hf, hx⟩
  · exact touched_mem_scope h hw
  · exact rescan_mem_scope hr hp hw hk
  · exact walked_mem_scope ht hwt hp hw hk
  · by_cases hxt : x = t
    · subst hxt
      exact touched_mem_scope ht hw
    · exact scope_closed hsh hd hloc (mem_grow_spell (touched_mem_scope ht hwt) (Or.inl hx) hxt hf.symm hw)

theorem sh_key {sh : Table} {p : Path} {m : Meta} (h : find sh p = some m) {d : Table} :
    p ∈ keys d ∨ p ∈ keys sh :=
  Or.inr (mem_keys.2 ⟨m, find_some_mem h⟩)

theorem d_key {d : Table} {p : Path} {m : Meta} (h : find d p = some m) {sh : Table} :
    p ∈ keys d ∨ p ∈ keys sh :=
  Or.inl (mem_keys.2 ⟨m, find_some_mem h⟩)

theorem table_sound_touched : TableSoundTouched normalise := by
  intro sh fs b hsh _ _ hcov p
  rw [find_normalise_shadow]
  split <;> rename_i hp
  · rw [find_view_wanted (scope_wanted hp)]
  · refine Classical.byContradiction (fun hne => ?_)
    apply hp
    apply touched_mem_scope _ (wanted_of_diff hsh hne)
    simp only [touchedCovers, List.all_eq_true, List.contains_iff_mem] at hcov
    exact hcov p (mem_diffPaths hne)


theorem rescan_complete : RescanComplete normalise := by
  intro sh fs b r p _ _ _ hr hpre hw
  rw [find_normalise_shadow, find_view_wanted hw]
  split <;> rename_i hp
  · rfl
  · cases hs : find sh p with
    | some m => exact absurd (rescan_mem_scope hr hpre hw (Or.inr (mem_keys.2 ⟨m, find_some_mem hs⟩))) hp
    | none =>
      cases hd : find fs.entries p with
      | none => rfl
      | some m => exact absurd (rescan_mem_scope hr hpre hw (Or.inl (mem_keys.2 ⟨m, find_some_mem hd⟩))) hp

theorem sameObject_false_of_ino {a b : Meta} (h : a.ino ≠ b.ino) :
    sameObject correct (some a) (some b) = false := by
  simp [sameObject, sameMeta, h]

theorem rename_cand {sh : Table} {fs : Fs} {b : Batch} {p q : Path} {m m' : Meta}
    (hk : inodeKinds sh fs.entries = true)
    (hp : p ∈ scope correct sh fs b) (hq : q ∈ scope correct sh fs b)
    (hsp : find sh p = some m) (hdq : find fs.entries q = some m') (hi : m'.ino = m.ino)
    (hdp : inoAt fs.entries p ≠ some m.ino) (hqsh : inoAt sh q ≠ some m.ino)
    (hls : ∀ x, inoAt sh x = some m.ino → x = p) (hld : ∀ x, inoAt fs.entries x = some m.ino → x = q) :
    (p, q) ∈ candidates correct sh fs.entries (scope correct sh fs b) := by
  apply cand_intro scope_nodup (i := m.ino)
  · refine ⟨hp, hq, inoAt_of_find hsp, hdp, by rw [inoAt_of_find hdq, hi], hqsh, ?_⟩
    rw [hsp, hdq]
    simp [inodeKinds_spec hk hsp hdq hi.symm]
  · exact fun x _ h _ => hls x h
  · exact fun x _ h _ => hld x h

theorem rename_emitted : RenameEmitted normalise := by
  intro sh fs b p q m m' hsh hd hloc hk htq hwp hwq _ hsp hdq hi hdp hlsh hld hsq
  have hq := covered_mem_scope hsh hd hloc htq hwq (d_key hdq)
  have hp := scope_closed hsh hd hloc (mem_grow_sib hq (Or.inr hdq) (find_some_mem hsp) hi.symm hwp)
  have hc := rename_cand hk hp hq hsp hdq hi hdp
    (inoAt_of_find_none hsq) (fun x h => eq_of_links_singleton hlsh h)
    (fun x h => eq_of_links_singleton hld h)
  have := renamed_of_move (b := b) (mem_moves_of_vacant hc hsq) hsp hdq
  rw [← inodeKinds_spec hk hsp hdq hi.symm] at this
  exact ⟨_, this⟩

theorem swap_emitted : SwapEmitted normalise := by
  intro sh fs b p q m n hsh hd hloc hk htp htq hwp hwq hpq hsp hsq hdp hdq hlp hlq hldm hldn
  have hp := covered_mem_scope hsh hd hloc htp hwp (sh_key hsp)
  have hq := covered_mem_scope hsh hd hloc htq hwq (sh_key hsq)
  have hmn : m.ino ≠ n.ino := by
    intro h
    rw [h, hlq] at hlp
    exact hpq (List.singleton_inj.1 hlp).symm
  obtain ⟨m', hdq', hm'⟩ := inoAt_eq_some.1 hdq
  obtain ⟨n', hdp', hn'⟩ := inoAt_eq_some.1 hdp
  have c1 := rename_cand hk hp hq hsp hdq' hm' (by rw [hdp]; simpa using Ne.symm hmn)
    (by rw [inoAt_of_find hsq]; simpa using Ne.symm hmn)
    (fun x h => eq_of_links_singleton hlp h) (fun x h => eq_of_links_singleton hldm h)
  have c2 := rename_cand hk hq hp hsq hdp' hn' (by rw [hdq]; simpa using hmn)
    (by rw [inoAt_of_find hsp]; simpa using hmn)
    (fun x h => eq_of_links_singleton hlq h) (fun x h => eq_of_links_singleton hldn h)
  have hK : [(p, q), (q, p)] ⊆ moves correct sh fs.entries (scope correct sh fs b) := by
    rw [moves_eq]
    apply accept_keeps sh [(p, q), (q, p)]
    · intro c hc o ho
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      have h1 : (p, q) ∈ c := hc (by simp)
      have h2 : (q, p) ∈ c := hc (by simp)
      rcases ho with rfl | rfl
      · simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
        exact Or.inr ⟨(q, p), h2, rfl⟩
      · simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
        exact Or.inr ⟨(p, q), h1, rfl⟩
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact c1
      · exact c2
  have e1 := renamed_of_move (b := b) (hK (by simp)) hsp hdq'
  have e2 := renamed_of_move (b := b) (hK (by simp)) hsq hdp'
  rw [← inodeKinds_spec hk hsp hdq' hm'.symm] at e1
  rw [← inodeKinds_spec hk hsq hdp' hn'.symm] at e2
  exact ⟨⟨_, e1⟩, ⟨_, e2⟩⟩

theorem no_rename_from_live_link : NoRenameFromLiveLink normalise := by
  intro sh fs b p q k c _ _ _ hsome hsame h
  obtain ⟨hm, _⟩ := renamed_mem_events h
  obtain ⟨i, hc⟩ := cand_spec (mem_moves_cand hm)
  exact hc.pd (hsame ▸ hc.psh)

theorem not_target_of_live {sh d : Table} {s : List Path} {p q x : Path} {i : Nat}
    (hl : links sh i = [p]) (hdp : inoAt d p = some i) (hdq : inoAt d q = some i)
    (hm : (x, q) ∈ moves correct sh d s) : False := by
  obtain ⟨j, hc⟩ := cand_spec (mem_moves_cand hm)
  have hij : j = i := by have := hc.qd; rw [hdq] at this; exact (Option.some.inj this).symm
  subst hij
  have := eq_of_links_singleton hl hc.psh
  subst this
  exact hc.pd hdp

theorem hard_link_is_created : HardLinkIsCreated normalise := by
  intro sh fs b p q m hsh hd hloc hk htq hwq hsp hfile hl hdp hdq hsq
  obtain ⟨n, hn, hni⟩ := inoAt_eq_some.1 hdq
  have hq := covered_mem_scope hsh hd hloc htq hwq (d_key hn)
  have hnd : (moves correct sh fs.entries (scope correct sh fs b)).any (fun m => m.2 == q) = false :=
    any_snd_false (fun y hy => not_target_of_live hl hdp hdq hy)
  have he := pathEvent_mem_events (b := b) (e := Event.created q n.kind) hq (by rw [pe_new hsq hn, hnd]; simp)
  rw [← inodeKinds_spec hk hsp hn hni.symm, hfile] at he
  exact he


theorem moves_nil_of_agree {sh d : Table} {s : List Path}
    (h : ∀ x ∈ s, find sh x = find d x ∨ inoAt sh x = inoAt d x) :
    moves correct sh d s = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro m hm
  obtain ⟨i, hc⟩ := cand_spec (mem_moves_cand hm)
  rcases h _ hc.ps with h | h
  · exact hc.pd (by unfold inoAt; rw [← h]; exact hc.psh)
  · exact hc.pd (h ▸ hc.psh)

theorem pe_agree {sh d : Table} {mv : List (Path × Path)} {x : Path} (h : find sh x = find d x) :
    pathEvents correct sh d mv x = [] := by
  cases ho : find sh x with
  | none => rw [ho] at h; exact pe_none ho h.symm
  | some o =>
    rw [ho] at h
    rw [pe_same ho h.symm ⟨rfl, rfl⟩]
    simp

theorem agree_quiet {sh : Table} {fs : Fs} {b : Batch}
    (h : ∀ x ∈ scope correct sh fs b, find sh x = find fs.entries x) :
    (normalise sh fs b).events = [] ∧ SameTable (normalise sh fs b).shadow sh := by
  have hmv : moves correct sh fs.entries (scope correct sh fs b) = [] :=
    moves_nil_of_agree (fun x hx => Or.inl (h x hx))
  refine ⟨?_, fun x => ?_⟩
  · rw [normalise_events, hmv]
    simp only [renameEvents, List.filterMap_nil, List.nil_append, List.flatMap_eq_nil_iff]
    exact fun x hx => pe_agree (h x hx)
  · rw [find_normalise_shadow]
    split <;> rename_i hx
    · exact (h x hx).symm
    · rfl

theorem quiescent : Quiescent normalise := by
  intro sh fs b _ _ _ hd
  apply agree_quiet
  intro x hx
  rw [← find_view_wanted (d := fs.entries) (scope_wanted hx)]
  refine Classical.byContradiction (fun hne => ?_)
  have := mem_diffPaths hne
  rw [hd] at this
  simp at this

theorem find_recordOwn {sh : Table} {p x : Path} {m : Meta} :
    find (recordOwn sh p m) x = if x = p then some m else find sh x := by
  unfold recordOwn
  rw [find_append, find_filter_key (g := fun q => q != p)]
  by_cases hx : x = p
  · subst hx
    simp [find]
  · have : find [(p, m)] x = none := by simp [find, Ne.symm hx]
    simp [hx, this]

theorem not_diff_of_agreeExcept {sh d : Table} {p x : Path} (hag : agreeExcept sh d p = true)
    (hxp : x ≠ p) (hwx : wanted x = true) : find sh x = find d x := by
  rw [← find_view_wanted (d := d) hwx]
  refine Classical.byContradiction (fun hne => ?_)
  have := mem_diffPaths hne
  simp only [agreeExcept, List.all_eq_true, beq_iff_eq] at hag
  exact hxp (hag x this)

theorem own_write_silent : OwnWriteSilent normalise := by
  intro sh fs p m _ _ _ _ hag hdp _
  apply agree_quiet
  intro x hx
  rw [find_recordOwn]
  split <;> rename_i hxp
  · subst hxp; exact hdp.symm
  · exact not_diff_of_agreeExcept hag hxp (scope_wanted hx)

theorem find_setEntry {t : Table} {p x : Path} {m : Meta} :
    find (setEntry t p m) x = if x = p then (find t p).map (fun _ => m) else find t x := by
  induction t with
  | nil => simp [setEntry, find_nil]
  | cons e es ih =>
    unfold setEntry at ih ⊢
    rw [List.map_cons]
    by_cases he : e.1 = p
    · rw [ite_eq_left he, find_cons, ih, find_cons, find_cons]
      by_cases hx : x = p
      · subst hx; simp [he]
      · simp [hx, he, Ne.symm hx]
    · rw [ite_eq_right he, find_cons, ih, find_cons, find_cons]
      by_cases hx : x = p
      · subst hx; simp [he]
      · simp [hx]

theorem own_write_then_external : OwnWriteThenExternal normalise := by
  intro sh fs p m m' _ _ _ hw hag hdp _ hfile hi hfile' hdiff
  have hagree : ∀ x, wanted x = true → x ≠ p →
      find (recordOwn sh p m) x = find (setEntry fs.entries p m') x := by
    intro x hwx hxp
    rw [find_recordOwn, find_setEntry, ite_eq_right hxp, ite_eq_right hxp]
    exact not_diff_of_agreeExcept hag hxp hwx
  have hsp : find (recordOwn sh p m) p = some m := by simp [find_recordOwn]
  have hdp' : find (setEntry fs.entries p m') p = some m' := by
    rw [find_setEntry, ite_eq_left rfl, hdp]
    rfl
  have hp : p ∈ scope correct (recordOwn sh p m) { fs with entries := setEntry fs.entries p m' } ⟨[p], []⟩ :=
    touched_mem_scope (by simp) hw
  rw [normalise_events]
  rw [moves_nil_of_agree]
  · simp only [renameEvents, List.filterMap_nil, List.nil_append]
    rw [flatMap_single scope_nodup hp, pe_same hsp hdp' ⟨hi.symm, by rw [hfile, hfile']⟩]
    · rw [ite_eq_left ⟨by simp [hfile'], hdiff.imp Ne.symm Ne.symm⟩, hfile']
    · intro x hx hxp
      exact pe_agree (hagree x (scope_wanted hx) hxp)
  · intro x hx
    by_cases hxp : x = p
    · subst hxp
      exact Or.inr (by rw [inoAt_of_find hsp, inoAt_of_find hdp', hi])
    · exact Or.inl (hagree x (scope_wanted hx) hxp)

theorem vanished_without_locate_is_removed : VanishedWithoutLocateIsRemoved normalise := by
  intro sh fs b p m hsh hd hnone htp hwp hsp hdp _ hout
  have hloc : LocateSound fs := fun f _ _ hf _ => by rw [hnone] at hf; cases hf
  have hp := covered_mem_scope hsh hd hloc htp hwp (sh_key hsp)
  have hns : (moves correct sh fs.entries (scope correct sh fs b)).any (fun m => m.1 == p) = false := by
    apply any_fst_false
    intro y hy
    obtain ⟨i, hc⟩ := cand_spec (mem_moves_cand hy)
    have hi : i = m.ino := by have h' := hc.psh; rw [inoAt_of_find hsp] at h'; exact (Option.some.inj h').symm
    subst hi
    exact hout y hc.qd hc.qs
  exact pathEvent_mem_events (e := Event.removed p m.kind) hp (by rw [pe_gone hsp hdp, hns]; simp)

theorem mem_links {t : Table} {x : Path} {i : Nat} (hn : (keys t).Nodup) (h : x ∈ links t i) :
    inoAt t x = some i := by
  simp only [links, keys, List.mem_map, List.mem_filter, beq_iff_eq] at h
  obtain ⟨⟨y, m⟩, ⟨hmem, hino⟩, rfl⟩ := h
  rw [inoAt_of_find (find_of_mem hn hmem), hino]

theorem replace_is_change : ReplaceIsChange normalise := by
  intro sh fs b p q m o hsh hd hloc hk htp htq hwp hwq hpq hsp hsq hlp hldm hdp hldo
  have hp := covered_mem_scope hsh hd hloc htp hwp (sh_key hsp)
  have hq := covered_mem_scope hsh hd hloc htq hwq (sh_key hsq)
  have hnoq : ∀ y, (q, y) ∉ candidates correct sh fs.entries (scope correct sh fs b) := by
    intro y hy
    obtain ⟨j, hc⟩ := cand_spec hy
    have hj : j = o.ino := by have h' := hc.psh; rw [inoAt_of_find hsq] at h'; exact (Option.some.inj h').symm
    subst hj
    exact inoAt_none_of_links_nil hldo hc.qd
  have hnotgt : ∀ y, (y, q) ∉ moves correct sh fs.entries (scope correct sh fs b) := by
    intro y hy
    rcases moves_closed hy with h | ⟨o', ho', h⟩
    · simp [hsq] at h
    · obtain ⟨a, b'⟩ := o'
      simp only at h
      subst h
      exact hnoq b' (mem_moves_cand ho')
  have hnsrcp : ∀ y, (p, y) ∉ moves correct sh fs.entries (scope correct sh fs b) := by
    intro y hy
    obtain ⟨i, hc⟩ := cand_spec (mem_moves_cand hy)
    have hi : i = m.ino := by have h' := hc.psh; rw [inoAt_of_find hsp] at h'; exact (Option.some.inj h').symm
    subst hi
    have := eq_of_links_singleton hldm hc.qd
    subst this
    exact hnotgt p hy
  have hmo : m.ino ≠ o.ino := by
    intro h
    have := eq_of_links_singleton hlp (by rw [inoAt_of_find hsq, h])
    exact hpq this.symm
  have hqd : inoAt fs.entries q = some m.ino :=
    mem_links (x := q) (diskWF_parts hd).1 (by rw [hldm]; simp)
  obtain ⟨n, hn, hni⟩ := inoAt_eq_some.1 hqd
  refine ⟨?_, ?_, ?_⟩
  · have hnsq : (moves correct sh fs.entries (scope correct sh fs b)).any (fun m => m.1 == q) = false :=
      any_fst_false (fun y hy => hnoq y (mem_moves_cand hy))
    have := pathEvent_mem_events (b := b) (e := Event.changed q n.kind) hq
      (by rw [pe_diff hsq hn (fun h => hmo (by rw [h.1, hni])), any_snd_false hnotgt, hnsq]; simp)
    rwa [← inodeKinds_spec hk hsp hn hni.symm] at this
  · exact pathEvent_mem_events (e := Event.removed p m.kind) hp (by rw [pe_gone hsp hdp, any_fst_false hnsrcp]; simp)
  · intro c h
    exact hnsrcp q (renamed_mem_events h).1

theorem filter_flatMap_single {s : List Path} {g : Path → List Event} {P : Event → Bool} {p : Path}
    (hs : s.Nodup) (hp : p ∈ s) (h : ∀ x ∈ s, x ≠ p → (g x).filter P = []) :
    (s.flatMap g).filter P = (g p).filter P := by
  rw [List.filter_flatMap]
  exact flatMap_single hs hp h

theorem same_path_replace_is_changed : SamePathReplaceIsChanged normalise := by
  intro sh fs b p o n hsh hd hloc htp hwp hsp hdp hino hlsn hldo
  have hp := covered_mem_scope hsh hd hloc htp hwp (sh_key hsp)
  have hnsrc : ∀ y, (p, y) ∉ moves correct sh fs.entries (scope correct sh fs b) := by
    intro y hy
    obtain ⟨i, hc⟩ := cand_spec (mem_moves_cand hy)
    have hi : i = o.ino := by have h' := hc.psh; rw [inoAt_of_find hsp] at h'; exact (Option.some.inj h').symm
    subst hi
    exact inoAt_none_of_links_nil hldo hc.qd
  have hntgt : ∀ y, (y, p) ∉ moves correct sh fs.entries (scope correct sh fs b) := by
    intro y hy
    obtain ⟨i, hc⟩ := cand_spec (mem_moves_cand hy)
    have hi : i = n.ino := by have h' := hc.qd; rw [inoAt_of_find hdp] at h'; exact (Option.some.inj h').symm
    subst hi
    exact inoAt_none_of_links_nil hlsn hc.psh
  rw [normalise_events, List.filter_append]
  have hr : (renameEvents sh fs.entries (moves correct sh fs.entries (scope correct sh fs b))).filter
      (fun e => preSubject e == some p || postSubject e == some p) = [] := by
    rw [List.filter_eq_nil_iff]
    intro e he
    obtain ⟨⟨a, c⟩, hm, _, _, _, _, rfl⟩ := mem_renameEvents.1 he
    simp only [preSubject, postSubject, Bool.or_eq_true, beq_iff_eq, Option.some.injEq, not_or]
    exact ⟨fun h => hnsrc c (h ▸ hm), fun h => hntgt a (h ▸ hm)⟩
  rw [hr, List.nil_append, filter_flatMap_single scope_nodup hp]
  · rw [pe_diff hsp hdp (fun h => hino h.1), any_snd_false hntgt, any_fst_false hnsrc]
    simp [preSubject]
  · intro x _ hxp
    rw [List.filter_eq_nil_iff]
    intro e he
    rcases pathEvents_shape he with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      simp [preSubject, postSubject, hxp]

theorem prefix_mem_properAncestors {a s : Path} (ha : a ≠ []) (hs : s ≠ []) :
    a ∈ properAncestors (a ++ s) := by
  rw [mem_properAncestors]
  refine ⟨a.length, List.length_pos_iff.2 ha, ?_, ?_⟩
  · simp only [List.length_append]
    have := List.length_pos_iff.2 hs
    omega
  · rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]

theorem folder_expansion : FolderExpansion normalise := by
  intro sh fs b d e c s m hsh hd hloc hk hse hren hs hwd hwe hsd hlsd hlde
  obtain ⟨hmv, o, n, ho, hn, hkind⟩ := renamed_mem_events hren
  obtain ⟨i, hc⟩ := cand_spec (mem_moves_cand hmv)
  have hclosed := scope_closed (b := b) hsh hd hloc
  have hodir : o.kind = .dir := by
    have := hc.kind
    rw [ho, hn] at this
    simp only [Option.map_some, Option.some.injEq] at this
    rw [this, ← hkind]
  have hoi : o.ino = i := by have h' := hc.psh; rw [inoAt_of_find ho] at h'; exact Option.some.inj h'
  have hstrict : ∀ a : Path, a ≠ [] → strictUnder a (a ++ s) = true := by
    intro a _
    simp only [strictUnder, List.length_append, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by have := List.length_pos_iff.2 hs; omega, ?_⟩
    simp
  have hde : d ≠ e := by
    intro h; subst h; exact hc.pd hc.qd
  have hds : d ++ s ∈ scope correct sh fs b := by
    apply hclosed
    apply mem_grow_dir hc.ps
    · cases hdd : find fs.entries d with
      | none => simp [sameObject, ho]
      | some x =>
        rw [ho]
        apply sameObject_false_of_ino
        intro hx
        exact hc.pd (by rw [inoAt_of_find hdd, ← hx, hoi])
    · simp [isKind, ho, hodir]
    · exact mem_keys.2 ⟨m, find_some_mem hsd⟩
    · exact hstrict d (wanted_ne_nil (scope_wanted hc.ps))
    · exact hwd
  obtain ⟨m', hm', hm'i⟩ := inoAt_eq_some.1 (mem_links (x := e ++ s) (diskWF_parts hd).1 (by rw [hlde]; simp))
  have hes : e ++ s ∈ scope correct sh fs b := by
    apply hclosed
    apply mem_grow_dir_disk hc.qs
    · simp [sameObject, hse]
    · simp [isKind, hn, ← hkind]
    · exact mem_keys.2 ⟨m', find_some_mem hm'⟩
    · exact hstrict e (wanted_ne_nil (scope_wanted hc.qs))
    · exact hwe
  have hdsne : d ++ s ≠ e ++ s := fun h => hde (List.append_cancel_right h)
  have hsh_es : find sh (e ++ s) = none := by
    rw [find_none_iff]
    intro hk'
    obtain ⟨_, hst, hsw⟩ := shadowWF_parts hsh
    obtain ⟨x, hx, _⟩ := ancestor_mem_keys hst (fun e he => wanted_ne_nil (hsw e he)) hk'
      (prefix_mem_properAncestors (wanted_ne_nil (scope_wanted hc.qs)) hs)
    rw [hse] at hx
    cases hx
  have hcand := rename_cand hk hds hes hsd hm' hm'i
    (fun h => hdsne (eq_of_links_singleton hlde h))
    (inoAt_of_find_none hsh_es)
    (fun x h => eq_of_links_singleton hlsd h) (fun x h => eq_of_links_singleton hlde h)
  have := renamed_of_move (b := b) (mem_moves_of_vacant hcand hsh_es) hsd hm'
  rw [← inodeKinds_spec hk hsd hm' hm'i.symm] at this
  exact ⟨_, this⟩

theorem split_rename_located : SplitRenameLocated normalise := by
  intro sh fs p q m hsh hd hloc hcomp hk hwp hwq _ hsp hdq hdp hlsh hld hsq
  have hp := touched_mem_scope (sh := sh) (fs := fs) (b := ⟨[p], []⟩) (by simp) hwp
  obtain ⟨m', hm', hm'i⟩ := inoAt_eq_some.1 hdq
  have hq : q ∈ scope correct sh fs ⟨[p], []⟩ := by
    by_cases hheld : ∃ x ∈ scope correct sh fs ⟨[p], []⟩, inoAt fs.entries x = some m.ino
    · obtain ⟨x, hx, hxi⟩ := hheld
      rw [← eq_of_links_singleton hld hxi]
      exact hx
    · have hheld' : ∀ x ∈ scope correct sh fs ⟨[p], []⟩, inoAt fs.entries x ≠ some m.ino :=
        fun x hx h => hheld ⟨x, hx, h⟩
      obtain ⟨f, q', hf, hq'⟩ := hcomp m.ino q m' hm' hm'i hwq
      obtain ⟨n, hn, hni⟩ := hloc f m.ino q' hf hq'
      have : q' = q := eq_of_links_singleton hld (by rw [inoAt_of_find hn, hni])
      subst this
      exact scope_closed hsh hd hloc (mem_grow_loc hf hp hsp hheld' hq' hwq)
  have hc := rename_cand hk hp hq hsp hm' hm'i hdp (inoAt_of_find_none hsq)
    (fun x h => eq_of_links_singleton hlsh h) (fun x h => eq_of_links_singleton hld h)
  have := renamed_of_move (b := ⟨[p], []⟩) (mem_moves_of_vacant hc hsq) hsp hm'
  rw [← inodeKinds_spec hk hsp hm' hm'i.symm] at this
  exact ⟨_, this⟩

theorem table_sound_reported : TableSoundReported normalise := by
  intro sh fs b hsh hd hloc hrep p
  obtain ⟨_, hst, hsw⟩ := shadowWF_parts hsh
  obtain ⟨_, hdt, _, hdne⟩ := diskWF_parts hd
  have hsne : ∀ e ∈ sh, e.1 ≠ [] := fun e he => wanted_ne_nil (hsw e he)
  rw [find_normalise_shadow]
  split <;> rename_i hp
  · rw [find_view_wanted (scope_wanted hp)]
  · refine Classical.byContradiction (fun hne => hp ?_)
    have hwp := wanted_of_diff hsh hne
    have hkey : p ∈ keys sh ∨ p ∈ keys fs.entries := by
      cases hs : find sh p with
      | some m => exact Or.inl (mem_keys.2 ⟨m, find_some_mem hs⟩)
      | none =>
        rw [hs, find_view_wanted hwp] at hne
        cases hdp : find fs.entries p with
        | none => rw [hdp] at hne; exact absurd rfl hne
        | some m => exact Or.inr (mem_keys.2 ⟨m, find_some_mem hdp⟩)
    simp only [reported, List.all_eq_true] at hrep
    have h := hrep p (mem_diffPaths hne)
    simp only [Bool.or_eq_true, List.contains_iff_mem, List.any_eq_true, Bool.and_eq_true] at h
    rcases h with (h | ⟨a, ha, hwa, hsu⟩) | ⟨t, ht, hwt, hm⟩
    · exact touched_mem_scope h hwp
    · simp only [strictUnder, Bool.and_eq_true] at hsu
      exact walked_mem_scope ha hwa hsu.2 hwp hkey.symm
    · have htS := touched_mem_scope (sh := sh) (fs := fs) ht hwt
      apply scope_closed hsh hd hloc
      cases hs : find sh p with
      | none => rw [hs] at hm; cases hm
      | some m =>
        rw [hs] at hm
        simp only [Bool.or_eq_true, beq_iff_eq] at hm
        rcases hm with hi | hi
        · obtain ⟨mt, hmt, hti⟩ := inoAt_eq_some.1 hi
          exact mem_grow_sib htS (Or.inl hmt) (find_some_mem hs) hti.symm hwp
        · obtain ⟨mt, hmt, hti⟩ := inoAt_eq_some.1 hi
          exact mem_grow_sib htS (Or.inr hmt) (find_some_mem hs) hti.symm hwp

theorem normalise_shadow (sh : Table) (fs : Fs) (b : Batch) :
    (normalise sh fs b).shadow =
      sh.filter (fun e => !(scope correct sh fs b).contains e.1) ++
        (scope correct sh fs b).filterMap (fun p => (find fs.entries p).map (fun m => (p, m))) := by
  simp only [normalise, normaliseWith, keepVanished_correct, List.append_nil]

theorem restrict_keys_sublist (d : Table) (s : List Path) :
    List.Sublist ((s.filterMap (fun p => (find d p).map (fun m => (p, m)))).map (·.1)) s := by
  induction s with
  | nil => simp
  | cons q qs ih =>
    rw [List.filterMap_cons]
    cases find d q with
    | none => exact ih.cons q
    | some m => exact ih.cons_cons q

theorem shadow_stays_well_formed : ShadowStaysWellFormed normalise := by
  intro sh fs b hsh hd hloc
  obtain ⟨hshk, hst, hsw⟩ := shadowWF_parts hsh
  obtain ⟨_, hdt, _, hdne⟩ := diskWF_parts hd
  have hsne : ∀ e ∈ sh, e.1 ≠ [] := fun e he => wanted_ne_nil (hsw e he)
  have hcl := scope_closed (b := b) hsh hd hloc
  have hmem : ∀ e ∈ (normalise sh fs b).shadow,
      (e.1 ∉ scope correct sh fs b ∧ e ∈ sh) ∨
        (e.1 ∈ scope correct sh fs b ∧ find fs.entries e.1 = some e.2) := by
    intro e he
    rw [normalise_shadow, List.mem_append] at he
    rcases he with he | he
    · rw [List.mem_filter] at he
      refine Or.inl ⟨?_, he.1⟩
      simpa [List.contains_iff_mem] using he.2
    · obtain ⟨q, hq, hqe⟩ := List.mem_filterMap.1 he
      cases hdq : find fs.entries q with
      | none => rw [hdq] at hqe; cases hqe
      | some m =>
        rw [hdq] at hqe
        cases hqe
        exact Or.inr ⟨hq, hdq⟩
  have hw : ∀ e ∈ (normalise sh fs b).shadow, wanted e.1 = true := by
    intro e he
    rcases hmem e he with ⟨_, h⟩ | ⟨h, _⟩
    · exact hsw e h
    · exact scope_wanted h
  simp only [shadowWF, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨nodupKeys_iff.2 ?_, ?_⟩, hw⟩
  · rw [normalise_shadow]
    simp only [keys, List.map_append]
    rw [List.nodup_append]
    refine ⟨hshk.sublist (List.Sublist.map _ List.filter_sublist),
      scope_nodup.sublist (restrict_keys_sublist _ _), ?_⟩
    intro x hx y hy hxy
    subst hxy
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    rw [List.mem_filter] at he
    have hns : e.1 ∉ scope correct sh fs b := by simpa [List.contains_iff_mem] using he.2
    exact hns ((restrict_keys_sublist _ _).subset hy)
  · unfold treeClosed
    rw [List.all_eq_true]
    rintro ⟨x, m⟩ he
    simp only [Bool.or_eq_true, beq_iff_eq]
    by_cases hl : x.length = 1
    · exact Or.inl hl
    · right
      have hxne : x ≠ [] := wanted_ne_nil (hw _ he)
      have h2 : 2 ≤ x.length := by
        have := List.length_pos_iff.2 hxne
        omega
      have hanc := dropLast_mem_properAncestors h2
      have hwq : wanted x.dropLast = true := by
        rw [List.dropLast_eq_take]
        exact wanted_take (hw _ he) (by omega)
      rw [find_normalise_shadow]
      rcases hmem _ he with ⟨hxS, hxsh⟩ | ⟨hxS, hdx⟩
      · obtain ⟨o, ho, hodir⟩ := ancestor_mem_keys hst hsne (mem_keys.2 ⟨m, hxsh⟩) hanc
        split <;> rename_i hqS
        · cases hdq : find fs.entries x.dropLast with
          | none =>
            exfalso
            apply hxS
            apply hcl
            exact mem_grow_dir hqS (by simp [sameObject, ho, hdq]) (by simp [isKind, ho, hodir])
              (mem_keys.2 ⟨m, hxsh⟩) (strictUnder_dropLast h2) (hw _ he)
          | some n =>
            by_cases hsame : o.ino = n.ino ∧ o.kind = n.kind
            · simp [isKind, ← hsame.2, hodir]
            · exfalso
              apply hxS
              apply hcl
              have hso : sameObject correct (find sh x.dropLast) (find fs.entries x.dropLast) = false := by
                rw [ho, hdq]
                cases h : sameMeta correct o n
                · simp [sameObject, h]
                · exact absurd (sameMeta_iff.1 h) hsame
              exact mem_grow_dir hqS hso (by simp [isKind, ho, hodir])
                (mem_keys.2 ⟨m, hxsh⟩) (strictUnder_dropLast h2) (hw _ he)
        · simp [isKind, ho, hodir]
      · have hqS : x.dropLast ∈ scope correct sh fs b := hcl (mem_grow_anc hxS hanc hwq)
        rw [ite_eq_left hqS]
        obtain ⟨n, hn, hndir⟩ := ancestor_mem_keys hdt hdne (mem_keys.2 ⟨m, find_some_mem hdx⟩) hanc
        simp [isKind, hn, hndir]

theorem rename_target_vacated : RenameTargetVacated normalise := by
  intro sh fs b p q k c _ _ _ h
  obtain ⟨hm, o, n, _, hn, _⟩ := renamed_mem_events h
  refine ⟨?_, ?_⟩
  · rcases moves_closed hm with h1 | ⟨⟨a, r⟩, hor, har⟩
    · exact Or.inl h1
    · simp only at har
      subst har
      obtain ⟨i, hc⟩ := cand_spec (mem_moves_cand hor)
      obtain ⟨o', ho', _⟩ := inoAt_eq_some.1 hc.psh
      obtain ⟨n', hn', _⟩ := inoAt_eq_some.1 hc.qd
      exact Or.inr ⟨r, _, _, renamed_of_move hor ho' hn'⟩
  · intro k' hrem
    obtain ⟨_, hpe⟩ := F_rem (sel_mem (r := (q, k')) hrem rfl)
    obtain ⟨_, _, hnq, _⟩ := pe_removed_spec hpe
    rw [hnq] at hn
    cases hn

theorem walk_collapse (sh : Table) (fs : Fs) (b : Batch) :
    normaliseWith { walkEvery := true } sh fs b = normalise sh fs b := by
  have hs : seeds { walkEvery := true } sh fs b = seeds correct sh fs b := by
    unfold seeds
    rw [seeded_walkEvery]
  unfold normalise normaliseWith scope
  rw [hs]
  rfl

theorem strictUnder_of_prefix {r x : Path} (h : r.isPrefixOf x = true) (hne : x ≠ r) :
    strictUnder r x = true := by
  have hp := List.isPrefixOf_iff_prefix.1 h
  simp only [strictUnder, h, Bool.and_true, decide_eq_true_eq]
  rcases Nat.lt_or_ge r.length x.length with hl | hl
  · exact hl
  · exact absurd (hp.eq_of_length (Nat.le_antisymm hp.length_le hl)).symm hne

theorem settled_under {sh : Table} {fs : Fs} {b : Batch} {r x : Path} (hsh : shadowWF sh = true)
    (hd : diskWF fs.entries = true) (hloc : LocateSound fs) (hr : r ∈ scope correct sh fs b)
    (hso : sameObject correct (find sh r) (find fs.entries r) = false)
    (hpre : r.isPrefixOf x = true) (hwx : wanted x = true) :
    x ∈ scope correct sh fs b ∨ (find sh x = none ∧ find fs.entries x = none) := by
  by_cases hxr : x = r
  · subst hxr
    exact Or.inl hr
  obtain ⟨_, hst, hsw⟩ := shadowWF_parts hsh
  obtain ⟨_, hdt, _, hdne⟩ := diskWF_parts hd
  have hsu := strictUnder_of_prefix hpre hxr
  have hanc := properAncestor_of_strictUnder (wanted_ne_nil (scope_wanted hr)) hsu
  cases hs : find sh x with
  | some ms =>
    have hkx : x ∈ keys sh := mem_keys.2 ⟨ms, find_some_mem hs⟩
    obtain ⟨md, hmd, hdir⟩ :=
      ancestor_mem_keys hst (fun e he => wanted_ne_nil (hsw e he)) hkx hanc
    exact Or.inl (scope_closed hsh hd hloc
      (mem_grow_dir hr hso (by simp [isKind, hmd, hdir]) hkx hsu hwx))
  | none =>
    cases hdx : find fs.entries x with
    | some mx =>
      have hkx : x ∈ keys fs.entries := mem_keys.2 ⟨mx, find_some_mem hdx⟩
      obtain ⟨md, hmd, hdir⟩ := ancestor_mem_keys hdt hdne hkx hanc
      exact Or.inl (scope_closed hsh hd hloc
        (mem_grow_dir_disk hr hso (by simp [isKind, hmd, hdir]) hkx hsu hwx))
    | none => exact Or.inr ⟨rfl, rfl⟩

theorem moved_tree_settled : MovedTreeSettled normalise := by
  intro sh fs b p q m x hsh hd hloc hcq hwp hwq hpq hsp hiq hip hls hpre hwx
  obtain ⟨mq, hmq, hmqi⟩ := inoAt_eq_some.1 hiq
  have hq := covered_mem_scope hsh hd hloc hcq hwq (d_key hmq)
  have hp := scope_closed hsh hd hloc (mem_grow_sib hq (Or.inr hmq) (find_some_mem hsp) hmqi.symm hwp)
  have hsop : sameObject correct (find sh p) (find fs.entries p) = false := by
    rw [hsp]
    cases hdp : find fs.entries p with
    | none => rfl
    | some y =>
      apply sameObject_false_of_ino
      intro h
      exact hip (by rw [inoAt_of_find hdp, ← h])
  have hsoq : sameObject correct (find sh q) (find fs.entries q) = false := by
    rw [hmq]
    cases hsq : find sh q with
    | none => rfl
    | some o =>
      apply sameObject_false_of_ino
      intro h
      exact hpq (eq_of_links_singleton hls (by rw [inoAt_of_find hsq, h, hmqi])).symm
  rw [find_normalise_shadow, find_view_wanted hwx]
  split <;> rename_i hx
  · rfl
  · have hs : x ∈ scope correct sh fs b ∨ (find sh x = none ∧ find fs.entries x = none) := by
      rcases hpre with h | h
      · exact settled_under hsh hd hloc hp hsop h hwx
      · exact settled_under hsh hd hloc hq hsoq h hwx
    rcases hs with h | ⟨h1, h2⟩
    · exact absurd h hx
    · rw [h1, h2]

theorem destination_first_move : DestinationFirstMove normalise := by
  intro sh fs b p q m hsh hd hloc hk hq hwp hwq hpq hsp hiq hip hls hld
  obtain ⟨mq, hmq, hmqi⟩ := inoAt_eq_some.1 hiq
  have hcq : Covered fs b q := Or.inl hq
  refine ⟨fun hsq => rename_emitted sh fs b p q m mq hsh hd hloc hk hcq hwp hwq hpq hsp hmq hmqi hip
      hls hld hsq, ?_,
    fun x hx hwx => moved_tree_settled sh fs b p q m x hsh hd hloc hcq hwp hwq hpq hsp hiq hip hls hx hwx⟩
  intro s n _ hwps hsps hlsn hldn hsqs
  have hwqs : wanted (q ++ s) = true := by
    obtain ⟨_, hgq⟩ := wanted_iff.1 hwq
    obtain ⟨_, hgps⟩ := wanted_iff.1 hwps
    refine wanted_iff.2 ⟨by simp [wanted_ne_nil hwq], fun h => ?_⟩
    rcases List.mem_append.1 h with h | h
    · exact hgq h
    · exact hgps (List.mem_append_right p h)
  have hne : p ++ s ≠ q ++ s := fun h => hpq (List.append_cancel_right h)
  obtain ⟨mn, hmn, hmni⟩ :=
    inoAt_eq_some.1 (mem_links (x := q ++ s) (diskWF_parts hd).1 (by rw [hldn]; simp))
  have hcov : Covered fs b (q ++ s) :=
    Or.inr (Or.inr (Or.inl ⟨q, hq, hwq, List.isPrefixOf_iff_prefix.2 (List.prefix_append q s)⟩))
  obtain ⟨c, hc⟩ := rename_emitted sh fs b (p ++ s) (q ++ s) n mn hsh hd hloc hk hcov hwps hwqs hne
    hsps hmn hmni (fun h => hne (eq_of_links_singleton hldn h)) hlsn hldn hsqs
  obtain ⟨hpre, _, _⟩ := net_effect sh fs b (p ++ s) hsh hd hloc
  obtain ⟨_, hpost', _⟩ := net_effect sh fs b (q ++ s) hsh hd hloc
  refine ⟨⟨c, hc⟩, fun k hr => ?_, fun k hcr => ?_⟩
  · have := eq_of_mem_le_one (List.mem_filter.2 ⟨hc, by simp [preSubject]⟩)
      (List.mem_filter.2 ⟨hr, by simp [preSubject]⟩) hpre
    cases this
  · have := eq_of_mem_le_one (List.mem_filter.2 ⟨hc, by simp [postSubject]⟩)
      (List.mem_filter.2 ⟨hcr, by simp [postSubject]⟩) hpost'
    cases this

theorem foldedUnder_of_respelled {fs : Fs} {r x y : Path} (hp : r.isPrefixOf x = true)
    (hf : y.map fs.fold = x.map fs.fold) : foldedUnder fs r y = true := by
  have h := foldedUnder_of_prefix (fs := fs) hp
  unfold foldedUnder at *
  rw [hf]
  exact h

theorem spellings_settled : SpellingsSettled normalise := by
  intro sh fs b x y hsh hd hloc hc hwx hwy hf
  have hy : (y ∈ keys fs.entries ∨ y ∈ keys sh) → y ∈ scope correct sh fs b := by
    intro hk
    rcases hc with h | ⟨r, hr, hp⟩ | ⟨t, ht, hwt, hp⟩ | ⟨t, ht, hwt, htf, _⟩
    · by_cases hyx : y = x
      · subst hyx
        exact touched_mem_scope h hwx
      · exact scope_closed hsh hd hloc (mem_grow_spell (touched_mem_scope h hwx) hk hyx hf hwy)
    · exact rescan_fold_mem_scope hr (foldedUnder_of_respelled hp hf) hwy hk
    · exact walked_fold_mem_scope ht hwt (foldedUnder_of_respelled hp hf) hwy hk
    · by_cases hyt : y = t
      · subst hyt
        exact touched_mem_scope ht hwt
      · exact scope_closed hsh hd hloc
          (mem_grow_spell (touched_mem_scope ht hwt) hk hyt (hf.trans htf.symm) hwy)
  rw [find_normalise_shadow, find_view_wanted hwy]
  split <;> rename_i hs
  · rfl
  · cases hsy : find sh y with
    | some m => exact absurd (hy (sh_key hsy)) hs
    | none =>
      cases hdy : find fs.entries y with
      | none => rfl
      | some m => exact absurd (hy (d_key hdy)) hs

theorem key_normalise {sh : Table} {fs : Fs} {b : Batch} {x : Path}
    (h : x ∈ keys (normalise sh fs b).shadow) :
    (x ∈ scope correct sh fs b ∧ x ∈ keys fs.entries) ∨ (x ∉ scope correct sh fs b ∧ x ∈ keys sh) := by
  rw [← find_isSome_iff, find_normalise_shadow] at h
  by_cases hx : x ∈ scope correct sh fs b
  · rw [ite_eq_left hx, find_isSome_iff] at h
    exact Or.inl ⟨hx, h⟩
  · rw [ite_eq_right hx, find_isSome_iff] at h
    exact Or.inr ⟨hx, h⟩

theorem spellings_unique : SpellingsUnique normalise := by
  intro sh fs b hsh hd hloc hus hud x y hx hy hf
  have cross : ∀ p q, p ∈ scope correct sh fs b → q ∉ scope correct sh fs b → q ∈ keys sh →
      p.map fs.fold = q.map fs.fold → False := by
    intro p q hp hq hk hpq
    by_cases hqp : q = p
    · subst hqp
      exact hq hp
    · obtain ⟨m, hm⟩ := mem_keys.1 hk
      exact hq (scope_closed hsh hd hloc
        (mem_grow_spell hp (Or.inr hk) hqp hpq.symm ((shadowWF_parts hsh).2.2 _ hm)))
  rcases key_normalise hx with ⟨hxs, hxk⟩ | ⟨hxs, hxk⟩ <;>
    rcases key_normalise hy with ⟨hys, hyk⟩ | ⟨hys, hyk⟩
  · exact hud x y hxk hyk hf
  · exact (cross x y hxs hys hyk hf).elim
  · exact (cross y x hys hxs hxk hf.symm).elim
  · exact hus x y hxk hyk hf

end StrataWatch
