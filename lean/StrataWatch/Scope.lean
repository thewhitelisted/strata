import StrataWatch.Lemmas

namespace StrataWatch

theorem fixpoint_inv (f : List Path → List Path) (P : List Path → Prop)
    (hP : ∀ s, P s → P (f s)) : ∀ n s, P s → P (fixpoint f n s)
  | 0, _, h => h
  | n + 1, s, h => by
    unfold fixpoint
    dsimp only
    split
    · exact h
    · exact fixpoint_inv f P hP n _ (hP s h)

theorem subset_of_nodup_length {s t : List Path} (hs : s.Nodup) (hst : s ⊆ t)
    (_ht : t.Nodup) (hlen : t.length ≤ s.length) : t ⊆ s := by
  intro y hy
  by_cases hn : y ∈ s
  · exact hn
  · have hnd : (y :: s).Nodup := List.nodup_cons.2 ⟨hn, hs⟩
    have h2 := List.Nodup.length_le_of_subset hnd (by
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hy
      · exact hst hz)
    simp at h2
    omega

theorem fixpoint_closed (f : List Path → List Path) (Q : List Path → Prop) (B : Nat)
    (hQ : ∀ s, Q s → Q (f s)) (hsub : ∀ s, Q s → s ⊆ f s) (hnd : ∀ s, Q s → s.Nodup)
    (hB : ∀ s, Q s → s.length ≤ B) :
    ∀ n s, Q s → B < n + s.length → f (fixpoint f n s) ⊆ fixpoint f n s
  | 0, s, h, hb => absurd (hB s h) (by omega)
  | n + 1, s, h, hb => by
    unfold fixpoint
    dsimp only
    split <;> rename_i heq
    · simp only [beq_iff_eq] at heq
      exact subset_of_nodup_length (hnd s h) (hsub s h) (hnd _ (hQ s h)) (by omega)
    · have hl := List.Nodup.length_le_of_subset (hnd s h) (hsub s h)
      simp only [beq_iff_eq] at heq
      exact fixpoint_closed f Q B hQ hsub hnd hB n (f s) (hQ s h) (by omega)

theorem mem_properAncestors {x y : Path} :
    x ∈ properAncestors y ↔ ∃ k, 0 < k ∧ k < y.length ∧ x = y.take k := by
  unfold properAncestors
  simp only [List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨k, hk, hx⟩
    split at hx
    · cases hx
    · rename_i hk0
      cases hx
      exact ⟨k, by omega, hk, rfl⟩
  · rintro ⟨k, hk0, hk, rfl⟩
    exact ⟨k, hk, by simp [show k ≠ 0 by omega]⟩

theorem properAncestors_trans {x y z : Path} (hx : x ∈ properAncestors y)
    (hy : y ∈ properAncestors z) : x ∈ properAncestors z := by
  rw [mem_properAncestors] at *
  obtain ⟨j, hj0, hj, rfl⟩ := hx
  obtain ⟨k, hk0, hk, rfl⟩ := hy
  simp only [List.length_take] at hj
  refine ⟨j, hj0, by omega, ?_⟩
  rw [List.take_take]
  congr 1
  omega

theorem isKind_dir {t : Table} {p : Path} (h : isKind .dir (find t p) = true) :
    ∃ m, find t p = some m ∧ m.kind = .dir := by
  unfold isKind at h
  split at h
  · rename_i x hx
    exact ⟨x, hx, by simpa using h⟩
  · cases h

theorem treeClosed_take {t : Table} (ht : treeClosed t = true) (_hne : ∀ e ∈ t, e.1 ≠ []) :
    ∀ n (y : Path) (m : Meta), y.length = n → (y, m) ∈ t → ∀ k, 0 < k → k < y.length →
      ∃ m', find t (y.take k) = some m' ∧ m'.kind = .dir := by
  intro n
  induction n with
  | zero => intro y m hy _ k hk0 hk; omega
  | succ n ih =>
    intro y m hy hm k hk0 hk
    unfold treeClosed at ht
    rw [List.all_eq_true] at ht
    have h1 := ht _ hm
    simp only [Bool.or_eq_true, beq_iff_eq] at h1
    rcases h1 with h1 | h1
    · omega
    · obtain ⟨m', hm', hdir⟩ := isKind_dir h1
      have hdl : y.dropLast = y.take (y.length - 1) := List.dropLast_eq_take
      by_cases hkl : k = y.length - 1
      · subst hkl
        rw [← hdl]
        exact ⟨m', hm', hdir⟩
      · have hmem := find_some_mem hm'
        have hlen : y.dropLast.length = n := by simp; omega
        have := ih y.dropLast m' hlen hmem k hk0 (by simp; omega)
        rw [hdl, List.take_take] at this
        rw [show min k (y.length - 1) = k by omega] at this
        exact this

theorem ancestor_mem_keys {t : Table} (ht : treeClosed t = true) (hne : ∀ e ∈ t, e.1 ≠ [])
    {x y : Path} (hy : y ∈ keys t) (hx : x ∈ properAncestors y) :
    ∃ m', find t x = some m' ∧ m'.kind = .dir := by
  obtain ⟨m, hm⟩ := mem_keys.1 hy
  obtain ⟨k, hk0, hk, rfl⟩ := mem_properAncestors.1 hx
  exact treeClosed_take ht hne _ y m rfl hm k hk0 hk

theorem foldedUnder_of_prefix {fs : Fs} {r x : Path} (h : r.isPrefixOf x = true) :
    foldedUnder fs r x = true := by
  unfold foldedUnder
  rw [List.isPrefixOf_iff_prefix] at *
  exact h.map fs.fold

theorem foldedUnder_mono {fs : Fs} {a t x : Path} (ha : a.isPrefixOf t = true)
    (ht : foldedUnder fs t x = true) : foldedUnder fs a x = true := by
  have hat := foldedUnder_of_prefix (fs := fs) ha
  unfold foldedUnder at *
  rw [List.isPrefixOf_iff_prefix] at *
  exact hat.trans ht

theorem mem_under {sh : Table} {fs : Fs} {r x : Path} :
    x ∈ under sh fs r ↔ (x ∈ keys fs.entries ∨ x ∈ keys sh) ∧ foldedUnder fs r x = true := by
  simp only [under, List.mem_filter, List.mem_append]

theorem walk_prefix_aux (b : Batch) (P : Path → Bool)
    (hP : ∀ a t, a.isPrefixOf t = true → P t = true → P a = true) (t : Path) (ht : t ∈ b.touched)
    (hw : wanted t = true) (hx : P t = true) : ∃ m ∈ maximalTouched b, P m = true := by
  by_cases hm : b.touched.any (fun a => wanted a && strictUnder a t) = true
  · obtain ⟨a, ha, hwa⟩ := List.any_eq_true.1 hm
    simp only [Bool.and_eq_true, strictUnder, decide_eq_true_eq] at hwa
    have hxa : P a = true := hP a t hwa.2.2 hx
    have : a.length < t.length := hwa.2.1
    exact walk_prefix_aux b P hP a ha hwa.1 hxa
  · refine ⟨t, ?_, hx⟩
    simp only [maximalTouched, List.mem_filter, ht, hw, true_and]
    simpa using hm
termination_by t.length

theorem walk_prefix {b : Batch} {fs : Fs} {x : Path} :
    (∃ t ∈ b.touched, wanted t = true ∧ foldedUnder fs t x = true) ↔
      ∃ m ∈ maximalTouched b, foldedUnder fs m x = true := by
  constructor
  · rintro ⟨t, ht, hw, hx⟩
    exact walk_prefix_aux b (fun t => foldedUnder fs t x) (fun _ _ ha ht => foldedUnder_mono ha ht)
      t ht hw hx
  · rintro ⟨m, hm, hx⟩
    simp only [maximalTouched, List.mem_filter] at hm
    exact ⟨m, hm.1.1, hm.1.2, hx⟩

theorem seeded_walkEvery (sh : Table) (fs : Fs) (b : Batch) :
    seeded { walkEvery := true } sh fs b = seeded correct sh fs b := by
  funext x
  have h : (b.touched.filter wanted).any (fun t => foldedUnder fs t x) =
      (maximalTouched b).any (fun t => foldedUnder fs t x) := by
    apply Bool.eq_iff_iff.2
    simp only [List.any_eq_true, List.mem_filter]
    constructor
    · rintro ⟨t, ⟨ht, hw⟩, hx⟩
      exact walk_prefix.1 ⟨t, ht, hw, hx⟩
    · intro hm
      obtain ⟨t, ht, hw, hx⟩ := walk_prefix.2 hm
      exact ⟨t, ⟨ht, hw⟩, hx⟩
  simp only [seeded, walkRoots, walkUnder, correct, ite_true, h]
  rfl

theorem mem_seeds {sh : Table} {fs : Fs} {b : Batch} {x : Path} :
    x ∈ seeds correct sh fs b ↔ wanted x = true ∧
      (x ∈ b.touched ∨ x ∈ b.rescan ∨ (∃ r ∈ b.rescan, x ∈ under sh fs r) ∨
        ∃ t ∈ b.touched, wanted t = true ∧ x ∈ under sh fs t) := by
  have hwr : walkRoots correct b = maximalTouched b := rfl
  have hwu : walkUnder correct fs = foldedUnder fs := rfl
  simp only [seeds, mem_dedup, List.mem_filter, seeded, hwr, hwu, Bool.and_eq_true, Bool.or_eq_true,
    List.contains_iff_mem, List.any_eq_true, List.mem_append, mem_under]
  have hr : correct.rescanSeeds = true := rfl
  have hw : correct.walkTouched = true := rfl
  rw [hr, hw]
  simp only [true_and]
  constructor
  · rintro ⟨_, hwx, h⟩
    refine ⟨hwx, ?_⟩
    rcases h with (h | h) | ⟨hk, ⟨r, hr, hp⟩ | hm⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨r, hr, hk, hp⟩))
    · obtain ⟨t, ht, hwt, hp⟩ := walk_prefix.2 hm
      exact Or.inr (Or.inr (Or.inr ⟨t, ht, hwt, hk, hp⟩))
  · rintro ⟨hwx, h | h | ⟨r, hr, hk, hp⟩ | ⟨t, ht, hwt, hk, hp⟩⟩
    · exact ⟨Or.inl (Or.inl (Or.inl h)), hwx, Or.inl (Or.inl h)⟩
    · exact ⟨Or.inl (Or.inl (Or.inr h)), hwx, Or.inl (Or.inr h)⟩
    · refine ⟨?_, hwx, Or.inr ⟨hk, Or.inl ⟨r, hr, hp⟩⟩⟩
      rcases hk with hk | hk
      · exact Or.inl (Or.inr hk)
      · exact Or.inr hk
    · refine ⟨?_, hwx, Or.inr ⟨hk, Or.inr (walk_prefix.1 ⟨t, ht, hwt, hp⟩)⟩⟩
      rcases hk with hk | hk
      · exact Or.inl (Or.inr hk)
      · exact Or.inr hk

theorem grow_eq (sh : Table) (fs : Fs) (s : List Path) :
    grow correct sh fs s = dedup ((s ++ s.flatMap properAncestors ++
      s.flatMap (fun p =>
        if sameObject correct (find sh p) (find fs.entries p) then []
        else
          (if isKind .dir (find fs.entries p) then (keys fs.entries).filter (strictUnder p) else []) ++
          (if isKind .dir (find sh p) then (keys sh).filter (strictUnder p) else [])) ++
      (match fs.locate with
        | none => []
        | some f => s.filterMap (fun p =>
          match find sh p with
          | some m => if s.any (fun q => inoAt fs.entries q == some m.ino) then none else f m.ino
          | none => none)) ++
      s.flatMap (fun p =>
        ([find sh p, find fs.entries p].filterMap id).flatMap (fun m =>
          keys (sh.filter (fun e => e.2.ino == m.ino)))) ++
      s.flatMap (fun p =>
        (keys fs.entries ++ keys sh).filter (fun q => q != p && q.map fs.fold == p.map fs.fold))).filter
          wanted) := by
  simp only [grow, correct]
  rfl

theorem grow_props {sh : Table} {fs : Fs} {s : List Path} :
    (grow correct sh fs s).Nodup ∧ (∀ x ∈ grow correct sh fs s, wanted x = true) ∧
      ((∀ x ∈ s, wanted x = true) → s ⊆ grow correct sh fs s) := by
  rw [grow_eq]
  refine ⟨nodup_dedup _, fun x hx => (List.mem_filter.1 (mem_dedup.1 hx)).2, fun hw x hx => ?_⟩
  rw [mem_dedup, List.mem_filter]
  exact ⟨by simp [hx], hw x hx⟩

theorem mem_grow_dir {sh : Table} {fs : Fs} {s : List Path} {p x : Path} (hp : p ∈ s)
    (hs : sameObject correct (find sh p) (find fs.entries p) = false)
    (hdir : isKind .dir (find sh p) = true) (hx : x ∈ keys sh) (hu : strictUnder p x = true)
    (hw : wanted x = true) : x ∈ grow correct sh fs s := by
  rw [grow_eq, mem_dedup, List.mem_filter]
  refine ⟨?_, hw⟩
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_flatMap.2 ⟨p, hp, by simp [hs, hdir, hx, hu]⟩

theorem mem_grow_dir_disk {sh : Table} {fs : Fs} {s : List Path} {p x : Path} (hp : p ∈ s)
    (hs : sameObject correct (find sh p) (find fs.entries p) = false)
    (hdir : isKind .dir (find fs.entries p) = true) (hx : x ∈ keys fs.entries)
    (hu : strictUnder p x = true) (hw : wanted x = true) : x ∈ grow correct sh fs s := by
  rw [grow_eq, mem_dedup, List.mem_filter]
  refine ⟨?_, hw⟩
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_flatMap.2 ⟨p, hp, by simp [hs, hdir, hx, hu]⟩

theorem mem_grow_loc {sh : Table} {fs : Fs} {s : List Path} {p x : Path} {m : Meta}
    {f : Nat → Option Path} (hf : fs.locate = some f) (hp : p ∈ s) (hm : find sh p = some m)
    (hheld : ∀ q ∈ s, inoAt fs.entries q ≠ some m.ino) (hx : f m.ino = some x)
    (hw : wanted x = true) : x ∈ grow correct sh fs s := by
  rw [grow_eq, mem_dedup, List.mem_filter]
  refine ⟨?_, hw⟩
  have : s.any (fun q => inoAt fs.entries q == some m.ino) = false := by
    simp only [List.any_eq_false, beq_iff_eq]
    exact hheld
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  rw [hf]
  exact List.mem_filterMap.2 ⟨p, hp, by simp [hm, this, hx]⟩

theorem grow_cases {sh : Table} {fs : Fs} {s : List Path} {x : Path}
    (hx : x ∈ grow correct sh fs s) :
    x ∈ s ∨ (∃ y ∈ s, x ∈ properAncestors y) ∨ x ∈ keys fs.entries ∨ x ∈ keys sh ∨
      ∃ f i, fs.locate = some f ∧ f i = some x := by
  rw [grow_eq, mem_dedup, List.mem_filter] at hx
  have hx := hx.1
  simp only [List.mem_append, List.mem_flatMap] at hx
  rcases hx with (((((h | h) | h) | h) | h) | h)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · obtain ⟨p, _, hp⟩ := h
    split at hp
    · simp at hp
    · simp only [List.mem_append] at hp
      rcases hp with hp | hp
      · split at hp
        · exact Or.inr (Or.inr (Or.inl (List.mem_filter.1 hp).1))
        · simp at hp
      · split at hp
        · exact Or.inr (Or.inr (Or.inr (Or.inl (List.mem_filter.1 hp).1)))
        · simp at hp
  · split at h
    · simp at h
    · rename_i f hf
      simp only [List.mem_filterMap] at h
      obtain ⟨p, _, hp⟩ := h
      split at hp
      · rename_i m _
        split at hp
        · cases hp
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨f, m.ino, hf, hp⟩)))
      · cases hp
  · obtain ⟨p, _, hp⟩ := h
    obtain ⟨m, _, hm⟩ := hp
    exact Or.inr (Or.inr (Or.inr (Or.inl (List.map_subset _ (List.filter_sublist).subset hm))))
  · obtain ⟨p, _, hp⟩ := h
    rcases List.mem_append.1 (List.mem_filter.1 hp).1 with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))

theorem seeds_props {sh : Table} {fs : Fs} {b : Batch} :
    (seeds correct sh fs b).Nodup ∧ ∀ x ∈ seeds correct sh fs b, wanted x = true := by
  refine ⟨nodup_dedup _, fun x hx => (mem_seeds.1 hx).1⟩

theorem scope_props (sh : Table) (fs : Fs) (b : Batch) :
    (scope correct sh fs b).Nodup ∧ (∀ x ∈ scope correct sh fs b, wanted x = true) ∧
      seeds correct sh fs b ⊆ scope correct sh fs b := by
  unfold scope
  simp only
  apply fixpoint_inv _ (fun s => s.Nodup ∧ (∀ x ∈ s, wanted x = true) ∧ seeds correct sh fs b ⊆ s)
  · rintro s ⟨h1, h2, h3⟩
    obtain ⟨g1, g2, g3⟩ := grow_props (sh := sh) (fs := fs) (s := s)
    exact ⟨g1, g2, fun x hx => g3 h2 (h3 hx)⟩
  · exact ⟨seeds_props.1, seeds_props.2, fun _ h => h⟩

theorem scope_nodup {sh : Table} {fs : Fs} {b : Batch} : (scope correct sh fs b).Nodup :=
  (scope_props sh fs b).1

theorem scope_wanted {sh : Table} {fs : Fs} {b : Batch} {x : Path}
    (h : x ∈ scope correct sh fs b) : wanted x = true :=
  (scope_props sh fs b).2.1 x h

theorem touched_mem_scope {sh : Table} {fs : Fs} {b : Batch} {x : Path} (ht : x ∈ b.touched)
    (hw : wanted x = true) : x ∈ scope correct sh fs b :=
  (scope_props sh fs b).2.2 (mem_seeds.2 ⟨hw, Or.inl ht⟩)

theorem rescan_fold_mem_scope {sh : Table} {fs : Fs} {b : Batch} {r x : Path} (hr : r ∈ b.rescan)
    (hp : foldedUnder fs r x = true) (hw : wanted x = true) (hk : x ∈ keys fs.entries ∨ x ∈ keys sh) :
    x ∈ scope correct sh fs b :=
  (scope_props sh fs b).2.2 (mem_seeds.2 ⟨hw, Or.inr (Or.inr (Or.inl ⟨r, hr, mem_under.2 ⟨hk, hp⟩⟩))⟩)

theorem walked_fold_mem_scope {sh : Table} {fs : Fs} {b : Batch} {t x : Path} (ht : t ∈ b.touched)
    (hwt : wanted t = true) (hp : foldedUnder fs t x = true) (hw : wanted x = true)
    (hk : x ∈ keys fs.entries ∨ x ∈ keys sh) : x ∈ scope correct sh fs b :=
  (scope_props sh fs b).2.2 (mem_seeds.2 ⟨hw, Or.inr (Or.inr (Or.inr ⟨t, ht, hwt, mem_under.2 ⟨hk, hp⟩⟩))⟩)

theorem rescan_mem_scope {sh : Table} {fs : Fs} {b : Batch} {r x : Path} (hr : r ∈ b.rescan)
    (hp : r.isPrefixOf x = true) (hw : wanted x = true) (hk : x ∈ keys fs.entries ∨ x ∈ keys sh) :
    x ∈ scope correct sh fs b :=
  rescan_fold_mem_scope hr (foldedUnder_of_prefix hp) hw hk

theorem walked_mem_scope {sh : Table} {fs : Fs} {b : Batch} {t x : Path} (ht : t ∈ b.touched)
    (hwt : wanted t = true) (hp : t.isPrefixOf x = true) (hw : wanted x = true)
    (hk : x ∈ keys fs.entries ∨ x ∈ keys sh) : x ∈ scope correct sh fs b :=
  walked_fold_mem_scope ht hwt (foldedUnder_of_prefix hp) hw hk

theorem diskWF_parts {t : Table} (h : diskWF t = true) :
    (keys t).Nodup ∧ treeClosed t = true ∧ linksShare t = true ∧ ∀ e ∈ t, e.1 ≠ [] := by
  simp only [diskWF, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨nodupKeys_iff.1 h1, h2, h3, fun e he => ?_⟩
  have := h4 e he
  simpa using this

theorem wanted_ne_nil {p : Path} (h : wanted p = true) : p ≠ [] := by
  intro hp
  subst hp
  simp [wanted] at h

theorem shadowWF_parts {t : Table} (h : shadowWF t = true) :
    (keys t).Nodup ∧ treeClosed t = true ∧ ∀ e ∈ t, wanted e.1 = true := by
  simp only [shadowWF, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  exact ⟨nodupKeys_iff.1 h1, h2, h3⟩

theorem located_mem_keys {fs : Fs} (hloc : LocateSound fs) {f : Nat → Option Path} {i : Nat}
    {x : Path} (hf : fs.locate = some f) (hx : f i = some x) : x ∈ keys fs.entries := by
  obtain ⟨m, hm, _⟩ := hloc f i x hf hx
  exact mem_keys.2 ⟨m, find_some_mem hm⟩

theorem scope_closed {sh : Table} {fs : Fs} {b : Batch} (hsh : shadowWF sh = true)
    (hd : diskWF fs.entries = true) (hloc : LocateSound fs) :
    grow correct sh fs (scope correct sh fs b) ⊆ scope correct sh fs b := by
  obtain ⟨_, hdt, _, hdne⟩ := diskWF_parts hd
  obtain ⟨_, hst, hsw⟩ := shadowWF_parts hsh
  have hsne : ∀ e ∈ sh, e.1 ≠ [] := fun e he => wanted_ne_nil (hsw e he)
  obtain ⟨s0, hs0⟩ : ∃ s0, s0 = seeds correct sh fs b := ⟨_, rfl⟩
  let U := s0 ++ s0.flatMap properAncestors ++ keys fs.entries ++ keys sh
  have hanc : ∀ y ∈ U, ∀ x ∈ properAncestors y, x ∈ U := by
    intro y hy x hx
    simp only [U, List.mem_append, List.mem_flatMap] at hy ⊢
    rcases hy with ((hy | ⟨z, hz, hy⟩) | hy) | hy
    · exact Or.inl (Or.inl (Or.inr ⟨y, hy, hx⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨z, hz, properAncestors_trans hx hy⟩))
    · obtain ⟨m, hm, _⟩ := ancestor_mem_keys hdt hdne hy hx
      exact Or.inl (Or.inr (mem_keys.2 ⟨m, find_some_mem hm⟩))
    · obtain ⟨m, hm, _⟩ := ancestor_mem_keys hst hsne hy hx
      exact Or.inr (mem_keys.2 ⟨m, find_some_mem hm⟩)
  let Q : List Path → Prop := fun s => s.Nodup ∧ (∀ x ∈ s, wanted x = true) ∧ s ⊆ U
  have hQ : ∀ s, Q s → Q (grow correct sh fs s) := by
    rintro s ⟨h1, h2, h3⟩
    obtain ⟨g1, g2, _⟩ := grow_props (sh := sh) (fs := fs) (s := s)
    refine ⟨g1, g2, fun x hx => ?_⟩
    rcases grow_cases hx with h | ⟨y, hy, hxy⟩ | h | h | ⟨f, i, hf, hfi⟩
    · exact h3 h
    · exact hanc y (h3 hy) x hxy
    · simp [U, h]
    · simp [U, h]
    · simp [U, located_mem_keys hloc hf hfi]
  have hsub : ∀ s, Q s → s ⊆ grow correct sh fs s := fun s h => (grow_props).2.2 h.2.1
  have hB : ∀ s, Q s → s.length ≤ U.length := fun s h => List.Nodup.length_le_of_subset h.1 h.2.2
  have hQ0 : Q s0 := ⟨hs0 ▸ seeds_props.1, hs0 ▸ seeds_props.2, fun x hx => by simp [U, hx]⟩
  unfold scope
  dsimp only
  rw [← hs0]
  apply fixpoint_closed _ Q U.length hQ hsub (fun s h => h.1) hB _ _ hQ0
  simp only [fuel, U, keys, List.length_append, List.length_map]
  omega

theorem isKind_some {t : Table} {p : Path} {k : Kind} (h : isKind k (find t p) = true) :
    ∃ m, find t p = some m ∧ m.kind = k := by
  unfold isKind at h
  split at h
  · rename_i x hx
    exact ⟨x, hx, by simpa using h⟩
  · cases h

theorem mem_grow_anc {sh : Table} {fs : Fs} {s : List Path} {x y : Path} (hy : y ∈ s)
    (hx : x ∈ properAncestors y) (hw : wanted x = true) : x ∈ grow correct sh fs s := by
  rw [grow_eq, mem_dedup, List.mem_filter]
  refine ⟨?_, hw⟩
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_flatMap.2 ⟨y, hy, hx⟩

theorem mem_grow_sib {sh : Table} {fs : Fs} {s : List Path} {p x : Path} {m m' : Meta}
    (hp : p ∈ s) (hm : find sh p = some m ∨ find fs.entries p = some m)
    (hx : (x, m') ∈ sh) (hi : m'.ino = m.ino) (hw : wanted x = true) :
    x ∈ grow correct sh fs s := by
  rw [grow_eq, mem_dedup, List.mem_filter]
  refine ⟨?_, hw⟩
  apply List.mem_append_left
  apply List.mem_append_right
  refine List.mem_flatMap.2 ⟨p, hp, List.mem_flatMap.2 ⟨m, ?_, ?_⟩⟩
  · rcases hm with hm | hm <;> simp [hm]
  · simp only [keys, List.mem_map, List.mem_filter, beq_iff_eq]
    exact ⟨(x, m'), ⟨hx, hi⟩, rfl⟩

theorem wanted_iff {p : Path} : wanted p = true ↔ p ≠ [] ∧ gitName ∉ p := by
  simp [wanted, ignored]

theorem wanted_take {p : Path} {k : Nat} (h : wanted p = true) (hk : 0 < k) :
    wanted (p.take k) = true := by
  rw [wanted_iff] at h ⊢
  refine ⟨?_, fun hg => h.2 (List.mem_of_mem_take hg)⟩
  intro he
  rw [List.take_eq_nil_iff] at he
  rcases he with he | he
  · omega
  · exact h.1 he

theorem dropLast_mem_properAncestors {x : Path} (h : 2 ≤ x.length) :
    x.dropLast ∈ properAncestors x :=
  mem_properAncestors.2 ⟨x.length - 1, by omega, by omega, List.dropLast_eq_take⟩

theorem properAncestor_of_strictUnder {a p : Path} (ha : a ≠ []) (h : strictUnder a p = true) :
    a ∈ properAncestors p := by
  simp only [strictUnder, Bool.and_eq_true, decide_eq_true_eq, List.isPrefixOf_iff_prefix] at h
  rw [mem_properAncestors]
  exact ⟨a.length, List.length_pos_iff.2 ha, h.1, List.prefix_iff_eq_take.1 h.2⟩

theorem strictUnder_dropLast {x : Path} (h : 2 ≤ x.length) : strictUnder x.dropLast x = true := by
  simp only [strictUnder, Bool.and_eq_true, decide_eq_true_eq, List.isPrefixOf_iff_prefix,
    List.length_dropLast]
  exact ⟨by omega, List.dropLast_prefix x⟩

theorem mem_grow_spell {sh : Table} {fs : Fs} {s : List Path} {p x : Path} (hp : p ∈ s)
    (hx : x ∈ keys fs.entries ∨ x ∈ keys sh) (hne : x ≠ p) (hf : x.map fs.fold = p.map fs.fold)
    (hw : wanted x = true) : x ∈ grow correct sh fs s := by
  rw [grow_eq, mem_dedup, List.mem_filter]
  refine ⟨?_, hw⟩
  apply List.mem_append_right
  exact List.mem_flatMap.2 ⟨p, hp, List.mem_filter.2 ⟨List.mem_append.2 hx, by simp [hne, hf]⟩⟩

end StrataWatch
