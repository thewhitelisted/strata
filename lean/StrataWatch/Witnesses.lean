import StrataWatch.Examples

namespace StrataWatch.Examples

theorem noLocate_sound (t : Table) : LocateSound (noLocate t) := by
  intro f i q h
  cases h

def renameLocate : Fs := ⟨renameDisk, some (fun i => if i = 10 then some [b] else none), id⟩

theorem renameLocate_sound : LocateSound renameLocate := by
  intro f i q hf hq
  cases hf
  by_cases hi : i = 10
  · subst hi
    simp at hq
    subst hq
    exact ⟨file 10 1 2, by decide, rfl⟩
  · simp [hi] at hq

theorem renameLocate_complete : LocateComplete renameLocate := by
  intro i q m hq hi _
  have hq' : find renameDisk q = some m := hq
  by_cases hb : q = [b]
  · subst hb
    have : m = file 10 1 2 := by
      have h2 : find renameDisk [b] = some (file 10 1 2) := by decide
      rw [h2] at hq'
      exact (Option.some.inj hq').symm
    subst this
    subst hi
    exact ⟨_, [b], rfl, rfl⟩
  · have : find renameDisk q = none := by
      simp [find, renameDisk]
      intro h
      exact absurd h.symm hb
    rw [this] at hq'
    cases hq'

theorem sat_table_sound_touched :
    shadowWF renameShadow ∧ diskWF renameDisk ∧ LocateSound (noLocate renameDisk) ∧
      touchedCovers renameShadow renameDisk (touched [[a], [b]]) :=
  ⟨by decide, by decide, noLocate_sound _, by decide⟩

theorem sat_table_sound_reported :
    shadowWF dirShadow ∧ diskWF dirDisk ∧ LocateSound (noLocate dirDisk) ∧
      reported dirShadow dirDisk (touched [[d], [e]]) ∧
      touchedCovers dirShadow dirDisk (touched [[d], [e]]) = false :=
  ⟨by decide, by decide, noLocate_sound _, by decide, by decide⟩

theorem sat_table_sound_reported_siblings :
    shadowWF siblingShadow ∧ diskWF siblingDisk ∧ reported siblingShadow siblingDisk (touched [[b]]) ∧
      touchedCovers siblingShadow siblingDisk (touched [[b]]) = false :=
  ⟨by decide, by decide, by decide, by decide⟩

theorem sat_shadow_stays_well_formed :
    shadowWF [] ∧ diskWF [([d], dir 20), ([d, a], file 10 1)] ∧
      LocateSound (noLocate [([d], dir 20), ([d, a], file 10 1)]) :=
  ⟨by decide, by decide, noLocate_sound _⟩

theorem sat_rescan_complete :
    shadowWF [] ∧ diskWF [([a], file 10 1)] ∧ LocateSound (noLocate [([a], file 10 1)]) ∧
      ([] : Path) ∈ (⟨[], [[]]⟩ : Batch).rescan ∧ ([] : Path).isPrefixOf [a] ∧ wanted [a] :=
  ⟨by decide, by decide, noLocate_sound _, by decide, by decide, by decide⟩

theorem sat_rename_emitted :
    shadowWF renameShadow ∧ diskWF renameDisk ∧ LocateSound (noLocate renameDisk) ∧
      inodeKinds renameShadow renameDisk ∧
      [a] ∈ (touched [[a], [b]]).touched ∧ [b] ∈ (touched [[a], [b]]).touched ∧
      wanted [a] ∧ wanted [b] ∧ [a] ≠ [b] ∧
      find renameShadow [a] = some (file 10 1) ∧ find renameDisk [b] = some (file 10 1 2) ∧
      (file 10 1 2).ino = (file 10 1).ino ∧ inoAt renameDisk [a] ≠ some 10 ∧
      links renameShadow 10 = [[a]] ∧ links renameDisk 10 = [[b]] ∧ find renameShadow [b] = none := by
  refine ⟨by decide, by decide, noLocate_sound _, ?_⟩
  decide

theorem sat_swap_emitted :
    shadowWF swapShadow ∧ diskWF swapDisk ∧ inodeKinds swapShadow swapDisk ∧
      find swapShadow [a] = some (file 10 1) ∧ find swapShadow [b] = some (file 11 2) ∧
      inoAt swapDisk [a] = some 11 ∧ inoAt swapDisk [b] = some 10 ∧
      links swapShadow 10 = [[a]] ∧ links swapShadow 11 = [[b]] ∧
      links swapDisk 10 = [[b]] ∧ links swapDisk 11 = [[a]] := by
  decide

theorem sat_no_rename_from_live_link :
    shadowWF linkShadow ∧ diskWF linkDisk ∧ (inoAt linkShadow [a]).isSome ∧
      inoAt linkDisk [a] = inoAt linkShadow [a] := by
  decide

theorem sat_hard_link_is_created :
    shadowWF linkShadow ∧ diskWF linkDisk ∧ inodeKinds linkShadow linkDisk ∧
      [b] ∈ (touched [[b]]).touched ∧ wanted [b] ∧ find linkShadow [a] = some (file 10 1) ∧
      links linkShadow 10 = [[a]] ∧ inoAt linkDisk [a] = some 10 ∧ inoAt linkDisk [b] = some 10 ∧
      find linkShadow [b] = none := by
  decide

theorem sat_replace_is_change :
    shadowWF replaceShadow ∧ diskWF replaceDisk ∧ inodeKinds replaceShadow replaceDisk ∧
      find replaceShadow [a] = some (file 10 1) ∧ find replaceShadow [b] = some (file 11 1) ∧
      links replaceShadow 10 = [[a]] ∧ links replaceDisk 10 = [[b]] ∧ find replaceDisk [a] = none ∧
      links replaceDisk 11 = [] := by
  decide

theorem sat_same_path_replace_is_changed :
    shadowWF saveShadow ∧ diskWF saveDisk ∧ find saveShadow [a] = some (file 10 1) ∧
      find saveDisk [a] = some (file 12 2) ∧ links saveShadow 12 = [] ∧ links saveDisk 10 = [] := by
  decide

theorem sat_folder_expansion :
    shadowWF dirShadow ∧ diskWF dirDisk ∧ LocateSound (noLocate dirDisk) ∧
      inodeKinds dirShadow dirDisk ∧ find dirShadow [e] = none ∧
      Event.renamed [d] [e] .dir false ∈
        (normalise dirShadow (noLocate dirDisk) (touched [[d], [e]])).events ∧
      [x, b] ≠ [] ∧ wanted ([d] ++ [x, b]) ∧ wanted ([e] ++ [x, b]) ∧
      find dirShadow ([d] ++ [x, b]) = some (file 11 1) ∧ links dirShadow 11 = [[d] ++ [x, b]] ∧
      links dirDisk 11 = [[e] ++ [x, b]] :=
  ⟨by decide, by decide, noLocate_sound _, by decide⟩

theorem sat_rename_emitted_by_rescan :
    shadowWF renameShadow ∧ diskWF renameDisk ∧ LocateSound (noLocate renameDisk) ∧
      inodeKinds renameShadow renameDisk ∧
      Covered (noLocate renameDisk) ⟨[], [[]]⟩ [a] ∧ Covered (noLocate renameDisk) ⟨[], [[]]⟩ [b] ∧
      [a] ∉ (⟨[], [[]]⟩ : Batch).touched ∧ [b] ∉ (⟨[], [[]]⟩ : Batch).touched ∧
      wanted [a] ∧ wanted [b] ∧ [a] ≠ [b] ∧
      find renameShadow [a] = some (file 10 1) ∧ find renameDisk [b] = some (file 10 1 2) ∧
      inoAt renameDisk [a] ≠ some 10 ∧
      links renameShadow 10 = [[a]] ∧ links renameDisk 10 = [[b]] ∧ find renameShadow [b] = none :=
  ⟨by decide, by decide, noLocate_sound _, by decide⟩

theorem sat_rename_emitted_by_spelling :
    shadowWF caseShadow ∧ diskWF caseDisk ∧ LocateSound (folded caseDisk) ∧
      inodeKinds caseShadow caseDisk ∧
      Covered (folded caseDisk) (touched [[D]]) [D] ∧ Covered (folded caseDisk) (touched [[D]]) [d] ∧
      [d] ∉ (touched [[D]]).touched ∧
      wanted [D] ∧ wanted [d] ∧ [D] ≠ [d] ∧
      find caseShadow [D] = some (dir 20) ∧ find caseDisk [d] = some (dir 20) ∧
      inoAt caseDisk [D] ≠ some 20 ∧
      links caseShadow 20 = [[D]] ∧ links caseDisk 20 = [[d]] ∧ find caseShadow [d] = none :=
  ⟨by decide, by decide, (fun _ _ _ h _ => by cases h), by decide⟩

theorem sat_rename_target_vacated :
    shadowWF chainShadow ∧ diskWF chainDisk ∧ LocateSound (noLocate chainDisk) ∧
      Event.renamed [a] [b] .file false ∈
        (normalise chainShadow (noLocate chainDisk) (touched [[a], [b], [c]])).events ∧
      find chainShadow [b] ≠ none ∧
      shadowWF renameShadow ∧ diskWF renameDisk ∧
      Event.renamed [a] [b] .file false ∈
        (normalise renameShadow (noLocate renameDisk) (touched [[a], [b]])).events :=
  ⟨by decide, by decide, noLocate_sound _, by decide⟩

theorem sat_replace_is_change_dir :
    shadowWF overShadow ∧ diskWF overDisk ∧ inodeKinds overShadow overDisk ∧
      find overShadow [d] = some (dir 20) ∧ find overShadow [e] = some (dir 21) ∧
      links overShadow 20 = [[d]] ∧ links overDisk 20 = [[e]] ∧ find overDisk [d] = none ∧
      links overDisk 21 = [] := by
  decide

theorem sat_walk_collapse :
    maximalTouched (touched [[d], [d, a], [e]]) ≠ (touched [[d], [d, a], [e]]).touched.filter wanted ∧
      (normalise backShadow (noLocate backDisk) (touched [[d], [d, a]])).events =
        [.created [d, a] .file] := by
  decide

theorem sat_quiescent :
    shadowWF saveShadow ∧ diskWF saveShadow ∧ diffPaths saveShadow saveShadow = [] := by
  decide

theorem sat_own_write :
    shadowWF saveShadow ∧ diskWF saveDisk ∧ wanted [a] ∧ agreeExcept saveShadow saveDisk [a] ∧
      find saveDisk [a] = some (file 12 2) ∧ links saveDisk 12 = [[a]] ∧ (file 12 2).kind = .file ∧
      (file 12 2 3).ino = 12 ∧ ((file 12 2 3).stamp ≠ 2 ∨ (file 12 2 3).cstamp ≠ 2) := by
  decide

theorem sat_events_replay :
    shadowWF swapShadow ∧ diskWF swapDisk ∧ inodeKinds swapShadow swapDisk := by
  decide

theorem sat_split_rename_located :
    shadowWF renameShadow ∧ diskWF renameDisk ∧ LocateSound renameLocate ∧
      LocateComplete renameLocate ∧ inodeKinds renameShadow renameDisk ∧
      find renameShadow [a] = some (file 10 1) ∧ inoAt renameDisk [b] = some 10 ∧
      inoAt renameDisk [a] ≠ some 10 ∧ links renameShadow 10 = [[a]] ∧
      links renameDisk 10 = [[b]] ∧ find renameShadow [b] = none :=
  ⟨by decide, by decide, renameLocate_sound, renameLocate_complete, by decide⟩

theorem renameDisk_only_b (y : Path) (h : inoAt renameDisk y = some 10) : y = [b] := by
  by_cases hy : y = [b]
  · exact hy
  · have : inoAt renameDisk y = none := by
      simp [inoAt, find, renameDisk]
      intro h'
      exact absurd h'.symm hy
    rw [this] at h
    cases h

theorem sat_vanished_without_locate :
    shadowWF renameShadow ∧ diskWF renameDisk ∧ (noLocate renameDisk).locate = none ∧
      [a] ∈ (touched [[a]]).touched ∧ wanted [a] ∧ find renameShadow [a] = some (file 10 1) ∧
      find renameDisk [a] = none ∧ links renameShadow 10 = [[a]] ∧
      (∀ y, inoAt renameDisk y = some 10 →
        y ∉ scope correct renameShadow (noLocate renameDisk) (touched [[a]])) := by
  refine ⟨by decide, by decide, rfl, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro y hy
  rw [renameDisk_only_b y hy]
  decide

theorem sat_rename_emitted_from_destination :
    shadowWF dirShadow ∧ diskWF dirDisk ∧ LocateSound (noLocate dirDisk) ∧
      inodeKinds dirShadow dirDisk ∧
      Covered (noLocate dirDisk) (touched [[e]]) [e] ∧ ¬ Covered (noLocate dirDisk) (touched [[e]]) [d] ∧
      wanted [d] ∧ wanted [e] ∧ [d] ≠ [e] ∧
      find dirShadow [d] = some (dir 20) ∧ find dirDisk [e] = some (dir 20) ∧
      inoAt dirDisk [d] ≠ some 20 ∧
      links dirShadow 20 = [[d]] ∧ links dirDisk 20 = [[e]] ∧ find dirShadow [e] = none ∧
      shadowWF symShadow ∧ diskWF symMoved ∧ inodeKinds symShadow symMoved ∧
      Covered (noLocate symMoved) (touched [[b]]) [b] ∧ ¬ Covered (noLocate symMoved) (touched [[b]]) [a] ∧
      find symShadow [a] = some (link 40) ∧ find symMoved [b] = some (link 40) ∧
      inoAt symMoved [a] ≠ some 40 ∧ links symShadow 40 = [[a]] ∧ links symMoved 40 = [[b]] ∧
      find symShadow [b] = none :=
  ⟨by decide, by decide, noLocate_sound _, by decide⟩

theorem sat_moved_tree_settled :
    shadowWF dirShadow ∧ diskWF dirDisk ∧ LocateSound (noLocate dirDisk) ∧
      Covered (noLocate dirDisk) (touched [[e]]) [e] ∧ ¬ Covered (noLocate dirDisk) (touched [[e]]) [d] ∧
      wanted [d] ∧ wanted [e] ∧ [d] ≠ [e] ∧
      find dirShadow [d] = some (dir 20) ∧ inoAt dirDisk [e] = some 20 ∧ inoAt dirDisk [d] ≠ some 20 ∧
      links dirShadow 20 = [[d]] ∧
      ([d].isPrefixOf [d, x, b] = true ∨ [e].isPrefixOf [d, x, b] = true) ∧ wanted [d, x, b] ∧
      find dirShadow [d, x, b] ≠ find (view dirDisk) [d, x, b] :=
  ⟨by decide, by decide, noLocate_sound _, by decide⟩

theorem sat_destination_first_move :
    shadowWF dirShadow ∧ diskWF dirDisk ∧ LocateSound (noLocate dirDisk) ∧
      inodeKinds dirShadow dirDisk ∧
      [e] ∈ (touched [[e]]).touched ∧ ¬ Covered (noLocate dirDisk) (touched [[e]]) [d] ∧
      wanted [d] ∧ wanted [e] ∧ [d] ≠ [e] ∧
      find dirShadow [d] = some (dir 20) ∧ inoAt dirDisk [e] = some 20 ∧ inoAt dirDisk [d] ≠ some 20 ∧
      links dirShadow 20 = [[d]] ∧ links dirDisk 20 = [[e]] ∧
      find dirShadow [e] = none ∧
      [x, b] ≠ [] ∧ wanted ([d] ++ [x, b]) ∧ find dirShadow ([d] ++ [x, b]) = some (file 11 1) ∧
      links dirShadow 11 = [[d] ++ [x, b]] ∧ links dirDisk 11 = [[e] ++ [x, b]] ∧
      find dirShadow ([e] ++ [x, b]) = none ∧
      ([d].isPrefixOf [d, x, b] = true ∨ [e].isPrefixOf [d, x, b] = true) ∧ wanted [d, x, b] :=
  ⟨by decide, by decide, noLocate_sound _, by decide⟩

theorem sat_destination_first_move_over_empty_folder :
    shadowWF seedShadow ∧ diskWF seedDisk ∧ LocateSound (noLocate seedDisk) ∧
      inodeKinds seedShadow seedDisk ∧
      [e] ∈ (touched [[e]]).touched ∧ ¬ Covered (noLocate seedDisk) (touched [[e]]) [d] ∧
      wanted [d] ∧ wanted [e] ∧ [d] ≠ [e] ∧
      find seedShadow [d] = some (dir 20) ∧ inoAt seedDisk [e] = some 20 ∧ inoAt seedDisk [d] ≠ some 20 ∧
      links seedShadow 20 = [[d]] ∧ links seedDisk 20 = [[e]] ∧
      find seedShadow [e] ≠ none ∧
      [a] ≠ [] ∧ wanted ([d] ++ [a]) ∧ find seedShadow ([d] ++ [a]) = some (link 40) ∧
      links seedShadow 40 = [[d] ++ [a]] ∧ links seedDisk 40 = [[e] ++ [a]] ∧
      find seedShadow ([e] ++ [a]) = none :=
  ⟨by decide, by decide, noLocate_sound _, by decide⟩

theorem sat_table_sound_reported_symlink_sibling :
    shadowWF symShadow ∧ diskWF symMoved ∧ LocateSound (noLocate symMoved) ∧
      reported symShadow symMoved (touched [[b]]) ∧
      touchedCovers symShadow symMoved (touched [[b]]) = false :=
  ⟨by decide, by decide, noLocate_sound _, by decide, by decide⟩

theorem sat_spellings_settled_respelled :
    shadowWF respellShadow ∧ diskWF respellDisk ∧ LocateSound (folded respellDisk) ∧
      Covered (folded respellDisk) (touched [[a], [d]]) [d] ∧ wanted [d] ∧
      wanted [D] ∧ [D].map caseFold = [d].map caseFold ∧ [D] ≠ [d] ∧
      [D] ∈ keys respellShadow ∧ [D] ∉ keys respellDisk ∧ [d] ∉ keys respellShadow :=
  ⟨by decide, by decide, (fun _ _ _ h _ => by cases h), by decide⟩

theorem sat_spellings_settled_by_rescan :
    shadowWF [([D], file 11 1)] ∧ diskWF [([d], file 12 1)] ∧
      LocateSound (folded [([d], file 12 1)]) ∧
      Covered (folded [([d], file 12 1)]) ⟨[], [[]]⟩ [D] ∧ wanted [D] ∧
      [D] ∉ (⟨[], [[]]⟩ : Batch).touched ∧ [D] ∈ keys [([D], file 11 1)] ∧
      wanted [d] ∧ [d].map caseFold = [D].map caseFold ∧ [d] ≠ [D] :=
  ⟨by decide, by decide, (fun _ _ _ h _ => by cases h), by decide⟩

theorem sat_spellings_settled_identity_fold :
    shadowWF [([a], file 10 1)] ∧ diskWF [([a], file 10 2)] ∧
      LocateSound (noLocate [([a], file 10 2)]) ∧
      Covered (noLocate [([a], file 10 2)]) (touched [[a]]) [a] ∧ wanted [a] ∧
      [a] ∈ (touched [[a]]).touched ∧ (noLocate [([a], file 10 2)]).fold = id ∧
      [a].map (noLocate [([a], file 10 2)]).fold = [a].map (noLocate [([a], file 10 2)]).fold :=
  ⟨by decide, by decide, noLocate_sound _, by decide, by decide, by decide, rfl, rfl⟩

theorem sat_spellings_settled_walked_respelled_root :
    shadowWF walkShadow ∧ diskWF walkDisk ∧ LocateSound (folded walkDisk) ∧
      Covered (folded walkDisk) (touched [[D]]) [D, b] ∧ wanted [D, b] ∧
      wanted [d, b] ∧ [d, b].map caseFold = [D, b].map caseFold ∧
      [D, b] ∉ (touched [[D]]).touched ∧ [D, b] ∉ keys walkShadow ∧ [D, b] ∉ keys walkDisk ∧
      [D] ∉ keys walkShadow ∧ [D] ∉ keys walkDisk ∧
      find walkShadow [d, b] ≠ find walkDisk [d, b] :=
  ⟨by decide, by decide, (fun _ _ _ h _ => by cases h), by decide⟩

theorem sat_spellings_settled_rescanned_respelled_root :
    shadowWF walkShadow ∧ diskWF walkDisk ∧ LocateSound (folded walkDisk) ∧
      Covered (folded walkDisk) ⟨[], [[D]]⟩ [D, b] ∧ wanted [D, b] ∧
      wanted [d, b] ∧ [d, b].map caseFold = [D, b].map caseFold ∧
      [D, b] ∉ keys walkShadow ∧ [D, b] ∉ keys walkDisk ∧ [D] ∉ keys walkShadow ∧
      find walkShadow [d, b] ≠ find walkDisk [d, b] :=
  ⟨by decide, by decide, (fun _ _ _ h _ => by cases h), by decide⟩

theorem respellLocated_sound : LocateSound respellLocated := by
  intro f i q hf hq
  cases hf
  by_cases hi : i = 10
  · subst hi
    simp at hq
    subst hq
    exact ⟨file 10 1 2, by decide, rfl⟩
  · simp [hi] at hq

theorem foldUnique_respell :
    FoldUnique respellLocated respellShadow ∧ FoldUnique respellLocated respellDisk := by
  constructor <;> intro x y hx hy hf <;> simp only [keys, respellShadow, respellDisk, List.map_cons,
    List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx hy <;>
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> first | rfl | exact absurd hf (by decide)

theorem sat_spellings_unique_respelled :
    shadowWF respellShadow ∧ diskWF respellDisk ∧ LocateSound respellLocated ∧
      FoldUnique respellLocated respellShadow ∧ FoldUnique respellLocated respellDisk ∧
      [D] ∈ keys respellShadow ∧ [d] ∈ keys respellDisk ∧ [D] ≠ [d] ∧
      [D].map respellLocated.fold = [d].map respellLocated.fold :=
  ⟨by decide, by decide, respellLocated_sound, foldUnique_respell.1, foldUnique_respell.2, by decide⟩

end StrataWatch.Examples
