import StrataWatch.Witnesses

namespace StrataWatch.Examples

theorem wrong_keep_vanished_breaks_table_sound_touched :
    ¬ TableSoundTouched (normaliseWith { dropVanished := false }) := by
  intro h
  have := h renameShadow (noLocate renameDisk) (touched [[a], [b]]) (by decide) (by decide)
    (noLocate_sound _) (by decide) [a]
  revert this
  decide

theorem wrong_walk_only_on_inode_change_breaks_table_sound_reported :
    ¬ TableSoundReported (normaliseWith { walkTouched := false }) := by
  intro h
  have := h backShadow (noLocate backDisk) (touched [[d], [e], [e, a]]) (by decide) (by decide)
    (noLocate_sound _) (by decide) [d, a]
  revert this
  decide

theorem wrong_no_siblings_breaks_table_sound_reported :
    ¬ TableSoundReported (normaliseWith { siblings := false }) := by
  intro h
  have := h siblingShadow (noLocate siblingDisk) (touched [[b]]) (by decide) (by decide)
    (noLocate_sound _) (by decide) [a]
  revert this
  decide

theorem wrong_no_ancestors_breaks_well_formed :
    ¬ ShadowStaysWellFormed (normaliseWith { ancestors := false }) := by
  intro h
  have := h [] (noLocate [([d], dir 20), ([d, a], file 10 1)]) (touched [[d, a]]) (by decide)
    (by decide) (noLocate_sound _)
  revert this
  decide

theorem wrong_no_rescan_seeds_breaks_rescan_complete :
    ¬ RescanComplete (normaliseWith { rescanSeeds := false }) := by
  intro h
  have := h [] (noLocate [([a], file 10 1)]) ⟨[], [[]]⟩ [] [a] (by decide) (by decide)
    (noLocate_sound _) (by decide) (by decide) (by decide)
  revert this
  decide

theorem wrong_no_renames_breaks_rename_emitted :
    ¬ RenameEmitted (normaliseWith { detectRenames := false }) := by
  intro h
  have := h renameShadow (noLocate renameDisk) (touched [[a], [b]]) [a] [b] (file 10 1)
    (file 10 1 2) (by decide) (by decide) (noLocate_sound _) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  revert this
  decide

theorem wrong_vacant_only_breaks_swap :
    ¬ SwapEmitted (normaliseWith { acceptance := .vacantOnly }) := by
  intro h
  have := h swapShadow (noLocate swapDisk) (touched [[a], [b]]) [a] [b] (file 10 1) (file 11 2)
    (by decide) (by decide) (noLocate_sound _) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  revert this
  decide

theorem wrong_live_link_gone_breaks_no_rename_from_live_link :
    ¬ NoRenameFromLiveLink (normaliseWith { goneNeedsVacate := false }) := by
  intro h
  exact h linkShadow (noLocate linkDisk) (touched [[a], [b]]) [a] [b] .file false (by decide)
    (by decide) (noLocate_sound _) (by decide) (by decide) (by decide)

theorem wrong_live_link_gone_breaks_hard_link_is_created :
    ¬ HardLinkIsCreated (normaliseWith { goneNeedsVacate := false }) := by
  intro h
  have := h linkShadow (noLocate linkDisk) (touched [[a], [b]]) [a] [b] (file 10 1) (by decide)
    (by decide) (noLocate_sound _) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  revert this
  decide

theorem wrong_accept_all_breaks_replace_is_change :
    ¬ ReplaceIsChange (normaliseWith { acceptance := .all }) := by
  intro h
  have := h replaceShadow (noLocate replaceDisk) (touched [[a], [b]]) [a] [b] (file 10 1)
    (file 11 1) (by decide) (by decide) (noLocate_sound _) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  revert this
  decide

theorem wrong_no_fold_breaks_net_effect :
    ¬ NetEffect (normaliseWith { foldReplace := false }) := by
  intro h
  have := (h saveShadow (noLocate saveDisk) (touched [[a]]) [a] (by decide) (by decide)
    (noLocate_sound _)).2.2
  exact this ⟨⟨.file, by decide⟩, ⟨.file, by decide⟩⟩

theorem wrong_no_fold_breaks_same_path_replace :
    ¬ SamePathReplaceIsChanged (normaliseWith { foldReplace := false }) := by
  intro h
  have := h saveShadow (noLocate saveDisk) (touched [[a]]) [a] (file 10 1) (file 12 2) (by decide)
    (by decide) (noLocate_sound _) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  revert this
  decide

def dirLocate : Fs := ⟨dirDisk, some (fun i => if i = 20 then some [e] else none), id⟩

theorem dirLocate_sound : LocateSound dirLocate := by
  intro f i q hf hq
  cases hf
  by_cases hi : i = 20
  · subst hi
    simp at hq
    subst hq
    exact ⟨dir 20, by decide, rfl⟩
  · simp [hi] at hq

theorem wrong_no_dir_rule_breaks_folder_expansion :
    ¬ FolderExpansion (normaliseWith { dirRule := false }) := by
  intro h
  have := h dirShadow dirLocate (touched [[d]]) [d] [e] false [x, b] (file 11 1)
    (by decide) (by decide) dirLocate_sound (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  revert this
  decide

theorem wrong_noisy_breaks_quiescent :
    ¬ Quiescent (normaliseWith { keepUnchangedQuiet := false }) := by
  intro h
  have := (h saveShadow (noLocate saveShadow) (touched [[a]]) (by decide) (by decide)
    (noLocate_sound _) (by decide)).1
  revert this
  decide

theorem wrong_noisy_breaks_own_write_silent :
    ¬ OwnWriteSilent (normaliseWith { keepUnchangedQuiet := false }) := by
  intro h
  have := (h saveShadow (noLocate saveDisk) [a] (file 12 2) (by decide) (by decide)
    (noLocate_sound _) (by decide) (by decide) (by decide) (by decide)).1
  revert this
  decide

theorem wrong_ctime_ignored_breaks_own_write_then_external :
    ¬ OwnWriteThenExternal (normaliseWith { ctimeCounts := false }) := by
  intro h
  have := h saveShadow (noLocate saveDisk) [a] (file 12 2) (file 12 2 3) (by decide) (by decide)
    (noLocate_sound _) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  revert this
  decide

theorem wrong_accept_all_breaks_events_replay :
    ¬ EventsReplay (normaliseWith { acceptance := .all }) := by
  intro h
  obtain ⟨k, hk, _⟩ := h replaceShadow (noLocate replaceDisk) (touched [[a], [b]]) (by decide)
    (by decide) (noLocate_sound _)
  have hnone : replay (kinds replaceShadow) (normaliseWith { acceptance := .all } replaceShadow
      (noLocate replaceDisk) (touched [[a], [b]])).events = none := by decide
  rw [hnone] at hk
  cases hk

theorem wrong_no_locate_breaks_split_rename :
    ¬ SplitRenameLocated (normaliseWith { useLocate := false }) := by
  intro h
  have := h renameShadow renameLocate [a] [b] (file 10 1) (by decide) (by decide)
    renameLocate_sound renameLocate_complete (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  revert this
  decide

theorem wrong_keep_vanished_breaks_removed :
    ¬ VanishedWithoutLocateIsRemoved (normaliseWith { dropVanished := false }) := by
  intro h
  have := h renameShadow (noLocate renameDisk) (touched [[a]]) [a] (file 10 1) (by decide)
    (by decide) rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun y hy => by rw [renameDisk_only_b y hy]; decide)
  revert this
  decide

def kindShadow : Table := [([d], dir 20), ([d, a], file 10 1), ([d, b], file 11 1)]
def kindDisk : Table := [([d], file 20 1)]

theorem wrong_ino_identity_breaks_well_formed :
    ¬ ShadowStaysWellFormed (normaliseWith { kindIdentity := false }) := by
  intro h
  have := h kindShadow (noLocate kindDisk) (touched [[d, a]]) (by decide) (by decide) (noLocate_sound _)
  revert this
  decide

def gitLinkShadow : Table := [([a], file 10 1)]
def gitLinkDisk : Table := [([a], file 10 2), ([gitName], dir 30), ([gitName, b], file 10 2)]

theorem unwanted_witness_leaves_the_shadow_stale :
    wanted [gitName, b] = false ∧ wanted [] = false ∧
      find (normalise gitLinkShadow (noLocate gitLinkDisk) (touched [[gitName, b]])).shadow [a]
        ≠ find (view gitLinkDisk) [a] ∧
      find (normalise [] (noLocate [([a], file 10 1)]) (touched [[]])).shadow [a]
        ≠ find (view [([a], file 10 1)]) [a] := by
  decide

theorem wrong_accept_all_breaks_rename_target_vacated :
    ¬ RenameTargetVacated (normaliseWith { acceptance := .all }) := by
  intro h
  have hev : (normaliseWith { acceptance := .all } replaceShadow (noLocate replaceDisk)
      (touched [[a], [b]])).events = [.renamed [a] [b] .file false] := by decide
  have := (h replaceShadow (noLocate replaceDisk) (touched [[a], [b]]) [a] [b] .file false
    (by decide) (by decide) (noLocate_sound _) (by rw [hev]; exact List.mem_singleton_self _)).1
  rcases this with h1 | ⟨r, k', c', hr⟩
  · revert h1
    decide
  · rw [hev, List.mem_singleton] at hr
    injection hr with h1
    exact absurd h1 (by decide)

theorem wrong_no_walk_breaks_walk_collapse :
    normaliseWith { walkEvery := true, walkTouched := false } backShadow (noLocate backDisk)
      (touched [[d]]) ≠ normalise backShadow (noLocate backDisk) (touched [[d]]) := by
  intro h
  have := congrArg Out.events h
  revert this
  decide

theorem wrong_file_siblings_breaks_rename_emitted :
    ¬ RenameEmitted (normaliseWith { fileSiblingsOnly := true }) := by
  intro h
  have := h symShadow (noLocate symMoved) (touched [[b]]) [a] [b] (link 40) (link 40) (by decide)
    (by decide) (noLocate_sound _) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  revert this
  decide

theorem wrong_file_siblings_breaks_moved_tree_settled :
    ¬ MovedTreeSettled (normaliseWith { fileSiblingsOnly := true }) := by
  intro h
  have := h seedShadow (noLocate seedDisk) (touched [[e]]) [d] [e] (dir 20) [d, a] (by decide)
    (by decide) (noLocate_sound _) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  revert this
  decide

theorem wrong_file_siblings_breaks_destination_first_move :
    ¬ DestinationFirstMove (normaliseWith { fileSiblingsOnly := true }) := by
  intro h
  have := ((h seedShadow (noLocate seedDisk) (touched [[e]]) [d] [e] (dir 20) (by decide)
    (by decide) (noLocate_sound _) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)).2.1 [a] (link 40) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)).1
  revert this
  decide

theorem wrong_file_siblings_recreates_the_child :
    let out := normaliseWith { fileSiblingsOnly := true } seedShadow (noLocate seedDisk) (touched [[e]])
    out.events = [.created [e, a] .symlink, .changed [e] .dir] ∧
      find out.shadow [d] = some (dir 20) ∧ find out.shadow [d, a] = some (link 40) := by
  decide

theorem wrong_no_subtree_breaks_moved_tree_settled :
    ¬ MovedTreeSettled (normaliseWith { dirRule := false, walkTouched := false }) := by
  intro h
  have := h dirShadow (noLocate dirDisk) (touched [[e]]) [d] [e] (dir 20) [d, x, b] (by decide)
    (by decide) (noLocate_sound _) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  revert this
  decide

theorem wrong_no_subtree_breaks_destination_first_move :
    ¬ DestinationFirstMove (normaliseWith { dirRule := false, walkTouched := false }) := by
  intro h
  have := ((h dirShadow (noLocate dirDisk) (touched [[e]]) [d] [e] (dir 20) (by decide)
    (by decide) (noLocate_sound _) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)).2.1 [x, b] (file 11 1) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)).1
  revert this
  decide

theorem wrong_no_subtree_still_pairs_the_folder :
    Event.renamed [d] [e] .dir false ∈ (normaliseWith { dirRule := false, walkTouched := false }
      dirShadow (noLocate dirDisk) (touched [[e]])).events := by
  decide

theorem wrong_file_siblings_breaks_table_sound_reported :
    ¬ TableSoundReported (normaliseWith { fileSiblingsOnly := true }) := by
  intro h
  have := h symShadow (noLocate symMoved) (touched [[b]]) (by decide) (by decide)
    (noLocate_sound _) (by decide) [a]
  revert this
  decide

theorem correct_drops_the_old_spelling_of_a_located_target :
    (normalise respellShadow respellLocated (touched [[a]])).shadow = [([d], file 10 1 2)] := by
  decide

theorem wrong_no_spellings_keeps_the_old_spelling_of_a_located_target :
    find (normaliseWith { spellings := false } respellShadow respellLocated (touched [[a]])).shadow [D]
      = some (file 11 1) := by
  decide

theorem wrong_disk_spellings_only_keeps_the_old_spelling_of_a_located_target :
    find (normaliseWith { shadowSpellings := false } respellShadow respellLocated (touched [[a]])).shadow
      [D] = some (file 11 1) := by
  decide

theorem wrong_exact_walk_breaks_spellings_settled :
    ¬ SpellingsSettled (normaliseWith { foldWalks := false }) := by
  intro h
  have := h walkShadow (folded walkDisk) (touched [[D]]) [D, b] [d, b] (by decide) (by decide)
    (fun _ _ _ hf _ => by cases hf) (by decide) (by decide) (by decide) (by decide)
  revert this
  decide

theorem wrong_exact_walk_keeps_the_stale_child :
    find (normaliseWith { foldWalks := false } walkShadow (folded walkDisk) (touched [[D]])).shadow
      [d, b] = some (file 10 1) := by
  decide

theorem wrong_exact_rescan_keeps_the_stale_child :
    find (normaliseWith { foldWalks := false } walkShadow (folded walkDisk) ⟨[], [[D]]⟩).shadow
      [d, b] = some (file 10 1) := by
  decide

theorem correct_walks_the_respelled_root :
    find (normalise walkShadow (folded walkDisk) (touched [[D]])).shadow [d, b] = some (file 10 2) ∧
      find (normalise walkShadow (folded walkDisk) ⟨[], [[D]]⟩).shadow [d, b] = some (file 10 2) := by
  decide

theorem wrong_no_spellings_breaks_spellings_unique :
    ¬ SpellingsUnique (normaliseWith { spellings := false }) := by
  intro h
  have := h respellShadow respellLocated (touched [[a]]) (by decide) (by decide) respellLocated_sound
    foldUnique_respell.1 foldUnique_respell.2 [D] [d] (by decide) (by decide) (by decide)
  exact absurd this (by decide)

theorem wrong_disk_spellings_only_breaks_spellings_unique :
    ¬ SpellingsUnique (normaliseWith { shadowSpellings := false }) := by
  intro h
  have := h respellShadow respellLocated (touched [[a]]) (by decide) (by decide) respellLocated_sound
    foldUnique_respell.1 foldUnique_respell.2 [D] [d] (by decide) (by decide) (by decide)
  exact absurd this (by decide)

end StrataWatch.Examples
