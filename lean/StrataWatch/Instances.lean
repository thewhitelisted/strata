import StrataWatch.Witnesses

namespace StrataWatch.Examples

theorem correct_on_rename_table :
    find (normalise renameShadow (noLocate renameDisk) (touched [[a], [b]])).shadow [a]
      = find (view renameDisk) [a] := by decide

theorem correct_on_dir_table :
    find (normalise dirShadow (noLocate dirDisk) (touched [[d], [e]])).shadow [d, a]
      = find (view dirDisk) [d, a] := by decide

theorem correct_on_sibling_table :
    find (normalise siblingShadow (noLocate siblingDisk) (touched [[b]])).shadow [a]
      = find (view siblingDisk) [a] := by decide

theorem correct_on_ancestor_closure :
    shadowWF (normalise [] (noLocate [([d], dir 20), ([d, a], file 10 1)]) (touched [[d, a]])).shadow
      := by decide

theorem correct_on_rescan :
    find (normalise [] (noLocate [([a], file 10 1)]) ⟨[], [[]]⟩).shadow [a]
      = find (view [([a], file 10 1)]) [a] := by decide

theorem correct_on_rename :
    Event.renamed [a] [b] .file false ∈
      (normalise renameShadow (noLocate renameDisk) (touched [[a], [b]])).events := by decide

theorem correct_on_swap :
    Event.renamed [a] [b] .file false ∈ (normalise swapShadow (noLocate swapDisk) (touched [[a], [b]])).events ∧
    Event.renamed [b] [a] .file false ∈ (normalise swapShadow (noLocate swapDisk) (touched [[a], [b]])).events
      := by decide

theorem correct_on_hard_link :
    let ev := (normalise linkShadow (noLocate linkDisk) (touched [[a], [b]])).events
    Event.created [b] .file ∈ ev ∧ Event.changed [a] .file ∈ ev ∧ ev.length = 2 := by decide

theorem correct_on_replace :
    let ev := (normalise replaceShadow (noLocate replaceDisk) (touched [[a], [b]])).events
    Event.removed [a] .file ∈ ev ∧ Event.changed [b] .file ∈ ev ∧ ev.length = 2 := by decide

theorem correct_on_same_path_replace :
    (normalise saveShadow (noLocate saveDisk) (touched [[a]])).events = [.changed [a] .file] := by decide

theorem correct_on_folder :
    let ev := (normalise dirShadow (noLocate dirDisk) (touched [[d], [e]])).events
    Event.renamed [d] [e] .dir false ∈ ev ∧ Event.renamed [d, a] [e, a] .file false ∈ ev ∧
      Event.renamed [d, x] [e, x] .dir false ∈ ev ∧ Event.renamed [d, x, b] [e, x, b] .file false ∈ ev ∧
      ev.length = 4 := by decide

theorem correct_on_quiet :
    (normalise saveShadow (noLocate saveShadow) (touched [[a]])).events = [] := by decide

theorem correct_on_own_write :
    (normalise (recordOwn saveShadow [a] (file 12 2)) (noLocate saveDisk) (touched [[a]])).events = [] ∧
    (normalise (recordOwn saveShadow [a] (file 12 2)) (noLocate (setEntry saveDisk [a] (file 12 2 3)))
      (touched [[a]])).events = [.changed [a] .file] := by decide

theorem correct_on_replay :
    replay (kinds replaceShadow) (normalise replaceShadow (noLocate replaceDisk) (touched [[a], [b]])).events
      = some [([b], .file)] := by decide

theorem correct_on_split_rename :
    (normalise renameShadow renameLocate (touched [[a]])).events = [.renamed [a] [b] .file false] := by decide

theorem correct_on_vanished :
    (normalise renameShadow (noLocate renameDisk) (touched [[a]])).events = [.removed [a] .file] := by decide

theorem correct_on_kind_change :
    let out := normalise [([d], dir 20), ([d, a], file 10 1)] (noLocate [([d], file 20 1)]) (touched [[d]])
    out.events.length = 2 ∧ .changed [d] .file ∈ out.events ∧ .removed [d, a] .file ∈ out.events ∧
      shadowWF out.shadow := by
  decide

theorem correct_on_rename_away_add_and_back :
    let out := normalise [([d], dir 20)] (noLocate [([d], dir 20), ([d, a], file 10 1)])
      (touched [[d], [e], [e, a]])
    out.events = [.created [d, a] .file] ∧ out.shadow.length = 2 ∧
      find out.shadow [d] = some (dir 20) ∧ find out.shadow [d, a] = some (file 10 1) := by
  decide

theorem correct_on_destination_first_folder :
    let out := normalise dirShadow (noLocate dirDisk) (touched [[e]])
    out.events.length = 4 ∧ Event.renamed [d] [e] .dir false ∈ out.events ∧
      Event.renamed [d, a] [e, a] .file false ∈ out.events ∧
      Event.renamed [d, x] [e, x] .dir false ∈ out.events ∧
      Event.renamed [d, x, b] [e, x, b] .file false ∈ out.events ∧
      out.shadow.length = 4 ∧ (normalise out.shadow (noLocate dirDisk) (touched [[d]])).events = [] := by
  decide

theorem correct_on_destination_first_symlink :
    (normalise symShadow (noLocate symMoved) (touched [[b]])).events = [.renamed [a] [b] .symlink false] := by
  decide

theorem correct_on_destination_first_over_empty_folder :
    let out := normalise seedShadow (noLocate seedDisk) (touched [[e]])
    out.events = [.renamed [d, a] [e, a] .symlink false, .changed [e] .dir, .removed [d] .dir] ∧
      (normalise out.shadow (noLocate seedDisk) (touched [[d]])).events = [] := by
  decide

theorem correct_on_respelled_replace :
    let out := normalise respellShadow (folded respellDisk) (touched [[a], [d]])
    out.events = [.renamed [a] [d] .file false, .removed [D] .file] ∧ out.shadow = [([d], file 10 1 2)] := by
  decide

end StrataWatch.Examples
