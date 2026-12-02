namespace StrataParse

section Fold

variable {σ α β : Type}

def run (step : σ → α → σ × List β) : σ → List α → List β
  | _, [] => []
  | s, l :: ls => (step s l).2 ++ run step (step s l).1 ls

def after (step : σ → α → σ × List β) : σ → List α → σ
  | s, [] => s
  | s, l :: ls => after step (step s l).1 ls

def trace (step : σ → α → σ × List β) : σ → List α → List (List β)
  | _, [] => []
  | s, l :: ls => (step s l).2 :: trace step (step s l).1 ls

def states (step : σ → α → σ × List β) : σ → List α → List σ
  | s, [] => [s]
  | s, l :: ls => s :: states step (step s l).1 ls

theorem run_append (step : σ → α → σ × List β) :
    ∀ (s : σ) (xs ys : List α), run step s (xs ++ ys) = run step s xs ++ run step (after step s xs) ys := by
  intro s xs
  induction xs generalizing s with
  | nil => intro ys; simp [run, after]
  | cons x xs ih => intro ys; simp [run, after, ih, List.append_assoc]

theorem trace_append (step : σ → α → σ × List β) :
    ∀ (s : σ) (xs ys : List α),
      trace step s (xs ++ ys) = trace step s xs ++ trace step (after step s xs) ys := by
  intro s xs
  induction xs generalizing s with
  | nil => intro ys; simp [trace, after]
  | cons x xs ih => intro ys; simp [trace, after, ih]

theorem trace_flatten (step : σ → α → σ × List β) :
    ∀ (s : σ) (xs : List α), (trace step s xs).flatten = run step s xs := by
  intro s xs
  induction xs generalizing s with
  | nil => simp [trace, run]
  | cons x xs ih => simp [trace, run, ih]

theorem trace_length (step : σ → α → σ × List β) :
    ∀ (s : σ) (xs : List α), (trace step s xs).length = xs.length := by
  intro s xs
  induction xs generalizing s with
  | nil => simp [trace]
  | cons x xs ih => simp [trace, ih]

theorem trace_take (step : σ → α → σ × List β) :
    ∀ (n : Nat) (s : σ) (xs : List α), (trace step s xs).take n = trace step s (xs.take n) := by
  intro n
  induction n with
  | zero => intro s xs; simp [trace]
  | succ n ih =>
    intro s xs
    cases xs with
    | nil => simp [trace]
    | cons x xs => simp [trace, ih]

theorem trace_drop (step : σ → α → σ × List β) :
    ∀ (n : Nat) (s : σ) (xs : List α),
      (trace step s xs).drop n = trace step (after step s (xs.take n)) (xs.drop n) := by
  intro n
  induction n with
  | zero => intro s xs; simp [after]
  | succ n ih =>
    intro s xs
    cases xs with
    | nil => simp [trace, after]
    | cons x xs => simp [trace, after, ih]

theorem states_get (step : σ → α → σ × List β) :
    ∀ (n : Nat) (s : σ) (xs : List α), n ≤ xs.length →
      (states step s xs)[n]? = some (after step s (xs.take n)) := by
  intro n
  induction n with
  | zero => intro s xs _; cases xs <;> simp [states, after]
  | succ n ih =>
    intro s xs h
    cases xs with
    | nil => simp at h
    | cons x xs =>
      simp only [states, List.getElem?_cons_succ, List.take_succ_cons, after]
      exact ih _ xs (by simp at h; omega)

theorem states_length (step : σ → α → σ × List β) :
    ∀ (s : σ) (xs : List α), (states step s xs).length = xs.length + 1 := by
  intro s xs
  induction xs generalizing s with
  | nil => simp [states]
  | cons x xs ih => simp [states, ih]

theorem fold_converges (step : σ → α → σ × List β) (s₀ : σ) (pre₁ pre₂ rest : List α)
    (h : after step s₀ pre₁ = after step s₀ pre₂) :
    (trace step s₀ (pre₂ ++ rest)).drop pre₂.length = trace step (after step s₀ pre₁) rest := by
  rw [trace_append, h, List.drop_left' (trace_length step s₀ pre₂)]

structure LineEdit (α : Type) where
  keep : List α
  oldMid : List α
  newMid : List α
  tail : List α

def LineEdit.old (e : LineEdit α) : List α := e.keep ++ e.oldMid ++ e.tail

def LineEdit.new (e : LineEdit α) : List α := e.keep ++ e.newMid ++ e.tail

def LineEdit.endLine (e : LineEdit α) : Nat := e.keep.length + e.newMid.length

def LineEdit.toOld (e : LineEdit α) (j : Nat) : Nat := j - e.newMid.length + e.oldMid.length

def resume [DecidableEq σ] (step : σ → α → σ × List β) (e : LineEdit α) (oldStates : List σ)
    (mayStop : Nat → σ → Bool) : Nat → σ → List α → List (List β) × Option Nat
  | _, _, [] => ([], none)
  | j, s, l :: ls =>
    if e.endLine ≤ j ∧ mayStop (e.toOld j) s = true ∧ oldStates[e.toOld j]? = some s then
      ([], some j)
    else
      let rest := resume step e oldStates mayStop (j + 1) (step s l).1 ls
      ((step s l).2 :: rest.1, rest.2)

def oldSuffix (e : LineEdit α) (oldTrace : List (List β)) : Option Nat → List (List β)
  | some j => oldTrace.drop (e.toOld j)
  | none => []

def reparseTrace [DecidableEq σ] (step : σ → α → σ × List β) (init : σ) (e : LineEdit α)
    (mayStop : Nat → σ → Bool) (r : Nat) : List (List β) :=
  match (states step init e.old)[r]? with
  | some s =>
    let fresh := resume step e (states step init e.old) mayStop r s (e.new.drop r)
    (trace step init e.old).take r ++ fresh.1 ++ oldSuffix e (trace step init e.old) fresh.2
  | none => trace step init e.new

theorem drop_length_add (l₁ l₂ : List α) (k : Nat) : (l₁ ++ l₂).drop (l₁.length + k) = l₂.drop k := by
  induction l₁ with
  | nil => simp
  | cons x xs ih => rw [List.length_cons, Nat.add_right_comm]; exact ih

theorem take_length_add (l₁ l₂ : List α) (k : Nat) :
    (l₁ ++ l₂).take (l₁.length + k) = l₁ ++ l₂.take k := by
  induction l₁ with
  | nil => simp
  | cons x xs ih => rw [List.length_cons, Nat.add_right_comm]; simp [ih]

theorem new_drop_eq_old_drop (e : LineEdit α) (j : Nat) (h : e.endLine ≤ j) :
    e.new.drop j = e.old.drop (e.toOld j) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = (e.keep ++ e.newMid).length + k :=
    ⟨j - (e.keep ++ e.newMid).length, by simp [LineEdit.endLine] at h ⊢; omega⟩
  have ho : e.toOld ((e.keep ++ e.newMid).length + k) = (e.keep ++ e.oldMid).length + k := by
    simp [LineEdit.toOld]; omega
  rw [ho, LineEdit.new, LineEdit.old, drop_length_add, drop_length_add]

theorem toOld_le (e : LineEdit α) (j : Nat) (hj : j ≤ e.new.length) :
    e.toOld j ≤ e.old.length := by
  simp only [LineEdit.new, LineEdit.old, LineEdit.toOld, List.length_append] at *
  omega

theorem resume_correct [DecidableEq σ] (step : σ → α → σ × List β) (init : σ) (e : LineEdit α)
    (mayStop : Nat → σ → Bool) :
    ∀ (rest : List α) (j : Nat) (s : σ), rest = e.new.drop j →
      let r := resume step e (states step init e.old) mayStop j s rest
      r.1 ++ oldSuffix e (trace step init e.old) r.2 = trace step s rest ∧
        (∀ k, r.2 = some k → e.endLine ≤ k ∧ k = j + r.1.length ∧ k ≤ e.new.length) := by
  intro rest
  induction rest with
  | nil =>
    intro j s _
    simp [resume, oldSuffix, trace]
  | cons l ls ih =>
    intro j s hrest
    have hjlen : j < e.new.length := by
      have : (e.new.drop j).length = ls.length + 1 := by rw [← hrest]; simp
      simp at this
      omega
    simp only [resume]
    split
    · next hstop =>
      obtain ⟨hj, _, hs⟩ := hstop
      have hlen := toOld_le e j (by omega)
      rw [states_get step _ init e.old hlen] at hs
      have hs' : after step init (e.old.take (e.toOld j)) = s := Option.some.inj hs
      refine ⟨?_, ?_⟩
      · simp only [oldSuffix, List.nil_append]
        rw [trace_drop, hs', hrest, new_drop_eq_old_drop e j hj]
      · intro k hk
        simp at hk
        subst hk
        exact ⟨hj, by simp, by omega⟩
    · have hls : ls = e.new.drop (j + 1) := by
        have := congrArg List.tail hrest
        simpa [List.tail_drop] using this
      obtain ⟨h1, h2⟩ := ih (j + 1) (step s l).1 hls
      refine ⟨?_, ?_⟩
      · simp only [trace, List.cons_append]
        rw [h1]
      · intro k hk
        obtain ⟨a, b, c⟩ := h2 k hk
        refine ⟨a, ?_, c⟩
        simp only [List.length_cons]
        omega

theorem reparse_eq_parse [DecidableEq σ] (step : σ → α → σ × List β) (init : σ) (e : LineEdit α)
    (mayStop : Nat → σ → Bool) (r : Nat) (hr : r ≤ e.keep.length) :
    reparseTrace step init e mayStop r = trace step init e.new := by
  have hold : r ≤ e.old.length := by simp [LineEdit.old]; omega
  have htake : e.new.take r = e.old.take r := by
    simp only [LineEdit.new, LineEdit.old, List.append_assoc]
    rw [List.take_append_of_le_length hr, List.take_append_of_le_length hr]
  simp only [reparseTrace]
  rw [states_get step r init e.old hold]
  simp only
  rw [List.append_assoc, (resume_correct step init e mayStop _ r _ rfl).1, trace_take, ← htake,
    ← trace_append, List.take_append_drop]

theorem reparse_run_eq_parse [DecidableEq σ] (step : σ → α → σ × List β) (init : σ)
    (e : LineEdit α) (mayStop : Nat → σ → Bool) (r : Nat) (hr : r ≤ e.keep.length) :
    (reparseTrace step init e mayStop r).flatten = run step init e.new := by
  rw [reparse_eq_parse step init e mayStop r hr, trace_flatten]

end Fold

end StrataParse
