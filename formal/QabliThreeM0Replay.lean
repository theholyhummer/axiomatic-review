import Init

namespace M0Replay

variable {V : Type}

/-- Every actual prerequisite edge is to be entered: ordinary premise,
    discharge, side condition, or rule authorization. -/
inductive Path (edge : V → V → Prop) : V → V → Prop where
  | one : edge a b → Path edge a b
  | prepend : edge a b → Path edge b c → Path edge a c

def InCone (edge : V → V → Prop) (goal v : V) : Prop :=
  v = goal ∨ Path edge v goal

theorem cone_prerequisite_closed {edge : V → V → Prop} {goal v u : V}
    (ready : InCone edge goal v) (uses : edge u v) :
    InCone edge goal u := by
  cases ready with
  | inl isGoal => subst v; exact .inr (.one uses)
  | inr toGoal => exact .inr (.prepend uses toGoal)

def trim (test : V → Bool) : List V → List V
  | [] => []
  | h :: ts => match test h with
    | false => trim test ts
    | true => h :: trim test ts

theorem trim_drop (test : V → Bool) (u : V) (xs : List V)
    (h : test u = false) : trim test (u :: xs) = trim test xs := by
  change (match test u with | false => trim test xs | true => u :: trim test xs) = trim test xs
  rw [h]

theorem trim_keep (test : V → Bool) (u : V) (xs : List V)
    (h : test u = true) : trim test (u :: xs) = u :: trim test xs := by
  change (match test u with | false => trim test xs | true => u :: trim test xs) = u :: trim test xs
  rw [h]

theorem trim_sublist (test : V → Bool) (xs : List V) : (trim test xs).Sublist xs := by
  induction xs with
  | nil => exact .slnil
  | cons u ts ih =>
    cases h : test u with
    | false => exact (trim_drop test u ts h).symm ▸ (List.Sublist.cons u ih)
    | true => exact (trim_keep test u ts h).symm ▸ (List.Sublist.cons₂ u ih)

theorem trim_append (test : V → Bool) (xs ys : List V) :
    trim test (xs ++ ys) = trim test xs ++ trim test ys := by
  induction xs with
  | nil => rfl
  | cons u ts ih =>
    change trim test (u :: (ts ++ ys)) = trim test (u :: ts) ++ trim test ys
    cases h : test u with
    | false => rw [trim_drop test u (ts ++ ys) h, trim_drop test u ts h, ih]
    | true => rw [trim_keep test u (ts ++ ys) h, trim_keep test u ts h, ih]; rfl

theorem mem_append_left (xs ys : List V) {u : V} (h : u ∈ xs) : u ∈ xs ++ ys := by
  induction h with
  | head ts => exact .head (ts ++ ys)
  | tail x _ ih => exact .tail x ih

theorem mem_trim_intro {test : V → Bool} {xs : List V} {u : V}
    (m : u ∈ xs) (ok : test u = true) : u ∈ trim test xs := by
  induction m with
  | head ts => exact (trim_keep test u ts ok).symm ▸ List.Mem.head _
  | @tail x ts _ ih =>
    cases h : test x with
    | false => exact (trim_drop test x ts h).symm ▸ ih
    | true => exact (trim_keep test x ts h).symm ▸ List.Mem.tail x ih

theorem mem_trim_elim {test : V → Bool} {xs : List V} {u : V}
    (m : u ∈ trim test xs) : u ∈ xs ∧ test u = true := by
  induction xs with
  | nil => nomatch m
  | cons x ts ih =>
    cases h : test x with
    | false =>
      have r := ih (trim_drop test x ts h ▸ m)
      exact ⟨.tail x r.1, r.2⟩
    | true =>
      have hm : u ∈ x :: trim test ts := trim_keep test x ts h ▸ m
      cases hm with
      | head _ => exact ⟨.head _, h⟩
      | tail _ ht =>
        have r := ih ht
        exact ⟨.tail x r.1, r.2⟩

/-- Witness for replay at the bookkeeping level: the selected rows are
    exactly those from the old sequence satisfying the certified test;
    every kept row still has all its original ordered prerequisites. -/
structure Replay (edge : V → V → Prop) (old kept : List V) (goal : V) : Prop where
  sublist : kept.Sublist old
  goalRetained : goal ∈ kept
  prerequisites : ∀ v, v ∈ kept → ∀ u, edge u v → u ∈ kept
  orderPreserved : ∀ v, v ∈ kept → ∀ u, edge u v →
    ∃ pre post, kept = pre ++ v :: post ∧ u ∈ pre

theorem filtered_ordered_cone (edge : V → V → Prop) (old : List V) (goal : V)
    (test : V → Bool)
    (correct : ∀ v, test v = true ↔ InCone edge goal v)
    (goalIn : goal ∈ old)
    (oldOrder : ∀ v, v ∈ old → ∀ u, edge u v →
      ∃ pre post, old = pre ++ v :: post ∧ u ∈ pre) :
    Replay edge old (trim test old) goal := by
  constructor
  · exact trim_sublist test old
  · exact mem_trim_intro goalIn ((correct _).mpr (Or.inl rfl))
  · intro v hv u use
    obtain ⟨hvOld, hvTest⟩ := mem_trim_elim hv
    obtain ⟨pre, post, split, hu⟩ := oldOrder v hvOld u use
    have huOld : u ∈ old := split ▸ mem_append_left pre (v :: post) hu
    exact mem_trim_intro huOld ((correct _).mpr (cone_prerequisite_closed ((correct _).mp hvTest) use))
  · intro v hv u use
    obtain ⟨hvOld, hvTest⟩ := mem_trim_elim hv
    obtain ⟨pre, post, split, hu⟩ := oldOrder v hvOld u use
    have huTest := (correct _).mpr (cone_prerequisite_closed ((correct _).mp hvTest) use)
    refine ⟨trim test pre, trim test post, ?_, mem_trim_intro hu huTest⟩
    rw [split, trim_append, trim_keep test v post hvTest]

/-- If there is no ordered replay avoiding the occurrence, it has a
    positive path to the goal. No failed search is used as nonexistence. -/
theorem actual_path_of_no_replay (edge : V → V → Prop) (old : List V) (goal u : V)
    (test : V → Bool)
    (correct : ∀ v, test v = true ↔ InCone edge goal v)
    (goalIn : goal ∈ old)
    (oldOrder : ∀ v, v ∈ old → ∀ w, edge w v →
      ∃ pre post, old = pre ++ v :: post ∧ w ∈ pre)
    (notGoal : u ≠ goal)
    (none : ¬ ∃ kept, Replay edge old kept goal ∧ u ∉ kept) :
    Path edge u goal := by
  cases value : test u with
  | false =>
    exfalso
    refine none ⟨trim test old, filtered_ordered_cone edge old goal test correct goalIn oldOrder, ?_⟩
    intro hu
    have ht := (mem_trim_elim hu).2
    rw [value] at ht
    contradiction
  | true =>
    cases (correct _).mp value with
    | inl eq => exact False.elim (notGoal eq)
    | inr p => exact p

#print axioms filtered_ordered_cone
#print axioms actual_path_of_no_replay
end M0Replay

namespace M0Replay
variable {V : Type}

def anyRow (p : V → Bool) : List V → Bool
  | [] => false
  | v :: vs => match p v with
    | true => true
    | false => anyRow p vs

theorem anyRow_exact (p : V → Bool) (xs : List V) :
    anyRow p xs = true ↔ ∃ v, v ∈ xs ∧ p v = true := by
  induction xs with
  | nil =>
    constructor
    · intro h; cases h
    · intro h; obtain ⟨_, e, _⟩ := h; nomatch e
  | cons v vs ih =>
    change (match p v with | true => true | false => anyRow p vs) = true ↔
      ∃ w, w ∈ v :: vs ∧ p w = true
    cases value : p v with
    | true =>
      exact ⟨fun _ => ⟨v, .head _, value⟩, fun _ => rfl⟩
    | false =>
      constructor
      · intro h
        obtain ⟨w, wm, wh⟩ := ih.mp h
        exact ⟨w, .tail _ wm, wh⟩
      · intro h
        obtain ⟨w, wm, wh⟩ := h
        cases wm with
        | head _ => rw [value] at wh; cases wh
        | tail _ ht => exact ih.mpr ⟨w, ht, wh⟩

inductive SizedPath (edge : V → V → Prop) : Nat → V → V → Prop where
  | here : SizedPath edge 0 a a
  | step : edge a b → SizedPath edge n b c → SizedPath edge (n+1) a c

theorem sized_of_path {edge : V → V → Prop} {a b : V} (p : Path edge a b) :
    ∃ n, SizedPath edge n a b := by
  induction p with
  | one e => exact ⟨1, .step e .here⟩
  | prepend e _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n+1, .step e hn⟩

theorem cone_of_sized {edge : V → V → Prop} {n : Nat} {a b : V}
    (p : SizedPath edge n a b) : InCone edge b a := by
  induction p with
  | here => exact .inl rfl
  | step e _ ih => exact cone_prerequisite_closed ih e

theorem size_le_rank_gap {edge : V → V → Prop} (rank : V → Nat)
    (strict : ∀ {a b}, edge a b → rank a < rank b)
    {n : Nat} {a b : V} (p : SizedPath edge n a b) : rank a + n ≤ rank b := by
  induction p with
  | here => exact Nat.le_refl _
  | @step a i n b e _ ih =>
    change (rank a + n).succ ≤ rank b
    rw [← Nat.succ_add]
    exact Nat.le_trans (Nat.add_le_add_right (strict e) n) ih

def reachBy [DecidableEq V] (succ : V → List V) (goal : V) : Nat → V → Bool
  | 0, v => decide (v = goal)
  | k+1, v => if v = goal then true else anyRow (reachBy succ goal k) (succ v)

theorem search_correct [DecidableEq V] (edge : V → V → Prop) (succ : V → List V)
    (complete : ∀ u v, v ∈ succ u ↔ edge u v) (goal : V) (k : Nat) (v : V) :
    reachBy succ goal k v = true ↔ ∃ n, n ≤ k ∧ SizedPath edge n v goal := by
  induction k generalizing v with
  | zero =>
    constructor
    · intro h
      change decide (v = goal) = true at h
      have e := of_decide_eq_true h
      subst v
      exact ⟨0, Nat.le_refl _, .here⟩
    · intro h
      obtain ⟨n, len, p⟩ := h
      cases n with
      | zero => cases p; exact decide_eq_true rfl
      | succ _ => cases len
  | succ k ih =>
    change (if v = goal then true else anyRow (reachBy succ goal k) (succ v)) = true ↔ _
    by_cases eq : v = goal
    · rw [if_pos eq]
      subst v
      exact ⟨fun _ => ⟨0, Nat.zero_le _, .here⟩, fun _ => rfl⟩
    · rw [if_neg eq]
      constructor
      · intro h
        obtain ⟨w, hw, done⟩ := (anyRow_exact _ _).mp h
        obtain ⟨n, hn, p⟩ := (ih w).mp done
        exact ⟨n+1, Nat.succ_le_succ hn, .step ((complete _ _).mp hw) p⟩
      · intro h
        obtain ⟨n, hn, p⟩ := h
        cases p with
        | here => exact False.elim (eq rfl)
        | @step a w l b e p =>
          exact (anyRow_exact _ _).mpr
            ⟨w, (complete _ _).mpr e, (ih w).mpr ⟨l, Nat.le_of_succ_le_succ hn, p⟩⟩

theorem ranked_finite_search [DecidableEq V] (edge : V → V → Prop) (succ : V → List V)
    (complete : ∀ u v, v ∈ succ u ↔ edge u v) (rank : V → Nat)
    (strict : ∀ {a b}, edge a b → rank a < rank b) (goal v : V) :
    reachBy succ goal (rank goal) v = true ↔ InCone edge goal v := by
  constructor
  · intro h
    obtain ⟨_, _, p⟩ := (search_correct edge succ complete goal _ v).mp h
    exact cone_of_sized p
  · intro h
    apply (search_correct edge succ complete goal _ v).mpr
    cases h with
    | inl equal => subst v; exact ⟨0, Nat.zero_le _, .here⟩
    | inr p =>
      obtain ⟨n, pn⟩ := sized_of_path p
      exact ⟨n, Nat.le_trans (Nat.le_add_left n (rank v)) (size_le_rank_gap rank strict pn), pn⟩

#print axioms ranked_finite_search
end M0Replay

namespace M0Replay
variable {V : Type}

/-- The two cases partition erasure itself. The actual path in the
    second branch is obtained from finite ordered replay, not from EM. -/
theorem dichotomy [DecidableEq V] (edge : V → V → Prop) (succ : V → List V)
    (complete : ∀ u v, v ∈ succ u ↔ edge u v) (rank : V → Nat)
    (strict : ∀ {a b}, edge a b → rank a < rank b)
    (old : List V) (goal u : V) (goalIn : goal ∈ old) (notGoal : u ≠ goal)
    (oldOrder : ∀ v, v ∈ old → ∀ w, edge w v →
      ∃ pre post, old = pre ++ v :: post ∧ w ∈ pre)
    (erases : Prop) (split : erases ∨ ¬ erases)
    (replayErases : (∃ kept, Replay edge old kept goal ∧ u ∉ kept) → erases) :
    erases ∨ (¬ erases ∧ Path edge u goal) := by
  cases split with
  | inl e => exact .inl e
  | inr no =>
    refine .inr ⟨no, actual_path_of_no_replay edge old goal u
      (reachBy succ goal (rank goal)) (ranked_finite_search edge succ complete rank strict goal)
      goalIn oldOrder notGoal ?_⟩
    exact fun h => no (replayErases h)

#print axioms dichotomy
end M0Replay

namespace M0Replay
variable {V : Type}

/-- The same partition also handles a use identified with the final
    rule row itself: its reflexive support is recorded separately. -/
theorem dichotomy_including_goal [DecidableEq V] (edge : V → V → Prop) (succ : V → List V)
    (complete : ∀ u v, v ∈ succ u ↔ edge u v) (rank : V → Nat)
    (strict : ∀ {a b}, edge a b → rank a < rank b)
    (old : List V) (goal u : V) (goalIn : goal ∈ old)
    (oldOrder : ∀ v, v ∈ old → ∀ w, edge w v →
      ∃ pre post, old = pre ++ v :: post ∧ w ∈ pre)
    (erases : Prop) (split : erases ∨ ¬ erases)
    (replayErases : (∃ kept, Replay edge old kept goal ∧ u ∉ kept) → erases) :
    erases ∨ (¬ erases ∧ InCone edge goal u) := by
  by_cases same : u = goal
  · cases split with
    | inl yes => exact .inl yes
    | inr no => exact .inr ⟨no, .inl same⟩
  · cases dichotomy edge succ complete rank strict old goal u goalIn same oldOrder
      erases split replayErases with
    | inl e => exact .inl e
    | inr h => exact .inr ⟨h.1, .inr h.2⟩

#print axioms dichotomy_including_goal
end M0Replay

namespace M0Replay
variable {V : Type}

/-- All occurrences outside the backward support can be omitted together:
    the replay is the same filtered sequence, not a sequence of independent
    replacements potentially reintroducing a previously omitted occurrence. -/
theorem simultaneous_omission [DecidableEq V]
    (edge : V → V → Prop) (succ : V → List V)
    (complete : ∀ u v, v ∈ succ u ↔ edge u v) (rank : V → Nat)
    (strict : ∀ {a b}, edge a b → rank a < rank b)
    (old : List V) (goal : V) (goalIn : goal ∈ old)
    (oldOrder : ∀ v, v ∈ old → ∀ w, edge w v →
      ∃ pre post, old = pre ++ v :: post ∧ w ∈ pre)
    (discarded : V → Prop) (notInCone : ∀ u, discarded u → ¬ InCone edge goal u) :
    ∃ kept, Replay edge old kept goal ∧ ∀ u, discarded u → u ∉ kept := by
  let test := reachBy succ goal (rank goal)
  have cert := ranked_finite_search edge succ complete rank strict goal
  refine ⟨trim test old, filtered_ordered_cone edge old goal test cert goalIn oldOrder, ?_⟩
  intro u removed stillThere
  exact notInCone u removed ((cert u).mp (mem_trim_elim stillThere).2)

#print axioms simultaneous_omission
end M0Replay
