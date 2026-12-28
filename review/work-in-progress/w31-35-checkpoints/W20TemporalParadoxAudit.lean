import Lean
def Earlier (m n : Nat) := n < m
def At (i t : Nat) := i = t
def FirstAt (P : Nat → Prop) (n : Nat) := P n ∧ ∀ m, Earlier m n → ¬ P m
theorem everyIndividualFirst (i : Nat) : FirstAt (At i) i := by
  refine ⟨rfl, ?_⟩
  intro m h e
  subst m
  exact (Nat.lt_irrefl i) h
theorem noFirstAll : ¬ ∃ n, FirstAt (fun _ => True) n := by
  rintro ⟨n, _, h⟩
  exact h (n+1) (Nat.lt_succ_self n) trivial
theorem tailStep (n m : Nat) : n ≤ m ↔ m = n ∨ n+1 ≤ m := by
  constructor
  · intro h
    cases Nat.eq_or_lt_of_le h with
    | inl e => exact Or.inl e.symm
    | inr h' => exact Or.inr h'
  · intro h
    cases h with
    | inl e => subst m; exact Nat.le_refl _
    | inr h' => exact Nat.le_trans (Nat.le_succ n) h'
theorem noNegativeLaw (P : Nat → Prop) : ¬ (∀ n, P n ↔ ∀ k, Earlier k n → ¬ P k) := by
  intro law
  have none : ∀ n, ¬ P n := by
    intro n hn
    have hmore := (law n).mp hn
    have hs : P (n+1) := (law (n+1)).mpr (by
      intro k hk
      exact hmore k (Nat.lt_trans (Nat.lt_succ_self n) hk))
    exact hmore (n+1) (Nat.lt_succ_self n) hs
  exact none 0 ((law 0).mpr (fun k _ => none k))
theorem positiveLawAll : ∀ n : Nat, True ↔ ∀ k : Nat, Earlier k n → True := by
  intro n
  exact ⟨fun _ _ _ => trivial, fun _ => trivial⟩
theorem positiveLawNone : ∀ n : Nat, False ↔ ∀ k : Nat, Earlier k n → False := by
  intro n
  exact ⟨fun h _ _ => h, fun h => h (n+1) (Nat.lt_succ_self n)⟩
theorem noRelay (r : Nat → Nat) (same : ∀ n, r n = r (n+1)) (prior : ∀ n, n < r n) : False := by
  have const : ∀ n, r n = r 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [← same n, ih]
  have hp := prior (r 0)
  rw [const (r 0)] at hp
  exact (Nat.lt_irrefl _) hp
#print axioms everyIndividualFirst
#print axioms noFirstAll
#print axioms tailStep
#print axioms noNegativeLaw
#print axioms positiveLawAll
#print axioms positiveLawNone
#print axioms noRelay
