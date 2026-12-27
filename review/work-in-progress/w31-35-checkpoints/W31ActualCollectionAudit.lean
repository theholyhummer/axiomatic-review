namespace W31ActualCollectionAudit
-- Same actual field, individually distinguishable acts. Subject and predicates
-- have exact extensions; no pair of contradictory predicates is asserted.
def actual (_ : Nat) : Prop := True
def whole (n : Nat) : Prop := actual n
theorem allIndividuallyActual : ∀ n : Nat, whole n := fun _ => True.intro
theorem sameFieldDistinct : ∀ n : Nat, ∃ m : Nat, whole m ∧ m ≠ n := by
  intro n
  exact ⟨n+1,True.intro,Nat.ne_of_gt (Nat.lt_succ_self n)⟩
inductive Codes where
  | nil
  | cons (n : Nat) (xs : Codes)
inductive Member : Nat → Codes → Prop where
  | head {n : Nat} {xs : Codes} : Member n (.cons n xs)
  | tail {n x : Nat} {xs : Codes} : Member n xs → Member n (.cons x xs)
theorem finiteListHasBound : ∀ xs : Codes, ∃ b : Nat, ∀ n, Member n xs → n < b := by
  intro xs
  induction xs with
  | nil =>
    exact ⟨0, fun _ h => nomatch h⟩
  | cons x xs ih =>
    obtain ⟨b,hb⟩ := ih
    refine ⟨(x+1)+b, ?_⟩
    intro n hn
    cases hn with
    | head =>
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self x) (Nat.le_add_right (x+1) b)
    | tail h =>
      exact Nat.lt_of_lt_of_le (hb n h) (Nat.le_add_left b (x+1))
theorem actualFieldNotFinitelyEnumerated : ∀ xs : Codes, ∃ n : Nat, whole n ∧ ¬ Member n xs := by
  intro xs
  obtain ⟨b,hb⟩ := finiteListHasBound xs
  refine ⟨b,True.intro,?_⟩
  intro hn
  exact Nat.lt_irrefl b (hb b hn)
theorem determinateWholeDoesNotEntailFinite :
    (∀ n : Nat, whole n) ∧ (∀ xs : Codes, ∃ n : Nat, whole n ∧ ¬ Member n xs) :=
      ⟨allIndividuallyActual,actualFieldNotFinitelyEnumerated⟩
theorem noContradiction : ∀ n : Nat, ¬ (whole n ∧ ¬ whole n) :=
  fun _ h => h.2 h.1
-- A single persistent subject can have infinitely many compatible actual predicates.
def compatiblePredicate (i : Nat) (_subject : Unit) : Prop := i = i
theorem everyCompatiblePredicate : ∀ i : Nat, compatiblePredicate i () := fun _ => rfl
-- If distinct acts at one same occurrence are mutually exclusive, the extra
-- premise yields at most one there. That premise is not mere field identity.
theorem mutualExclusionAtOccurrence
    {A : Type} [DecidableEq A] (present : A → Prop)
    (excl : ∀ a b, a ≠ b → ¬ (present a ∧ present b))
    {x y : A} (hx : present x) (hy : present y) : x = y := by
  match decEq x y with
  | isTrue h => exact h
  | isFalse h => exact False.elim (excl x y h ⟨hx,hy⟩)
#print axioms allIndividuallyActual
#print axioms sameFieldDistinct
#print axioms finiteListHasBound
#print axioms actualFieldNotFinitelyEnumerated
#print axioms determinateWholeDoesNotEntailFinite
#print axioms noContradiction
#print axioms everyCompatiblePredicate
#print axioms mutualExclusionAtOccurrence
end W31ActualCollectionAudit
