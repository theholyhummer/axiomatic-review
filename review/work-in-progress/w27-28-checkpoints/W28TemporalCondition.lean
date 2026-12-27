namespace W28TemporalCondition
-- A condition with time of fulfillment s has been fulfilled by t iff s ≤ t.
-- This is not the assertion that fulfillment alone causes an appearance.
def fulfilledBy (s t : Nat) : Prop := s ≤ t
def obligatoryCondition (appearance : Nat → Prop) (s : Nat) : Prop :=
  ∀ t, appearance t → fulfilledBy s t
theorem noAppearanceBeforeItsCondition (appearance : Nat → Prop) (s t : Nat)
    (h : obligatoryCondition appearance s) (earlier : t < s) : ¬ appearance t := by
  intro a
  exact Nat.not_le_of_lt earlier (h t a)
theorem appearanceAtOrAfterCondition (appearance : Nat → Prop) (s t : Nat)
    (h : obligatoryCondition appearance s) (a : appearance t) : s < t ∨ s = t := by
  exact Nat.lt_or_eq_of_le (h t a)
theorem noAppearanceBeforeAnyCondition (appearance : Nat → Prop)
    (conditions : List Nat) (h : ∀ s, s ∈ conditions → obligatoryCondition appearance s)
    (t : Nat) (a : appearance t) :
      ∀ s, s ∈ conditions → s ≤ t := by
  intro s mem
  exact h s mem t a
-- Necessary fulfillment does not fix the exact appearance time.
def laterAppearance (t : Nat) : Prop := 2 ≤ t
theorem oneConditionAllowsDifferentAppearanceTimes :
    obligatoryCondition laterAppearance 1 ∧ laterAppearance 2 ∧ laterAppearance 3 := by
  refine ⟨?_, Nat.le_refl 2, Nat.le_succ 2⟩
  intro t h
  exact Nat.le_trans (by decide : 1 ≤ 2) h
#print axioms noAppearanceBeforeItsCondition
#print axioms appearanceAtOrAfterCondition
#print axioms noAppearanceBeforeAnyCondition
#print axioms oneConditionAllowsDifferentAppearanceTimes
end W28TemporalCondition