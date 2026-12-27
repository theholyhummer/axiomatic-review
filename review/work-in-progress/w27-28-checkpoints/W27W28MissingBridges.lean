namespace W27W28MissingBridges
inductive Flux where | a | b deriving DecidableEq
inductive Resource where | r1 | r2 deriving DecidableEq
inductive Predicate where | existence | commonForm deriving DecidableEq
open Flux Resource Predicate
-- Identity of actual occurrences is injective (W25/t16).
def occurrenceId (x : Flux) : Flux := x
theorem numericalIdentityInjective : ∀ x y, occurrenceId x = occurrenceId y → x = y := by
  intro x y h; exact h
-- The first-concept essence relation and the actual occurrence may be different tracks.
def essential : Predicate → Flux → Prop
  | existence, _ => False
  | commonForm, _ => True
theorem existenceNotInEssence : ∀ x, ¬ essential existence x := by
  intro x h; exact h
theorem numericalDistinctionWithCommonEssence :
    a ≠ b ∧ (∀ x, ¬ essential existence x) ∧
    ∃ p : Predicate, essential p a ∧ essential p b := by
  constructor
  · intro h; cases h
  constructor
  · exact existenceNotInEssence
  · exact ⟨commonForm, trivial, trivial⟩
-- A second valuation: distinct determinate occurrences exist in every resource.
-- It tests the missing converse from numerical/local determination to universal nonnecessity.
def persistent (_ : Flux) (_ : Resource) : Prop := True
def necessary (x : Flux) : Prop := ∀ r : Resource, persistent x r
theorem distinctLocallyDeterminedYetNecessary :
    a ≠ b ∧ (∀ x y, occurrenceId x = occurrenceId y → x = y) ∧
    necessary a ∧ necessary b := by
  refine ⟨?_, numericalIdentityInjective, ?_, ?_⟩
  · intro h; cases h
  · intro r; trivial
  · intro r; trivial
-- Both cases have the same recipient, condition and intended act.
-- Different actual efficient sources realize different individual rates.
inductive Effector where | first | second deriving DecidableEq
def recipient (_ : Effector) : Unit := ()
def incoming (_ : Effector) : Unit := ()
def condition (_ : Effector) : Prop := True
def appearance (_ : Effector) : Prop := True
def rate : Effector → Nat
  | .first => 1
  | .second => 2
theorem conditionNecessaryForAppearance :
    ∀ a, appearance a → condition a := by
  intro a _; trivial
theorem sameRecipientConditionAndIncomingDifferentRate :
    recipient .first = recipient .second ∧ incoming .first = incoming .second ∧
    condition .first ∧ condition .second ∧ appearance .first ∧ appearance .second ∧
    rate .first ≠ rate .second := by
  exact ⟨rfl, rfl, trivial, trivial, trivial, trivial, by decide⟩
theorem noRateTransferFromTheseThreeFactors :
    ¬ (∀ a b, recipient a = recipient b → incoming a = incoming b →
      condition a → condition b → rate a = rate b) := by
  intro h
  have h' := h Effector.first Effector.second rfl rfl trivial trivial
  contradiction
#print axioms numericalIdentityInjective
#print axioms existenceNotInEssence
#print axioms numericalDistinctionWithCommonEssence
#print axioms distinctLocallyDeterminedYetNecessary
#print axioms conditionNecessaryForAppearance
#print axioms sameRecipientConditionAndIncomingDifferentRate
#print axioms noRateTransferFromTheseThreeFactors
end W27W28MissingBridges