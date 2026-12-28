-- The finite structures here check inference patterns only; they are not proofs
-- of empirical equivalence or unrestricted causal independence.
inductive Content where | individual | universal deriving DecidableEq
inductive State where | first | second deriving DecidableEq
def sensory : State → Bool := fun _ => true
def judged : State → Content
  | .first => .individual
  | .second => .universal
theorem sameSensoryDifferingContent :
    sensory .first = sensory .second ∧ judged .first ≠ judged .second := by decide

def requiredForOccurrence (S X : Prop) := X → S
def suppliesGround (S G : Prop) := S → G
theorem requirementDoesNotEntailSufficiency :
    ∃ S X G : Prop, requiredForOccurrence S X ∧ ¬ suppliesGround S G ∧ X := by
  refine ⟨True, True, False, ?_, ?_, trivial⟩
  · exact fun _ => trivial
  · exact fun h => h trivial

def target : State → Bool
  | .first => true
  | .second => false
theorem sameStimulusDifferingTarget :
    sensory .first = sensory .second ∧ target .first ≠ target .second := by decide

def observed (n : Nat) := n < 3
def A (_ : Nat) := True
def B (n : Nat) := n < 3
theorem finiteEvidenceUnderdetermines :
    (∀ n, observed n → (A n ∧ B n)) ∧ A 3 ∧ ¬ B 3 := by
  refine ⟨?_, trivial, by unfold B; decide⟩
  intro n h
  exact ⟨trivial,h⟩

inductive Object where | a | b deriving DecidableEq
def quality (_ : Object) := true
theorem sharedQualityNotIdentity :
    quality .a = quality .b ∧ Object.a ≠ Object.b := by decide

theorem exactRankCondition (E S : Prop) (h : E) (hs : ¬ S) :
    ¬ (E → S) := fun k => hs (k h)
theorem causalRequirementConsistentWithDifferentGround :
    ∃ E S G : Prop, (E → S) ∧ E ∧ ¬ (S → G) := by
  refine ⟨True, True, False, fun _ => trivial,trivial,fun h => h trivial⟩

#print axioms sameSensoryDifferingContent
#print axioms requirementDoesNotEntailSufficiency
#print axioms sameStimulusDifferingTarget
#print axioms finiteEvidenceUnderdetermines
#print axioms sharedQualityNotIdentity
#print axioms exactRankCondition
#print axioms causalRequirementConsistentWithDifferentGround
