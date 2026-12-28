import Init
set_option autoImplicit false
namespace ReligionAndEmpiricismAudit
-- These are local entailment checks only. They do not establish the possible
-- metaphysical independence of all religious or material sources.
structure ReligiousAssessment where
  commandOccurred : Bool
  creator : Bool
  ownsDescriptively : Bool
  penaltyOccurs : Bool
  rightToCommand : Bool
def a : ReligiousAssessment := ⟨true,true,true,true,true⟩
def b : ReligiousAssessment := ⟨true,true,true,true,false⟩
theorem sameDescription : a.commandOccurred=b.commandOccurred ∧ a.creator=b.creator ∧ a.ownsDescriptively=b.ownsDescriptively ∧ a.penaltyOccurs=b.penaltyOccurs := by decide
theorem differenceOfNorm : a.rightToCommand ≠ b.rightToCommand := by decide
theorem noEntailmentFromDescription :
    ¬ (∀ x : ReligiousAssessment, x.commandOccurred=true → x.creator=true → x.ownsDescriptively=true → x.penaltyOccurs=true → x.rightToCommand=true) := by
  intro h
  have bad := h b rfl rfl rfl rfl
  cases bad
structure Revelation where
  normTrue : Bool
  reportTrue : Bool
  groundInCommand : Bool
def rev1 : Revelation := ⟨true,true,true⟩
def rev2 : Revelation := ⟨true,true,false⟩
theorem sameTruthDifferentClaimedGround :
  rev1.normTrue=rev2.normTrue ∧ rev1.reportTrue=rev2.reportTrue ∧ rev1.groundInCommand≠rev2.groundInCommand := by decide
theorem conditionalIdentity (obligation command : Prop) (h : obligation = command) (c : command) : obligation := by rw [h]; exact c
theorem strictCycle (r : Nat → Nat → Prop)
  (trans : ∀ x y z, r x y → r y z → r x z)
  (irref : ∀ x, ¬ r x x) (x y : Nat) (h : r x y) (k : r y x) : False := irref x (trans x y x h k)
-- Actual observable domain restricted here to finite two-member witness.
inductive Phenomenon where | seen | unexamined deriving DecidableEq
def observation : Phenomenon → Bool | .seen => true | .unexamined => true
def modelA : Phenomenon → Bool | .seen => true | .unexamined => true
def modelB : Phenomenon → Bool | .seen => true | .unexamined => false
def adequately (model : Phenomenon → Bool) : Prop := ∀ x : Phenomenon, model x=observation x
theorem observedAgreement : modelA .seen = modelB .seen := rfl
theorem adequatelyA : adequately modelA := by intro x; cases x <;> rfl
theorem inadequatelyB : ¬ adequately modelB := by
  intro h; have bad := h .unexamined; cases bad
theorem completeObservation (model : Phenomenon → Bool) (h : model .seen=observation .seen) (k : model .unexamined=observation .unexamined) : adequately model := by
  intro x; cases x; exact h; exact k
structure Attitude where
  believesAdequacy : Bool
  committedProgram : Bool
  followsLocalRule : Bool
def accepted (x : Attitude) : Prop := x.believesAdequacy=true ∧ x.committedProgram=true
theorem acceptanceImpliesBelief (x : Attitude) (h : accepted x) : x.believesAdequacy=true := h.1
theorem localWithoutBelief : ∃ x : Attitude, x.followsLocalRule=true ∧ ¬ accepted x := by
  refine ⟨⟨false,true,true⟩,rfl,?_⟩
  intro h
  cases h.1
#print axioms sameDescription
#print axioms differenceOfNorm
#print axioms noEntailmentFromDescription
#print axioms sameTruthDifferentClaimedGround
#print axioms conditionalIdentity
#print axioms strictCycle
#print axioms observedAgreement
#print axioms adequatelyA
#print axioms inadequatelyB
#print axioms completeObservation
#print axioms acceptanceImpliesBelief
#print axioms localWithoutBelief
end ReligionAndEmpiricismAudit
