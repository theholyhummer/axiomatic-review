namespace W35PatternLawAudit
structure Resource where
  genericPotential : Bool
  specificTargetInPotential : Bool
  appearanceActual : Bool
  externalChoice : Bool
  distinguishingActual : Bool
def targetReadiness (r : Resource) : Prop := r.specificTargetInPotential = true
def actualSpecificAppearance (r : Resource) : Prop :=
  r.appearanceActual = true ∧ r.distinguishingActual = true
def actualOfThisSpecificPotential (r : Resource) : Prop :=
  targetReadiness r ∧ actualSpecificAppearance r
-- W18 t10*/42: target-specific readiness, not mere generic availability.
theorem patternInTargetSpecificPotential {r : Resource}
    (h : actualOfThisSpecificPotential r) : targetReadiness r := h.1
-- Mere generic potential + actual distinguished appearance does not entail
-- the antecedent predicate. One must identify this actual motion's own potency.
theorem genericNotEnough :
  ∃ r : Resource, r.genericPotential = true ∧ actualSpecificAppearance r ∧
   r.externalChoice = true ∧ ¬ targetReadiness r := by
  refine ⟨⟨true,false,true,true,true⟩,rfl,⟨rfl,rfl⟩,rfl,?_⟩
  intro h; nomatch h
-- A specific readiness can coexist with external selection.
theorem externalChoiceCompatible :
  ∃ r : Resource, actualOfThisSpecificPotential r ∧ r.externalChoice = true :=
  ⟨⟨true,true,true,true,true⟩,⟨rfl,⟨rfl,rfl⟩⟩,rfl⟩
-- Necessary attribution to this very pattern's actualization does not entail
-- sufficiency of its specific readiness for the appearance.
theorem associationNecessary {r : Resource} (h : actualOfThisSpecificPotential r)
    : ¬ (actualOfThisSpecificPotential r ∧ ¬ targetReadiness r) :=
  fun h' => h'.2 h.1
theorem readinessNotSufficient :
  ∃ r : Resource, targetReadiness r ∧ ¬ actualSpecificAppearance r := by
  refine ⟨⟨true,true,false,false,false⟩,rfl,?_⟩
  intro h;nomatch h.1
-- Two possible distinct targets may belong to the same receptive field.
def admissibleTarget (n : Nat) : Prop := n = 0 ∨ n = 1
theorem manyAdmissibleTargets : admissibleTarget 0 ∧ admissibleTarget 1 ∧ (0:Nat) ≠ 1 :=
  ⟨Or.inl rfl,Or.inr rfl,by decide⟩
-- Two outcomes are possible across resources with a common admissible target field;
-- this is not a probability distribution or a claim of stochastic physics.
def realized (r : Bool) : Nat := if r then 0 else 1
theorem twoOutcomeWitness :
    (admissibleTarget (realized true) ∧ admissibleTarget (realized false)) ∧
    realized true ≠ realized false := ⟨manyAdmissibleTargets.1, manyAdmissibleTargets.2.1⟩ |> fun h => ⟨h,manyAdmissibleTargets.2.2⟩
-- Disclosure's original W35 t12: a visible predicate is eligible for
-- attribution. Removing all eligibility while preserving that very appearance
-- gives a contradiction in the same rank, not temporal immortality.
def appearance (_ : Unit) : Prop := True
def disclosed (r : Bool) : Prop := r = true
theorem noAbsoluteRemovalWithPreservedAppearance
  (r : Bool) (law : appearance () → disclosed r) : ¬ disclosed r → ¬ appearance () :=
  fun hn ha => hn (law ha)
-- A local removal in a resource is compatible with another disclosed resource.
theorem localLoss :
  ∃ r s : Bool, ¬ disclosed r ∧ disclosed s := by
  refine ⟨false,true,?_,rfl⟩
  intro h; nomatch h
#print axioms patternInTargetSpecificPotential
#print axioms genericNotEnough
#print axioms externalChoiceCompatible
#print axioms associationNecessary
#print axioms readinessNotSufficient
#print axioms manyAdmissibleTargets
#print axioms twoOutcomeWitness
#print axioms noAbsoluteRemovalWithPreservedAppearance
#print axioms localLoss
end W35PatternLawAudit
