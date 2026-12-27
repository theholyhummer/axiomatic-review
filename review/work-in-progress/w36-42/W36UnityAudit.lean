-- Distinct carriers may participate in one aspect. Numerical identity
-- of their bearer-specific realizations is a different matter.
def commonConcept (_ : Bool) : Bool := true
def carrierOf (r : Bool) : Bool := r
theorem same_concept_distinct_carriers :
  commonConcept false = commonConcept true ∧
  carrierOf false ≠ carrierOf true :=
  ⟨rfl, fun h => Bool.noConfusion h⟩
theorem no_identity_from_common_predicate :
  ¬ (∀ a b : Bool, commonConcept a = commonConcept b → a = b) :=
  fun h => Bool.noConfusion (h false true rfl)
theorem realization_identity_implies_carrier_identity {R C : Type}
  (bearer : R → C) {x y : R} (same : x = y) : bearer x = bearer y :=
  congrArg bearer same
theorem distinct_carriers_distinct_realizations {R C : Type}
  (bearer : R → C) {x y : R} (diff : bearer x ≠ bearer y) : x ≠ y :=
  fun same => diff (congrArg bearer same)
-- Single shared related object and distinct participants are consistent.
def relates (_a : Bool) (object : Bool) : Prop := object = true
theorem shared_object_not_identical_participants :
   relates false true ∧ relates true true ∧ ((false : Bool) ≠ true) :=
   ⟨rfl,rfl,fun h => Bool.noConfusion h⟩
#print axioms same_concept_distinct_carriers
#print axioms no_identity_from_common_predicate
#print axioms realization_identity_implies_carrier_identity
#print axioms distinct_carriers_distinct_realizations
#print axioms shared_object_not_identical_participants
