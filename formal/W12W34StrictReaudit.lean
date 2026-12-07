import ConnectionsEightFiveToTwelveClosure
import ConnectionsElevenToFifteenAudit
import ConnectionFourteenMotionAndThirtyFourClosure

namespace WaslFasl.W12W34StrictReaudit

open WaslFasl.ConnectionsEightFiveToTwelveClosure.W12

/-- Exhaustively naming the five W12 readings does not itself rule out an
intrinsic existential-potency reading.  The blocking field used by the current
positive closure therefore needs an independent derivation. -/
theorem w12_classification_alone_allows_intrinsic_existence_potency :
    ∃ viable : Reading → Prop,
      viable .appearancePotency ∧
      viable .modalSecondIntention ∧
      viable .intrinsicExistencePotency := by
  refine ⟨fun r => r = .appearancePotency ∨ r = .modalSecondIntention ∨
                    r = .intrinsicExistencePotency, ?_, ?_, ?_⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- The same logical materials also leave the external existential-potency
reading viable unless its dedicated blocking premise is proved. -/
theorem w12_classification_alone_allows_external_existence_potency :
    ∃ viable : Reading → Prop,
      viable .appearancePotency ∧
      viable .externalExistencePotency := by
  refine ⟨fun r => r = .appearancePotency ∨ r = .externalExistencePotency,
    Or.inl rfl, Or.inr rfl⟩

/-- The existing W34 theorem is definitional after RealTime is abbreviated to
Flow.  This records the exact source of that equality. -/
theorem w34_existing_identity_is_definitional {Flow : Type} (flow : Flow) :
    (flow : WaslFasl.ConnectionFourteenMotionAndThirtyFourClosure.RealTime Flow) = flow :=
  rfl

/-- A real-time assignment is not forced to be identical to the flow merely by
having the same carrier type.  The identity needs the manuscript's independent
constitutive bridge rather than an abbreviation that already identifies them. -/
theorem a_time_assignment_need_not_be_identical_to_flow :
    ∃ realTimeOf : Bool → Bool, realTimeOf false ≠ false := by
  refine ⟨fun b => !b, ?_⟩
  decide

#print axioms w12_classification_alone_allows_intrinsic_existence_potency
#print axioms w12_classification_alone_allows_external_existence_potency
#print axioms w34_existing_identity_is_definitional
#print axioms a_time_assignment_need_not_be_identical_to_flow

end WaslFasl.W12W34StrictReaudit
