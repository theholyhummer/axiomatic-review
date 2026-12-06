import BookProofs
import Q5Q23InternalClosure

namespace WaslFasl.Q7Q74FullClosure

theorem criterion_cannot_be_constituted_by_total_awareness
    {A : Type} (prior : A → A → Prop)
    (irrefl : ∀ a, ¬ prior a a)
    (trans : ∀ a b c, prior a b → prior b c → prior a c)
    (criterion judgment total : A)
    (criterionPriorJudgment : prior criterion judgment)
    (judgmentPriorTotal : prior judgment total) :
    ¬ prior total criterion := by
  intro totalPriorCriterion
  have criterionPriorTotal : prior criterion total :=
    trans criterion judgment total criterionPriorJudgment judgmentPriorTotal
  exact irrefl criterion
    (trans criterion total criterion criterionPriorTotal totalPriorCriterion)

theorem completed_inherence_certificate_reaches_terminal_bearer
    {Object : Type} {basis : Object → Prop} {supports : Object → Object → Prop}
    {target : Object}
    (completed :
      WaslFasl.InternalQ5Q23Closure.Q5.CompleteConstitutiveGround
        basis supports target)
    (basisIsTerminal : ∀ b, basis b → ∀ y, ¬ supports y b) :
    ∃ b, basis b ∧ ∀ y, ¬ supports y b := by
  obtain ⟨b, hb⟩ :=
    WaslFasl.InternalQ5Q23Closure.Q5.complete_constitutive_ground_has_basis completed
  exact ⟨b, hb, basisIsTerminal b hb⟩

theorem completed_actual_accident_has_selfstanding_basis
    {Object : Type} {selfStanding : Object → Prop}
    {inheresIn : Object → Object → Prop} {accident : Object}
    (completed :
      WaslFasl.InternalQ5Q23Closure.Q5.CompleteConstitutiveGround
        selfStanding inheresIn accident) :
    ∃ bearer, selfStanding bearer :=
  WaslFasl.InternalQ5Q23Closure.Q5.complete_constitutive_ground_has_basis completed

#print axioms criterion_cannot_be_constituted_by_total_awareness
#print axioms completed_inherence_certificate_reaches_terminal_bearer
#print axioms completed_actual_accident_has_selfstanding_basis

end WaslFasl.Q7Q74FullClosure
