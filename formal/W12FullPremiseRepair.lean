import ConnectionsEightFiveToTwelveClosure

namespace WaslFasl.W12FullPremiseRepair

open WaslFasl.ConnectionsEightFiveToTwelveClosure

abbrev Reading := W12.Reading
abbrev PotencyReading := W12.PotencyReading

/-- Primitive W12 materials separated from the conclusions they support.
essenceNeutral is the manuscript T10 M1 boundary
appearanceCounterexample is M12
noDirection is the T7 boundary for an empty untyped expression. -/
structure FullPremises where
  viable : Reading → Prop
  appearanceViable : viable .appearancePotency
  modalJudgmentViable : viable .modalSecondIntention

  EssenceExistentialDetermination : Prop
  intrinsicImpliesEssenceDetermination :
    viable .intrinsicExistencePotency → EssenceExistentialDetermination
  essenceNeutral : ¬ EssenceExistentialDetermination

  Object : Type
  appears : Object → Prop
  externallyRealized : Object → Prop
  appearanceCounterexample :
    ∃ x, appears x ∧ ¬ externallyRealized x
  externalImpliesAppearanceCollapse :
    viable .externalExistencePotency →
      ∀ x, appears x → externallyRealized x

  DirectedMeaning : Prop
  emptyImpliesDirectedMeaning : viable .emptyTerm → DirectedMeaning
  noDirectedMeaningForEmptyTerm : ¬ DirectedMeaning

theorem intrinsic_existence_potency_is_blocked (p : FullPremises) :
    ¬ p.viable .intrinsicExistencePotency := by
  intro intrinsic
  exact p.essenceNeutral (p.intrinsicImpliesEssenceDetermination intrinsic)

theorem external_existence_potency_is_blocked (p : FullPremises) :
    ¬ p.viable .externalExistencePotency := by
  intro external
  obtain ⟨x, appears, notExternal⟩ := p.appearanceCounterexample
  exact notExternal (p.externalImpliesAppearanceCollapse external x appears)

theorem empty_term_is_blocked (p : FullPremises) :
    ¬ p.viable .emptyTerm := by
  intro empty
  exact p.noDirectedMeaningForEmptyTerm (p.emptyImpliesDirectedMeaning empty)

/-- W12 on the full original branch material.  The two existential readings
are excluded from T10 and M12 rather than from preloaded blocking fields. -/
theorem only_viable_existential_potency_is_appearance
    (p : FullPremises) (r : Reading)
    (potency : PotencyReading r) (viable : p.viable r) :
    r = .appearancePotency := by
  cases r with
  | appearancePotency => rfl
  | modalSecondIntention => exact False.elim potency
  | intrinsicExistencePotency =>
      exact False.elim (intrinsic_existence_potency_is_blocked p viable)
  | externalExistencePotency =>
      exact False.elim (external_existence_potency_is_blocked p viable)
  | emptyTerm => exact False.elim potency

theorem modal_second_intention_remains_judgmental
    (p : FullPremises) :
    p.viable .modalSecondIntention ∧
      ¬ PotencyReading .modalSecondIntention :=
  ⟨p.modalJudgmentViable, fun h => h⟩

theorem intrinsic_viability_refutes_full_premises
    (p : FullPremises)
    (intrinsic : p.viable .intrinsicExistencePotency) : False :=
  intrinsic_existence_potency_is_blocked p intrinsic

theorem external_viability_refutes_full_premises
    (p : FullPremises)
    (external : p.viable .externalExistencePotency) : False :=
  external_existence_potency_is_blocked p external

#print axioms intrinsic_existence_potency_is_blocked
#print axioms external_existence_potency_is_blocked
#print axioms empty_term_is_blocked
#print axioms only_viable_existential_potency_is_appearance
#print axioms modal_second_intention_remains_judgmental
#print axioms intrinsic_viability_refutes_full_premises
#print axioms external_viability_refutes_full_premises

end WaslFasl.W12FullPremiseRepair
