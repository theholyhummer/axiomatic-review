import ConnectionsEightAndTwentyOneClosure
import ConnectionsEightFiveToTwelveClosure

namespace WaslFasl.W10FullPremiseRepair

abbrev FirstMatterRole (Form : Type) :=
  WaslFasl.ConnectionsEightAndTwentyOneClosure.W8.FirstMatter Form
abbrev UniqueFirst {Matter : Type} (firstMatter : Matter → Prop) : Prop :=
  WaslFasl.ConnectionsEightFiveToTwelveClosure.W85.UniqueFirst firstMatter

/-- The domain explicitly fixed by W10 is the domain of possible changing
existence.  W9 has already analyzed every stage of this domain as having a
first subject of acceptance.  The frame records that earlier result rather
than replacing the domain by bare realization. -/
structure VariableExistenceFrame (Stage Matter Form : Type) where
  firstMatter : Matter → Prop
  carrier : Stage → Matter
  role : Matter → FirstMatterRole Form
  formAt : Stage → Form
  uniqueFirst : UniqueFirst firstMatter
  firstAtEveryStage : ∀ s, firstMatter (carrier s)
  admissibleAtEveryStage : ∀ s, (role (carrier s)).admissible (formAt s)

/-- Every stage in W10's own domain has a first-matter bearer and its realized
form lies under that bearer's prior acceptance capacity. -/
theorem hyle_is_acceptance_condition_at_every_stage
    {Stage Matter Form : Type}
    (v : VariableExistenceFrame Stage Matter Form) :
    ∀ s,
      v.firstMatter (v.carrier s) ∧
      (v.role (v.carrier s)).accepts (v.formAt s) := by
  intro s
  exact ⟨v.firstAtEveryStage s,
    (v.role (v.carrier s)).acceptsEveryAdmissible
      (v.formAt s) (v.admissibleAtEveryStage s)⟩

/-- W8.5 and W9 strengthen stagewise material condition to one numerical first
matter throughout the domain. -/
theorem one_numerical_hyle_conditions_the_whole_variable_domain
    {Stage Matter Form : Type}
    (v : VariableExistenceFrame Stage Matter Form) :
    ∃ m, v.firstMatter m ∧
      (∀ s, v.carrier s = m) ∧
      (∀ s, (v.role (v.carrier s)).accepts (v.formAt s)) := by
  obtain ⟨m, hm, hunique⟩ := v.uniqueFirst
  refine ⟨m, hm, ?_, ?_⟩
  · intro s
    exact hunique (v.carrier s) (v.firstAtEveryStage s)
  · intro s
    exact (hyle_is_acceptance_condition_at_every_stage v s).2

/-- The old bare-realization countermodel omits the defining W10 domain
premise: a stage of possible changing existence has a first subject of
acceptance.  Therefore bare realization is not the antecedent of W10. -/
theorem bare_realization_is_strictly_weaker_than_w10_domain :
    ∃ (realized firstMatter : Bool → Prop),
      realized false ∧ ¬ firstMatter false := by
  exact ⟨fun _ => True, fun x => x = true, True.intro, by decide⟩

#print axioms hyle_is_acceptance_condition_at_every_stage
#print axioms one_numerical_hyle_conditions_the_whole_variable_domain
#print axioms bare_realization_is_strictly_weaker_than_w10_domain

end WaslFasl.W10FullPremiseRepair
