import W10FullPremiseRepair

namespace WaslFasl.W11FullPremiseRepair

open WaslFasl.W10FullPremiseRepair

/-- W11 distinguishes two ranks.  The existential rank is inherited from W10.
The appearance rank concerns complete intellectual appearance of the same item
qua variable/material item; completeness preserves the constitutive acceptance
features by which that item is what is being conceived. -/
structure CompleteMaterialAppearance
    {Stage Matter Form : Type}
    (v : VariableExistenceFrame Stage Matter Form) (s : Stage) where
  firstMatterShown : v.firstMatter (v.carrier s)
  acceptanceShown :
    (v.role (v.carrier s)).accepts (v.formAt s)

def ExistenceConditionAt
    {Stage Matter Form : Type}
    (v : VariableExistenceFrame Stage Matter Form) (s : Stage) : Prop :=
  v.firstMatter (v.carrier s) ∧
    (v.role (v.carrier s)).accepts (v.formAt s)

def AppearanceConditionAt
    {Stage Matter Form : Type}
    (v : VariableExistenceFrame Stage Matter Form) (s : Stage) : Prop :=
  Nonempty (CompleteMaterialAppearance v s)

theorem hyle_conditions_variable_existence
    {Stage Matter Form : Type}
    (v : VariableExistenceFrame Stage Matter Form) (s : Stage) :
    ExistenceConditionAt v s :=
  hyle_is_acceptance_condition_at_every_stage v s

theorem complete_material_appearance_contains_hyle_condition
    {Stage Matter Form : Type}
    (v : VariableExistenceFrame Stage Matter Form) (s : Stage) :
    AppearanceConditionAt v s := by
  exact ⟨{
    firstMatterShown := (hyle_is_acceptance_condition_at_every_stage v s).1
    acceptanceShown := (hyle_is_acceptance_condition_at_every_stage v s).2
  }⟩

/-- The two condition roles coexist but are not identified: one is a condition
in the realization/acceptance rank and the other is a condition in the complete
appearance rank. -/
theorem w11_two_condition_roles
    {Stage Matter Form : Type}
    (v : VariableExistenceFrame Stage Matter Form) (s : Stage) :
    ExistenceConditionAt v s ∧ AppearanceConditionAt v s :=
  ⟨hyle_conditions_variable_existence v s,
    complete_material_appearance_contains_hyle_condition v s⟩

/-- An appearance whose content does not involve acceptance or motion lies
outside this material-appearance subcase.  Thus W11 does not turn hyle into a
condition of every abstract appearance. -/
theorem abstract_appearance_need_not_be_material :
    ∃ abstractAppearance materialAppearance : Prop,
      abstractAppearance ∧ ¬ materialAppearance :=
  ⟨True, False, True.intro, id⟩

#print axioms hyle_conditions_variable_existence
#print axioms complete_material_appearance_contains_hyle_condition
#print axioms w11_two_condition_roles
#print axioms abstract_appearance_need_not_be_material

end WaslFasl.W11FullPremiseRepair
