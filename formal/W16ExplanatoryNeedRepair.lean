import W14BareActualityRepair

namespace WaslFasl.W16ExplanatoryNeedRepair

open WaslFasl.PreliminariesTwoAudit

/-- Exact constitutive data used by W16.
The form, qua actual manifested form, depends on the flow/actuality respect.
If the form were the constitutive explanation of the flow, the same strict
constitutive relation would run in both directions.  Hyle can explain actual
flow only through the form that actualizes it. -/
structure InternalFrame (Node : Type) where
  prior : Node → Node → Prop
  transitive : ∀ a b c, prior a b → prior b c → prior a c
  irreflexive : ∀ a, ¬ prior a a
  flow : Node
  form : Node
  hyle : Node
  actualFormRequiresFlow : prior flow form
  hyleExplanationRequiresFormExplanation :
    prior hyle flow → prior form flow

theorem form_cannot_constitutively_explain_flow
    {Node : Type} (f : InternalFrame Node) :
    ¬ f.prior f.form f.flow := by
  intro formExplains
  have self : f.prior f.flow f.flow :=
    f.transitive f.flow f.form f.flow
      f.actualFormRequiresFlow formExplains
  exact f.irreflexive f.flow self

theorem hyle_cannot_constitutively_explain_flow
    {Node : Type} (f : InternalFrame Node) :
    ¬ f.prior f.hyle f.flow := by
  intro hyleExplains
  exact form_cannot_constitutively_explain_flow f
    (f.hyleExplanationRequiresFormExplanation hyleExplains)

/-- Full W16 explanatory target.
Internal hylomorphic explanation is excluded by the two deductions above.
External explanation qua bare actuality is excluded at the level of required
causal dependence by W14's repaired scope. -/
theorem intrinsic_flow_has_no_required_hylomorphic_or_bare_actuality_explanation
    {Node Rule : Type}
    (f : InternalFrame Node)
    (actual : Node → Prop)
    (source : Rule → Node → Prop)
    (target : Rule → Node)
    (nonemptyTransfer : ∀ rule, ∃ input, source rule input)
    {item : Node}
    (complete :
      WaslFasl.Q5CompleteGroundRepair.CompleteConstitutiveGround
        actual source target item) :
    (¬ f.prior f.form f.flow) ∧
    (¬ f.prior f.hyle f.flow) ∧
    ¬ WaslFasl.W14BareActualityRepair.UniformExistentialNeed
      actual source target := by
  exact ⟨form_cannot_constitutively_explain_flow f,
    hyle_cannot_constitutively_explain_flow f,
    WaslFasl.W14BareActualityRepair.
      complete_actuality_refutes_uniform_existential_need
        actual source target nonemptyTransfer complete⟩

/-- A distinct external causal edge can coexist with this result because the
result concerns explanatory need in the bare-actuality respect.  Hence the old
W16 countermodel does not negate the repaired target. -/
theorem one_external_edge_does_not_establish_required_external_explanation :
    WaslFasl.W14BareActualityRepair.blockerLink false true ∧
    ¬ (∀ item,
      WaslFasl.W14BareActualityRepair.blockerActual item →
      ∃ cause,
        WaslFasl.W14BareActualityRepair.blockerActual cause ∧
        WaslFasl.W14BareActualityRepair.blockerLink cause item) := by
  exact ⟨⟨rfl, rfl⟩,
    WaslFasl.W14BareActualityRepair.
      a_distinct_actual_cause_can_exist_without_uniform_need.2.2.2⟩

#print axioms form_cannot_constitutively_explain_flow
#print axioms hyle_cannot_constitutively_explain_flow
#print axioms intrinsic_flow_has_no_required_hylomorphic_or_bare_actuality_explanation
#print axioms one_external_edge_does_not_establish_required_external_explanation

end WaslFasl.W16ExplanatoryNeedRepair
