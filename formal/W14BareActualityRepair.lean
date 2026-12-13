import Q5CompleteGroundRepair

namespace WaslFasl.W14BareActualityRepair

open WaslFasl.PreliminariesTwoAudit

/-- The exact modal force of "existence qua actuality needs a cause":
every actual token, merely in virtue of being actual, must have an actual
constitutive predecessor in the same existential-cause network. -/
def UniformExistentialNeed
    {Node Rule : Type}
    (actual : Node → Prop)
    (source : Rule → Node → Prop)
    (target : Rule → Node) : Prop :=
  ∀ item, actual item →
    ∃ cause, actual cause ∧ JointLink source target cause item

/-- Once one actual item's complete constitutive material is fixed, Q5's
complete-ground result supplies an actual nontransferred root.  Hence bare
actuality cannot itself impose a universal predecessor requirement. -/
theorem complete_actuality_refutes_uniform_existential_need
    {Node Rule : Type}
    (actual : Node → Prop)
    (source : Rule → Node → Prop)
    (target : Rule → Node)
    (nonemptyTransfer : ∀ rule, ∃ input, source rule input)
    {item : Node}
    (complete :
      WaslFasl.Q5CompleteGroundRepair.CompleteConstitutiveGround
        actual source target item) :
    ¬ UniformExistentialNeed actual source target := by
  intro universalNeed
  obtain ⟨root, independent, _⟩ :=
    WaslFasl.Q5CompleteGroundRepair.complete_constitutive_ground_reaches_unconditioned_root
      actual source target nonemptyTransfer complete
  obtain ⟨cause, _, edge⟩ := universalNeed root independent.1
  exact independent.2 cause edge

/-- The previous strict blocker only exhibited one distinct actual causal
edge.  Such an edge is compatible with the negation of a universal causal
need and therefore does not refute W14's "qua actuality" conclusion. -/
def blockerActual (_ : Bool) : Prop := True

def blockerLink (source target : Bool) : Prop :=
  source = false ∧ target = true

theorem a_distinct_actual_cause_can_exist_without_uniform_need :
    blockerActual false ∧ blockerActual true ∧ blockerLink false true ∧
      ¬ (∀ item, blockerActual item →
        ∃ cause, blockerActual cause ∧ blockerLink cause item) := by
  refine ⟨True.intro, True.intro, ⟨rfl, rfl⟩, ?_⟩
  intro universalNeed
  obtain ⟨cause, _, edge⟩ := universalNeed false True.intro
  exact Bool.noConfusion edge.2

#print axioms complete_actuality_refutes_uniform_existential_need
#print axioms a_distinct_actual_cause_can_exist_without_uniform_need

theorem actual_constitutive_chain_refutes_uniform_existential_need
    {Node Rule : Type}
    (actual : Node → Prop) (source : Rule → Node → Prop)
    (target : Rule → Node)
    (nonemptyTransfer : ∀ rule, ∃ input, source rule input)
    (necessary : ∀ rule, actual (target rule) →
      ∀ input, source rule input → actual input)
    {item : Node}
    (complete :
      WaslFasl.Q5CompleteGroundRepair.CompleteConstitutiveGround
        actual source target item) :
    ∃ root, NonTransferredRight (JointLink source target) actual root ∧
      Reaches (WaslFasl.QabliTwoBindingSemantics.ActiveJointLink actual source target)
        root item ∧ ¬ UniformExistentialNeed actual source target := by
  obtain ⟨root, independent, chain⟩ :=
    WaslFasl.Q5CompleteGroundRepair.complete_constitutive_ground_reaches_actual_unconditioned_root
      actual source target nonemptyTransfer necessary complete
  refine ⟨root, independent, chain, ?_⟩
  intro universal
  obtain ⟨cause, _, edge⟩ := universal root independent.1
  exact independent.2 cause edge

#print axioms actual_constitutive_chain_refutes_uniform_existential_need

end WaslFasl.W14BareActualityRepair
