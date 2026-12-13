import Q5CompleteGroundRepair

namespace WaslFasl.Q75Q76CompleteInherenceRepair

open WaslFasl.PreliminariesTwoAudit

/-- A completed inherence network is the exact constitutive material from
which the actual accident follows.  This spells out Q7.5 step 29's phrase
"the whole of what its actual inherence consists in" without assuming a
terminal bearer or well-foundedness in advance. -/
abbrev CompleteInherence
    {Node Rule : Type}
    (actual : Node → Prop)
    (source : Rule → Node → Prop)
    (target : Rule → Node)
    (item : Node) : Prop :=
  WaslFasl.Q5CompleteGroundRepair.CompleteConstitutiveGround
    actual source target item

def TerminalBearer
    {Node Rule : Type}
    (actual : Node → Prop)
    (source : Rule → Node → Prop)
    (target : Rule → Node)
    (root : Node) : Prop :=
  NonTransferredRight (JointLink source target) actual root

/-- Q7.5 terminal-bearer step repaired from complete actual inherence:
the complete constitutive material of an actual accident reaches a bearer
with no prior bearer in that same inherence relation. -/
theorem actual_complete_inherence_reaches_terminal_bearer
    {Node Rule : Type}
    (actual : Node → Prop)
    (source : Rule → Node → Prop)
    (target : Rule → Node)
    (nonemptyTransfer : ∀ rule, ∃ input, source rule input)
    {accident : Node}
    (complete : CompleteInherence actual source target accident) :
    ∃ bearer,
      TerminalBearer actual source target bearer ∧
      Reaches (JointLink source target) bearer accident := by
  exact
    WaslFasl.Q5CompleteGroundRepair.complete_constitutive_ground_reaches_unconditioned_root
      actual source target nonemptyTransfer complete

/-- The old endless local-support countermodel is not a countermodel to the
completed-inherence premise used in Q7.5/Q7.6: if every actual node has an
incoming support and hence there is no terminal bearer, the target cannot be
materially complete from that baseless network. -/
theorem endless_local_support_fails_complete_inherence
    {Node Rule : Type}
    (actual : Node → Prop)
    (source : Rule → Node → Prop)
    (target : Rule → Node)
    (nonemptyTransfer : ∀ rule, ∃ input, source rule input)
    {accident : Node}
    (noTerminal :
      ∀ bearer,
        ¬ TerminalBearer actual source target bearer) :
    ¬ CompleteInherence actual source target accident := by
  exact
    WaslFasl.Q5CompleteGroundRepair.baseless_local_regress_fails_complete_ground
      actual source target nonemptyTransfer noTerminal

/-- Q7.6 distinction: the immediate bearer is supplied by the first transfer
edge toward the accident when such an edge is present, while the terminal
bearer is the nontransferred root supplied by completed inherence. -/
theorem direct_and_terminal_bearer_are_formally_distinct_roles
    {Node Rule : Type}
    (actual : Node → Prop)
    (source : Rule → Node → Prop)
    (target : Rule → Node)
    (nonemptyTransfer : ∀ rule, ∃ input, source rule input)
    {accident direct : Node}
    (directEdge : JointLink source target direct accident)
    (complete : CompleteInherence actual source target accident) :
    (JointLink source target direct accident) ∧
    ∃ terminal,
      TerminalBearer actual source target terminal ∧
      Reaches (JointLink source target) terminal accident := by
  exact ⟨directEdge,
    actual_complete_inherence_reaches_terminal_bearer
      actual source target nonemptyTransfer complete⟩

#print axioms actual_complete_inherence_reaches_terminal_bearer
#print axioms endless_local_support_fails_complete_inherence
#print axioms direct_and_terminal_bearer_are_formally_distinct_roles

theorem actual_complete_inherence_has_actual_bearer_chain
    {Node Rule : Type}
    (actual : Node → Prop) (source : Rule → Node → Prop)
    (target : Rule → Node)
    (nonemptyTransfer : ∀ rule, ∃ input, source rule input)
    (necessary : ∀ rule, actual (target rule) →
      ∀ input, source rule input → actual input)
    {accident direct : Node}
    (directEdge : JointLink source target direct accident)
    (complete : CompleteInherence actual source target accident) :
    actual direct ∧
      ∃ terminal, TerminalBearer actual source target terminal ∧
        Reaches (WaslFasl.QabliTwoBindingSemantics.ActiveJointLink actual source target)
          terminal accident := by
  have actualDirect : actual direct := by
    obtain ⟨rule, member, same⟩ := directEdge
    exact necessary rule (same.symm ▸ complete.1) direct member
  exact ⟨actualDirect,
    WaslFasl.Q5CompleteGroundRepair.complete_constitutive_ground_reaches_actual_unconditioned_root
      actual source target nonemptyTransfer necessary complete⟩

#print axioms actual_complete_inherence_has_actual_bearer_chain

end WaslFasl.Q75Q76CompleteInherenceRepair
