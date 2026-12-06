import BookProofs

namespace WaslFasl.QabliTwoFoundationRepair

open WaslFasl.PreliminariesTwoAudit
open WaslFasl.PreliminariesTwoDeletionAudit

/-- A right is materially binding in its justificatory respect when it is actual
and follows from the complete direct grounds and transfer rules of that same
network. This is the exact condition used in Qabli Two 8 steps 15-18. -/
def MateriallyBinding
    {Node Rule : Type}
    (right : Node → Prop)
    (source : Rule → Node → Prop)
    (target : Rule → Node)
    (item : Node) : Prop :=
  right item ∧
    JointConsequence
      (NonTransferredRight (JointLink source target) right)
      source target item

/-- Repaired Qabli Two 8. No finiteness or well-foundedness of the whole network
is assumed. Every transfer rule has a genuine source because N is transfer of
a right from an earlier actual right. -/
theorem theorem_eight_repaired
    {Node Rule : Type}
    (right : Node → Prop)
    (source : Rule → Node → Prop)
    (target : Rule → Node)
    (nonemptyTransfer : ∀ rule, ∃ input, source rule input) :
    CentralConclusion right
      (MateriallyBinding right source target)
      (JointLink source target) := by
  intro item binding _
  obtain ⟨ground, direct, path⟩ :=
    joint_consequence_has_reaching_ground nonemptyTransfer binding.2
  exact ⟨ground, direct, path⟩

/-- Null-profile reductio: if the same complete material forced the target while
there were no direct grounds, the empty right profile would preserve all direct
grounds and every nonempty transfer rule, and would both refute and force target. -/
theorem no_direct_ground_refutes_material_binding
    {Node Rule : Type}
    {right : Node → Prop}
    {source : Rule → Node → Prop}
    {target : Rule → Node}
    {item : Node}
    (nonemptyTransfer : ∀ rule, ∃ input, source rule input)
    (binding : MateriallyBinding right source target item) :
    ¬ (∀ node, ¬ NonTransferredRight (JointLink source target) right node) := by
  intro noGround
  have forcedFalse : False := binding.2 (fun _ => False)
    (fun node direct => False.elim (noGround node direct))
    (fun rule allSources => by
      obtain ⟨input, member⟩ := nonemptyTransfer rule
      exact False.elim (allSources input member))
  exact forcedFalse

/-- The weaker reading by mere actuality plus operative local transfer is excluded by the existing infinite strict transfer model: actual rights and effective transfer at every rank do not yield a nontransferred ground. -/
theorem mere_actuality_reading_has_countermodel :
    actualRight 0 ∧
    (∀ target, actualRight target →
      (∃ source, earlierTransfer source target ∧ actualRight source) ∨
      NonTransferredRight earlierTransfer actualRight target) ∧
    ¬ ∃ root, NonTransferredRight earlierTransfer actualRight root := by
  exact ⟨matching_lower_material_without_basis.1,
    matching_lower_material_without_basis.2.2.2.1,
    matching_lower_material_without_basis.2.2.2.2.2.2⟩

#print axioms theorem_eight_repaired
#print axioms no_direct_ground_refutes_material_binding
#print axioms mere_actuality_reading_has_countermodel

end WaslFasl.QabliTwoFoundationRepair
