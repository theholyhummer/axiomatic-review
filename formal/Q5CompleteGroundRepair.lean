import BookProofs
import QabliTwoBindingSemantics

namespace WaslFasl.Q5CompleteGroundRepair

open WaslFasl.PreliminariesTwoAudit
open WaslFasl.PreliminariesTwoDeletionAudit

/-- Semantic explication of the phrase "complete actual constitutive ground".
The target is actual and is forced by the direct nontransferred grounds plus
the complete nonempty constitutive transfer rules of the same network.
This is the same least-model / all-preserving-models semantics already proved
for Qabli Two and does not assume well-foundedness of the ambient graph. -/
def CompleteConstitutiveGround
    {Node Rule : Type}
    (actual : Node → Prop)
    (source : Rule → Node → Prop)
    (target : Rule → Node)
    (item : Node) : Prop :=
  actual item ∧
    JointConsequence
      (NonTransferredRight (JointLink source target) actual)
      source target item

/-- Any actual item whose stated constitutive network is complete in the
above sense has a nontransferred constitutive root reaching it.  No finiteness
or global well-foundedness premise is used. -/
theorem complete_constitutive_ground_reaches_unconditioned_root
    {Node Rule : Type}
    (actual : Node → Prop)
    (source : Rule → Node → Prop)
    (target : Rule → Node)
    (nonemptyTransfer : ∀ rule, ∃ input, source rule input)
    {item : Node}
    (complete : CompleteConstitutiveGround actual source target item) :
    ∃ root,
      NonTransferredRight (JointLink source target) actual root ∧
      Reaches (JointLink source target) root item := by
  obtain ⟨root, direct, path⟩ :=
    WaslFasl.PreliminariesTwoAudit.joint_consequence_has_reaching_ground
      nonemptyTransfer complete.2
  exact ⟨root, direct, path⟩

/-- Therefore a baseless infinite local-transfer model cannot at the same time
satisfy the manuscript's stronger claim that the same series is the complete
actual constitutive ground of the target. -/
theorem baseless_local_regress_fails_complete_ground
    {Node Rule : Type}
    (actual : Node → Prop)
    (source : Rule → Node → Prop)
    (target : Rule → Node)
    (nonemptyTransfer : ∀ rule, ∃ input, source rule input)
    {item : Node}
    (noRoot :
      ∀ root,
        ¬ NonTransferredRight (JointLink source target) actual root) :
    ¬ CompleteConstitutiveGround actual source target item := by
  intro complete
  obtain ⟨root, independent, _⟩ :=
    complete_constitutive_ground_reaches_unconditioned_root
      actual source target nonemptyTransfer complete
  exact noRoot root independent

/-- Q5's regress conclusion in the exact disputed respect: a series cannot be
both baseless and the complete actual constitutive ground of a realized target. -/
theorem no_baseless_complete_constitutive_regress
    {Node Rule : Type}
    (actual : Node → Prop)
    (source : Rule → Node → Prop)
    (target : Rule → Node)
    (nonemptyTransfer : ∀ rule, ∃ input, source rule input)
    {item : Node}
    (complete : CompleteConstitutiveGround actual source target item) :
    ¬ (∀ root,
      ¬ NonTransferredRight (JointLink source target) actual root) := by
  intro noRoot
  exact baseless_local_regress_fails_complete_ground
    actual source target nonemptyTransfer noRoot complete

#print axioms complete_constitutive_ground_reaches_unconditioned_root
#print axioms baseless_local_regress_fails_complete_ground
#print axioms no_baseless_complete_constitutive_regress

open WaslFasl.QabliTwoBindingSemantics

/-- The complete proof is retained with all constitutive inputs actual,
using the necessity of the condition in Q5 T5/T6. -/
theorem complete_constitutive_ground_has_actual_joint_derivation
    {Node Rule : Type}
    (actual : Node → Prop) (source : Rule → Node → Prop)
    (target : Rule → Node)
    (necessary : ∀ rule, actual (target rule) →
      ∀ input, source rule input → actual input)
    {item : Node} (complete : CompleteConstitutiveGround actual source target item) :
    JointDerivation (NonTransferredRight (JointLink source target) actual)
      (fun r : ActiveRule actual source target => source r.val)
      (fun r : ActiveRule actual source target => target r.val) item :=
  joint_consequence_iff_derivation.mp
    (active_joint_consequence_of_actual_target actual
      (NonTransferredRight (JointLink source target) actual)
      source target necessary complete.1 complete.2)

theorem complete_constitutive_ground_reaches_actual_unconditioned_root
    {Node Rule : Type}
    (actual : Node → Prop) (source : Rule → Node → Prop)
    (target : Rule → Node)
    (nonemptyTransfer : ∀ rule, ∃ input, source rule input)
    (necessary : ∀ rule, actual (target rule) →
      ∀ input, source rule input → actual input)
    {item : Node} (complete : CompleteConstitutiveGround actual source target item) :
    ∃ root, NonTransferredRight (JointLink source target) actual root ∧
      Reaches (ActiveJointLink actual source target) root item := by
  exact joint_consequence_has_reaching_ground
    (fun r : ActiveRule actual source target => nonemptyTransfer r.val)
    (joint_consequence_iff_derivation.mpr
      (complete_constitutive_ground_has_actual_joint_derivation
        actual source target necessary complete))

#print axioms complete_constitutive_ground_has_actual_joint_derivation
#print axioms complete_constitutive_ground_reaches_actual_unconditioned_root

end WaslFasl.Q5CompleteGroundRepair
