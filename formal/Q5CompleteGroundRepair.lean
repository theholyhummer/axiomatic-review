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


/-- Inactive potential transfers cannot disqualify a root of the actual
constitutive network. -/
def ActualFieldRoot {Node Rule : Type} (actual : Node → Prop)
    (source : Rule → Node → Prop) (target : Rule → Node) : Node → Prop :=
  NonTransferredRight (ActiveJointLink actual source target) actual

def ActualFieldExactness {Node Rule : Type} (actual : Node → Prop)
    (source : Rule → Node → Prop) (target : Rule → Node) (item : Node) : Prop :=
  ∀ candidate : Node → Prop,
    (∀ x, candidate x → actual x) →
    (∀ x, ActualFieldRoot actual source target x → candidate x) →
    (∀ r : ActiveRule actual source target,
      (∀ input, source r.val input → candidate input) →
      candidate (target r.val)) →
    candidate item

theorem actual_field_exactness_iff_joint_consequence
    {Node Rule : Type} (actual : Node → Prop)
    (source : Rule → Node → Prop) (target : Rule → Node) {item : Node} :
    ActualFieldExactness actual source target item ↔
      JointConsequence (ActualFieldRoot actual source target)
        (fun r : ActiveRule actual source target => source r.val)
        (fun r : ActiveRule actual source target => target r.val) item := by
  constructor
  · intro exactness right direct closed
    have h := exactness (fun x => actual x ∧ right x)
      (fun _ both => both.1)
      (fun x root => ⟨root.1, direct x root⟩)
      (fun r premises =>
        ⟨r.property.1, closed r (fun input member => (premises input member).2)⟩)
    exact h.2
  · intro consequence candidate _subset direct closed
    exact consequence candidate direct closed

theorem actual_field_exactness_has_reaching_actual_root
    {Node Rule : Type} (actual : Node → Prop)
    (source : Rule → Node → Prop) (target : Rule → Node)
    (nonempty : ∀ r, ∃ input, source r input) {item : Node}
    (exactness : ActualFieldExactness actual source target item) :
    ∃ root, ActualFieldRoot actual source target root ∧
      Reaches (ActiveJointLink actual source target) root item := by
  exact joint_consequence_has_reaching_ground
    (fun r : ActiveRule actual source target => nonempty r.val)
    ((actual_field_exactness_iff_joint_consequence actual source target).mp exactness)

/-- Empty-valuation reductio without an assumed generated certificate. -/
theorem baseless_actual_field_fails_exactness
    {Node Rule : Type} (actual : Node → Prop)
    (source : Rule → Node → Prop) (target : Rule → Node)
    (nonempty : ∀ r, ∃ input, source r input)
    (noRoot : ∀ x, ¬ ActualFieldRoot actual source target x) {item : Node} :
    ¬ ActualFieldExactness actual source target item := by
  intro exactness
  exact exactness (fun _ => False)
    (fun _ impossible => impossible.elim)
    (fun x root => noRoot x root)
    (fun r premises => by
      obtain ⟨input, member⟩ := nonempty r.val
      exact premises input member)

theorem actual_field_root_compatible_with_inactive_incoming_rule :
    let actual : Bool → Prop := fun x => x = false
    let source : Unit → Bool → Prop := fun _ x => x = true
    let target : Unit → Bool := fun _ => false
    ActualFieldRoot actual source target false ∧
      ¬ NonTransferredRight (JointLink source target) actual false := by
  dsimp only
  constructor
  · refine ⟨rfl, ?_⟩
    rintro a ⟨r, _, _⟩
    have impossible : true = false := r.property.2 true rfl
    exact Bool.noConfusion impossible
  · intro root
    exact root.2 true ⟨(), rfl, rfl⟩

#print axioms actual_field_exactness_iff_joint_consequence
#print axioms actual_field_exactness_has_reaching_actual_root
#print axioms baseless_actual_field_fails_exactness
#print axioms actual_field_root_compatible_with_inactive_incoming_rule


/-- The exact field supplies the entire joint derivation in the active
network, including every input of each used rule. -/
theorem actual_field_exactness_iff_full_active_derivation
    {Node Rule : Type} (actual : Node → Prop)
    (source : Rule → Node → Prop) (target : Rule → Node) {item : Node} :
    ActualFieldExactness actual source target item ↔
      JointDerivation (ActualFieldRoot actual source target)
        (fun r : ActiveRule actual source target => source r.val)
        (fun r : ActiveRule actual source target => target r.val) item :=
  (actual_field_exactness_iff_joint_consequence actual source target).trans
    joint_consequence_iff_derivation

theorem actual_field_exactness_implies_actuality
    {Node Rule : Type} (actual : Node → Prop)
    (source : Rule → Node → Prop) (target : Rule → Node) {item : Node}
    (complete : ActualFieldExactness actual source target item) :
    actual item :=
  complete actual (fun _ h => h) (fun _ root => root.1)
    (fun r _ => r.property.1)

/-- Localize the root theorem to any backward-mandatory region.
An origin elsewhere in the network cannot compensate for a missing
origin in this region. Every active transfer into the region must
carry at least one of its inputs from the region. -/
theorem actual_field_exactness_has_origin_inside_mandatory_region
    {Node Rule : Type} (actual : Node → Prop)
    (source : Rule → Node → Prop) (target : Rule → Node)
    (region : Node → Prop)
    (mandatory : ∀ r : ActiveRule actual source target,
      region (target r.val) → ∃ input, source r.val input ∧ region input)
    {item : Node}
    (complete : ActualFieldExactness actual source target item)
    (inside : region item) :
    ∃ root, ActualFieldRoot actual source target root ∧ region root ∧
      Reaches (ActiveJointLink actual source target) root item := by
  have derivation :=
    (actual_field_exactness_iff_full_active_derivation actual source target).mp complete
  clear complete
  induction derivation with
  | grounded basis =>
    exact ⟨_, basis, inside, .same⟩
  | transferred rule _ inherited =>
    obtain ⟨input, member, inRegion⟩ := mandatory rule inside
    obtain ⟨root, independent, rootInside, path⟩ := inherited input member inRegion
    exact ⟨root, independent, rootInside, .along path ⟨rule, member, rfl⟩⟩

/-- Direct deletion proof, with no acyclicity, finiteness, or classical
choice assumption. The remaining valuation preserves every active rule:
a rule targeting the removed region has a removed mandatory input. -/
theorem rootless_mandatory_region_excludes_exactness
    {Node Rule : Type} (actual : Node → Prop)
    (source : Rule → Node → Prop) (target : Rule → Node)
    (region : Node → Prop)
    (mandatory : ∀ r : ActiveRule actual source target,
      region (target r.val) → ∃ input, source r.val input ∧ region input)
    (noOrigin : ∀ x, region x → ¬ ActualFieldRoot actual source target x)
    {item : Node} (inside : region item) :
    ¬ ActualFieldExactness actual source target item := by
  intro complete
  have survives := complete (fun x => actual x ∧ ¬ region x)
    (fun _ h => h.1)
    (fun x root => ⟨root.1, fun h => noOrigin x h root⟩)
    (fun r premises => ⟨r.property.1, fun h => by
      obtain ⟨input, member, removed⟩ := mandatory r h
      exact (premises input member).2 removed⟩)
  exact survives.2 inside

#print axioms actual_field_exactness_iff_full_active_derivation
#print axioms actual_field_exactness_implies_actuality
#print axioms actual_field_exactness_has_origin_inside_mandatory_region
#print axioms rootless_mandatory_region_excludes_exactness

end WaslFasl.Q5CompleteGroundRepair
