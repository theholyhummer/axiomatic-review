import BookProofs

namespace WaslFasl.QabliTwoBindingSemantics

open WaslFasl.PreliminariesTwoAudit
open WaslFasl.PreliminariesTwoDeletionAudit

/-- A profile preserves the complete justificatory material of one right:
all actual nontransferred grounds in that network and every actual transfer rule. -/
def PreservesWarrantMaterial
    {Node Rule : Type}
    (right : Node → Prop)
    (source : Rule → Node → Prop)
    (target : Rule → Node)
    (profile : Node → Prop) : Prop :=
  (∀ item,
      NonTransferredRight (JointLink source target) right item →
      profile item) ∧
  (∀ rule,
      (∀ input, source rule input → profile input) →
      profile (target rule))

/-- "Used in a demonstrative obligation from these materials" is the semantic
force already fixed by Qabli Transition: every profile preserving the stated
materials and transfer rules preserves the demanded right. This is a semantic
explication of demonstrative binding, not an extra premise added to theorem 8. -/
def UsedInDemonstrativeBinding
    {Node Rule : Type}
    (right : Node → Prop)
    (source : Rule → Node → Prop)
    (target : Rule → Node)
    (item : Node) : Prop :=
  ∀ profile : Node → Prop,
    PreservesWarrantMaterial right source target profile →
    profile item

theorem binding_use_iff_joint_consequence
    {Node Rule : Type}
    (right : Node → Prop)
    (source : Rule → Node → Prop)
    (target : Rule → Node)
    (item : Node) :
    UsedInDemonstrativeBinding right source target item ↔
      JointConsequence
        (NonTransferredRight (JointLink source target) right)
        source target item := by
  constructor
  · intro binding profile grounds transfers
    exact binding profile ⟨grounds, transfers⟩
  · intro consequence profile preserved
    exact consequence profile preserved.1 preserved.2

/-- Qabli Transition's semantic consequence and the generated proof tree agree
for the same direct materials and transfer rules. -/
theorem binding_use_iff_joint_derivation
    {Node Rule : Type}
    (right : Node → Prop)
    (source : Rule → Node → Prop)
    (target : Rule → Node)
    (item : Node) :
    UsedInDemonstrativeBinding right source target item ↔
      JointDerivation
        (NonTransferredRight (JointLink source target) right)
        source target item := by
  exact (binding_use_iff_joint_consequence right source target item).trans
    joint_consequence_iff_derivation

/-- Original unrestricted wording of Qabli Two theorem 8.
The word "demonstrative" carries the semantic force above, so no additional
material-completeness axiom or well-foundedness assumption is introduced. -/
theorem theorem_eight_unrestricted
    {Node Rule : Type}
    (right : Node → Prop)
    (source : Rule → Node → Prop)
    (target : Rule → Node)
    (nonemptyTransfer : ∀ rule, ∃ input, source rule input) :
    CentralConclusion right
      (UsedInDemonstrativeBinding right source target)
      (JointLink source target) := by
  intro item used _
  obtain ⟨basis, direct, path⟩ :=
    joint_consequence_has_reaching_ground nonemptyTransfer
      ((binding_use_iff_joint_consequence right source target item).mp used)
  exact ⟨basis, direct, path⟩

/-- The old infinite local-transfer model is not a counterexample to theorem 8:
it has actual rights and operative transfer links but fails demonstrative
binding because the all-false profile preserves the transfer material. -/
def RegressRight : Nat → Prop := fun _ => True

theorem regress_has_no_nontransferred_ground (node : Nat) :
    ¬ NonTransferredRight
      (JointLink twoEarlierSources id) RegressRight node := by
  rintro ⟨_, noSource⟩
  exact noSource (node + 1) ⟨node, Or.inl rfl, rfl⟩

theorem regress_profile_fails_demonstrative_binding :
    RegressRight 0 ∧
    ConditionalMultipleSources twoEarlierSources id RegressRight ∧
    ¬ UsedInDemonstrativeBinding RegressRight twoEarlierSources id 0 := by
  refine ⟨True.intro, ?_, ?_⟩
  · intro rule
    constructor
    · intro _
      exact True.intro
    · intro _ input _
      exact True.intro
  · intro binding
    exact binding (fun _ => False) ⟨
      (fun item direct =>
        False.elim (regress_has_no_nontransferred_ground item direct)),
      (fun rule allSources =>
        allSources (rule + 1) (Or.inl rfl))⟩

#print axioms binding_use_iff_joint_consequence
#print axioms binding_use_iff_joint_derivation
#print axioms theorem_eight_unrestricted
#print axioms regress_profile_fails_demonstrative_binding

/-- An actual joint transfer retains its result and every input in the same
actuality profile. It is not a mere edge in the abstract dependency graph. -/
def ActiveRule {Node Rule : Type}
    (actual : Node → Prop) (source : Rule → Node → Prop)
    (target : Rule → Node) : Type :=
  {r : Rule // actual (target r) ∧ ∀ input, source r input → actual input}

def ActiveJointLink {Node Rule : Type}
    (actual : Node → Prop) (source : Rule → Node → Prop)
    (target : Rule → Node) : Node → Node → Prop :=
  JointLink
    (fun r : ActiveRule actual source target => source r.val)
    (fun r : ActiveRule actual source target => target r.val)

/-- Backward necessity of each constitutive input transfers the entire joint
consequence to the actual subnetwork, without any global finiteness or
well-foundedness condition. -/
theorem active_joint_consequence_of_actual_target
    {Node Rule : Type}
    (actual ground : Node → Prop) (source : Rule → Node → Prop)
    (target : Rule → Node)
    (necessary : ∀ rule, actual (target rule) →
      ∀ input, source rule input → actual input)
    {item : Node} (actualItem : actual item)
    (consequence : JointConsequence ground source target item) :
    JointConsequence ground
      (fun r : ActiveRule actual source target => source r.val)
      (fun r : ActiveRule actual source target => target r.val) item := by
  intro profile grounds closed
  have preserved := consequence (fun n => actual n → profile n)
    (fun n direct _ => grounds n direct)
    (fun rule premises resultActual => by
      have everyInputActual := necessary rule resultActual
      let active : ActiveRule actual source target :=
        ⟨rule, resultActual, everyInputActual⟩
      exact closed active
        (fun input member => premises input member (everyInputActual input member)))
  exact preserved actualItem

/-- Independent forward route from factivity of complete working transfers. -/
theorem active_joint_consequence_of_factive_rules
    {Node Rule : Type}
    (actual ground : Node → Prop) (source : Rule → Node → Prop)
    (target : Rule → Node)
    (groundActual : ∀ n, ground n → actual n)
    (factive : ∀ rule, (∀ input, source rule input → actual input) →
      actual (target rule))
    {item : Node}
    (consequence : JointConsequence ground source target item) :
    JointConsequence ground
      (fun r : ActiveRule actual source target => source r.val)
      (fun r : ActiveRule actual source target => target r.val) item := by
  intro profile grounds closed
  have preserved := consequence (fun n => actual n ∧ profile n)
    (fun n direct => ⟨groundActual n direct, grounds n direct⟩)
    (fun rule premises => by
      have everyInputActual : ∀ input, source rule input → actual input :=
        fun input member => (premises input member).1
      have resultActual := factive rule everyInputActual
      let active : ActiveRule actual source target :=
        ⟨rule, resultActual, everyInputActual⟩
      exact ⟨resultActual, closed active
        (fun input member => (premises input member).2)⟩)
  exact preserved.2

theorem active_link_has_all_actual_material
    {Node Rule : Type}
    (actual : Node → Prop) (source : Rule → Node → Prop)
    (target : Rule → Node) {a b : Node}
    (edge : ActiveJointLink actual source target a b) :
    actual a ∧ actual b ∧
      ∃ rule, source rule a ∧ target rule = b ∧
        ∀ input, source rule input → actual input := by
  obtain ⟨r, member, same⟩ := edge
  have out : actual b := same ▸ r.property.1
  exact ⟨r.property.2 a member, out, r.val, member, same, r.property.2⟩

theorem actual_binding_has_active_reaching_origin
    {Node Rule : Type}
    (right : Node → Prop) (source : Rule → Node → Prop)
    (target : Rule → Node)
    (nonemptyTransfer : ∀ rule, ∃ input, source rule input)
    (transfer : ConditionalMultipleSources source target right)
    {item : Node}
    (binding : UsedInDemonstrativeBinding right source target item)
    (actualItem : right item) :
    ∃ root, NonTransferredRight (JointLink source target) right root ∧
      Reaches (ActiveJointLink right source target) root item := by
  have necessary : ∀ rule, right (target rule) →
      ∀ input, source rule input → right input :=
    fun rule resultActual => (transfer rule).mpr resultActual
  have active := active_joint_consequence_of_actual_target right
    (NonTransferredRight (JointLink source target) right) source target
    necessary actualItem
    ((binding_use_iff_joint_consequence right source target item).mp binding)
  exact joint_consequence_has_reaching_ground
    (fun r : ActiveRule right source target => nonemptyTransfer r.val) active

#print axioms active_joint_consequence_of_actual_target
#print axioms active_joint_consequence_of_factive_rules
#print axioms active_link_has_all_actual_material
#print axioms actual_binding_has_active_reaching_origin

end WaslFasl.QabliTwoBindingSemantics
