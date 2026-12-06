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

end WaslFasl.QabliTwoBindingSemantics
