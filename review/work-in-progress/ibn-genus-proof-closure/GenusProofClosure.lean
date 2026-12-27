import Std

namespace GenusProofClosure
-- The distinction between coextension and the orientation of a ground.
inductive State | missing | actual deriving DecidableEq
inductive Content | base | effect deriving DecidableEq
def Holds (s : State) (_ : Content) : Prop := s = .actual
def Grounds (a b : Content) : Prop := a = .base ∧ b = .effect

theorem mutualNecessity : ∀ s, Holds s .base ↔ Holds s .effect := by
  intro s; rfl

theorem unequalOrientation : Grounds .base .effect ∧ ¬ Grounds .effect .base := by
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  intro h
  exact Content.noConfusion h.1

theorem coextensionNotGroundIdentity :
  (∀ s, Holds s .base ↔ Holds s .effect) ∧
  Grounds .base .effect ∧ ¬ Grounds .effect .base :=
  ⟨mutualNecessity, unequalOrientation⟩

-- Actual content of the relation here is the presence of two roles.
-- The universal is shown by its definition, not by inspecting sampled members.
inductive Role | subject | terminus deriving DecidableEq
def Relation (subject terminus : Prop) : Prop := subject ∧ terminus
theorem roleNecessary (s t : Prop) : Relation s t → s := And.left
theorem roleAbsenceOpposesRelation (s t : Prop) : Relation s t → ¬ s → False :=
  fun h hn => hn (roleNecessary s t h)
theorem categoricalMajor {α : Type} (B C : α → Prop)
 (major : ∀ x, B x → C x) (a : α) (minor : B a) : C a := major a minor

-- The universal negation of a real distinction is incompatible with a witness.
-- A proof of an extensional implication alone does not establish its ground.
theorem denialOfAllConstitutionalDifference
 {α : Type} (constituent consequent : α → Prop)
 (denial : ∀ x, constituent x → consequent x)
 (w : α) (hc : constituent w) (hn : ¬ consequent w) : False :=
 hn (denial w hc)

inductive ArgumentKind | essential | indicative deriving DecidableEq
def RealMaterial (a : ArgumentKind) : Prop := a = .essential
def Valid (_ : ArgumentKind) : Prop := True
theorem denyingEssentialMaterialDoesNotDenyAllValidity :
  ∃ a : ArgumentKind, Valid a ∧ ¬ RealMaterial a := by
  refine ⟨.indicative, trivial, ?_⟩
  intro h
  exact ArgumentKind.noConfusion h

#print axioms mutualNecessity
#print axioms unequalOrientation
#print axioms coextensionNotGroundIdentity
#print axioms roleNecessary
#print axioms roleAbsenceOpposesRelation
#print axioms categoricalMajor
#print axioms denialOfAllConstitutionalDifference
#print axioms denyingEssentialMaterialDoesNotDenyAllValidity
end GenusProofClosure