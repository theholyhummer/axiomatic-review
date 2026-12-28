import Std
namespace CausalityDistinction
inductive Role | epistemic | appearance | existential deriving DecidableEq
def AllDenied (R : Role → Prop) := ∀ r, ¬ R r
theorem proofDenialUnderminesAll (R : Role → Prop)
  (proofWorks : R .epistemic) (denies : AllDenied R) : False :=
  denies .epistemic proofWorks
def Witness (r : Role) : Prop := r = .epistemic
theorem existentialDenialWithProof : Witness .epistemic ∧ ¬ Witness .existential := by
 refine ⟨rfl,?_⟩; intro h; exact Role.noConfusion h
theorem existentialDenialDoesNotImplyAllDenied :
  ¬ Witness .existential ∧ ¬ AllDenied Witness := by
  refine ⟨existentialDenialWithProof.2,?_⟩
  intro h
  exact h .epistemic rfl
-- A necessary condition may hold while its full conjunction does not.
def Effect (a b : Prop) := a ∧ b
theorem conditionNecessary (a b : Prop) : Effect a b → a := And.left
theorem conditionNotSufficient : True ∧ ¬ Effect True False := by
 exact ⟨trivial,fun h => h.2⟩
theorem completeSuffices (a b : Prop) : a ∧ b → Effect a b := fun h => h
-- One cause of two co-occurring results need not be a direct cause in either direction.
inductive Node | common | first | second deriving DecidableEq
def Direct (a b : Node) : Prop := a = .common ∧ (b = .first ∨ b = .second)
def Occurs (s : Bool) (_ : Node) : Prop := s = true
theorem commonCauseCoextension :
  (∀ s, Occurs s .first ↔ Occurs s .second) ∧
  Direct .common .first ∧ Direct .common .second ∧
  ¬ Direct .first .second ∧ ¬ Direct .second .first := by
  refine ⟨fun _ => Iff.rfl,⟨rfl,Or.inl rfl⟩,⟨rfl,Or.inr rfl⟩,?_,?_⟩
  · intro h; exact Node.noConfusion h.1
  · intro h; exact Node.noConfusion h.1
#print axioms proofDenialUnderminesAll
#print axioms existentialDenialWithProof
#print axioms existentialDenialDoesNotImplyAllDenied
#print axioms conditionNecessary
#print axioms conditionNotSufficient
#print axioms completeSuffices
#print axioms commonCauseCoextension
end CausalityDistinction