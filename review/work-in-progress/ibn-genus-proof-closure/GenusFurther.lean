import Std
namespace GenusFurther
inductive State | absent | present deriving DecidableEq
inductive Node | origin | consequence deriving DecidableEq
def Occurs (s : State) (_ : Node) : Prop := s = .present
def Prior (a b : Node) : Prop := a = .origin ∧ b = .consequence
theorem coexistence : ∀ s, Occurs s .origin ↔ Occurs s .consequence := by
  intro s; rfl
theorem strict_orientation : Prior .origin .consequence ∧ ¬ Prior .consequence .origin := by
  refine ⟨⟨rfl,rfl⟩,?_⟩
  intro h; exact Node.noConfusion h.1
theorem all_reverse_from_coextension_is_false
  (h : ∀ a b : Node, (∀ s, Occurs s a ↔ Occurs s b) → Prior a b) : False :=
  strict_orientation.2 (h .consequence .origin (fun s => (coexistence s).symm))
-- Valid material transfer does not identify the origin or nature of its premise.
theorem analogical_transfer {α : Type} (M H : α → Prop)
  (major : ∀ x, M x → H x) (b : α) (minor : M b) : H b := major b minor
inductive Item | observed | unobserved deriving DecidableEq
def Subject (_ : Item) : Prop := True
def Predicate (x : Item) : Prop := x = .observed
theorem observed_without_universal :
  Predicate .observed ∧ ¬ (∀ x, Subject x → Predicate x) := by
  refine ⟨rfl, ?_⟩; intro h; exact Item.noConfusion (h .unobserved trivial)
-- Restricting admissible models makes a sentence valid in the restricted domain.
-- It does not prove it in an unrestricted target domain.
def Admissible (s : Bool) := s = true
theorem restricted_valid_unrestricted_not :
  (∀ s, Admissible s → s = true) ∧ ¬ (∀ s : Bool, s = true) := by
  refine ⟨fun s h => h, ?_⟩
  intro h; exact Bool.noConfusion (h false)
def Result (_ : Bool) : Prop := True
def Sign (s : Bool) : Prop := s = true
theorem necessary_result_contingent_sign :
  (∀ s, Sign s → Result s) ∧ Result false ∧ ¬ Sign false := by
  refine ⟨fun _ _ => trivial,trivial,?_⟩
  intro h; exact Bool.noConfusion h
-- Explicitly preserve the author's material proof, not reduce it to a bare formal theorem.
#print axioms coexistence
#print axioms strict_orientation
#print axioms all_reverse_from_coextension_is_false
#print axioms analogical_transfer
#print axioms observed_without_universal
#print axioms restricted_valid_unrestricted_not
#print axioms necessary_result_contingent_sign
end GenusFurther