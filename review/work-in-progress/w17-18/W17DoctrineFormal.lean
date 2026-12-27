import Init
namespace W17DoctrineFormal
-- Explicit finite structural witness: no assertion that these abstract worlds exist metaphysically.
structure World where
  p : Bool
  q : Bool
  deriving DecidableEq

def belief (w : World) : Prop := w.p = true
def sameBasis (w : World) : Prop := w.p = true
def restrictedPSR (w : World) : Prop := w.q = false

theorem accessible_psr_variation : ∃ a b : World,
    restrictedPSR a ∧ ¬ restrictedPSR b ∧ belief a ∧ belief b := by
  exact ⟨⟨true,false⟩,⟨true,true⟩,rfl,fun h => Bool.noConfusion h,rfl,rfl⟩

theorem all_worlds_safety : ∀ w : World, belief w → sameBasis w → w.p = true :=
  fun _ b _ => b

theorem sensitivity_in_witness : ∀ w : World, w.p = false → ¬ belief w := by
  intro w f b; unfold belief at b; rw [f] at b; exact Bool.noConfusion b

theorem converse_sensitivity_in_witness : ∀ w : World, sameBasis w → w.p = true := fun _ h => h

theorem q_does_not_determine_local_truth : ∃ a b : World, a.q = b.q ∧ a.p ≠ b.p := by
  exact ⟨⟨true,true⟩,⟨false,true⟩,rfl,fun h => Bool.noConfusion h⟩

theorem no_global_psr_entailment_of_safety_failure : ∃ w : World,
    ¬ restrictedPSR w ∧ (∀ u : World, sameBasis u → belief u) := by
  exact ⟨⟨true,true⟩,fun h => Bool.noConfusion h,fun _ h=>h⟩
-- Individual explanations and collective explanations are independent relations in this model.
theorem individual_without_collective_explanation : ∃ E : Bool → Bool → Prop,
    (∀ f, ∃ g, E g f) ∧ ¬ (∃ g, ∀ f, E g f) := by
  refine ⟨fun g f=>g=f,fun f=>⟨f,rfl⟩,?_⟩
  intro h;rcases h with ⟨g,hg⟩;have a:=hg true;have b:=hg false
  rw [a] at b;exact Bool.noConfusion b
-- Avicenna: distinct loc producers with shared remote root are consistent with per-effect production.
theorem not_quantifier_swap : ∃ E : Bool → Bool → Prop,
    (∀ act, ∃ producer,E producer act) ∧ ¬ (∃ producer,∀ act,E producer act) := individual_without_collective_explanation

theorem common_root_no_identity : ∃ loc : Bool → Nat,
    loc false ≠ loc true ∧ (∀ p : Bool, ∃ root : Nat, root = 2 ∧ loc p < root) := by
  refine ⟨fun p=>if p then 1 else 0,by decide,?_⟩
  intro p; cases p <;> exact ⟨2,rfl,by decide⟩
#print axioms accessible_psr_variation
#print axioms all_worlds_safety
#print axioms sensitivity_in_witness
#print axioms converse_sensitivity_in_witness
#print axioms q_does_not_determine_local_truth
#print axioms no_global_psr_entailment_of_safety_failure
#print axioms individual_without_collective_explanation
#print axioms not_quantifier_swap
#print axioms common_root_no_identity
end W17DoctrineFormal
