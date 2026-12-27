import Init
namespace MillSourcehood
-- A model of solely the stated materials: no substantive axiom of normative independence.
structure Material where
  desired : Bool
  goodForPerson : Bool
  goodForGroup : Bool
  greaterAggregate : Bool
  operationalSuccess : Bool
  distinctCenters : Bool
  oughtMaximize : Bool
  deriving DecidableEq

def bare (m : Material) : Prop := m.desired = true

def goodMaterial (m : Material) : Prop :=
  m.desired = true ∧ m.goodForPerson = true ∧ m.goodForGroup = true

def completeDescription (m : Material) : Prop :=
  goodMaterial m ∧ m.greaterAggregate = true ∧ m.operationalSuccess = true ∧ m.distinctCenters = true

def a : Material := ⟨true,true,true,true,true,true,true⟩
def b : Material := ⟨true,true,true,true,true,true,false⟩
def c : Material := ⟨true,false,false,true,true,true,false⟩

theorem desired_not_sufficient_for_individual_good : ¬ (∀ m, bare m → m.goodForPerson = true) := by
  intro h
  have bad := h c rfl
  contradiction

theorem good_not_sufficient_for_ought : ¬ (∀ m, goodMaterial m → m.oughtMaximize = true) := by
  intro h
  have bad := h b ⟨rfl,rfl,rfl⟩
  contradiction

theorem full_description_not_sufficient_for_ought : ¬ (∀ m, completeDescription m → m.oughtMaximize = true) := by
  intro h
  have bad := h b ⟨⟨rfl,rfl,rfl⟩,rfl,rfl,rfl⟩
  contradiction

theorem shared_description_different_ought : completeDescription a ∧ completeDescription b ∧ a.oughtMaximize ≠ b.oughtMaximize := by
  exact ⟨⟨⟨rfl,rfl,rfl⟩,rfl,rfl,rfl⟩,⟨⟨rfl,rfl,rfl⟩,rfl,rfl,rfl⟩,by decide⟩

-- Criterion admitted as normative bridge (not proved by the model, no condemnation of its truth).
def bridge (m : Material) : Prop := m.goodForGroup = true → m.greaterAggregate = true → m.oughtMaximize = true

theorem added_bridge_works (m : Material) (hm : completeDescription m) (hb : bridge m) : m.oughtMaximize = true :=
  hb hm.1.2.2 hm.2.1

-- For any truth assignment, the case split on rank is exhaustive and exclusive.
theorem value_case (v : Bool) : (v = true ∨ v = false) ∧ ¬ (v = true ∧ v = false) := by
  cases v <;> decide
#print axioms desired_not_sufficient_for_individual_good
#print axioms good_not_sufficient_for_ought
#print axioms full_description_not_sufficient_for_ought
#print axioms shared_description_different_ought
#print axioms added_bridge_works
#print axioms value_case
end MillSourcehood
