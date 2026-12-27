import Init
namespace KantEthicsAudit
structure Model where
  generalForm : Bool
  canWill : Bool
  coherentEnd : Bool
  negativeFreedom : Bool
  intelligibleGround : Bool
  reportsConsciousness : Bool
  anotherCenter : Bool
  selfAsEndRepresentation : Bool
  categoricalOught : Bool
  absoluteValue : Bool
  deriving DecidableEq

def x : Model := ⟨true,true,true,true,true,true,true,true,true,true⟩
def y : Model := ⟨true,true,true,true,true,true,true,true,false,false⟩

def descriptive (m : Model) : Prop := m.generalForm = true ∧ m.canWill = true ∧ m.coherentEnd = true ∧ m.negativeFreedom = true ∧ m.intelligibleGround = true ∧ m.reportsConsciousness = true ∧ m.anotherCenter = true ∧ m.selfAsEndRepresentation = true

theorem form_does_not_generate_ought : ¬ (∀ m : Model, (m.generalForm = true ∧ m.canWill = true) → m.categoricalOught = true) := by
  intro h; have bad := h y ⟨rfl,rfl⟩; contradiction

theorem consistency_does_not_generate_ought : ¬ (∀ m : Model, m.coherentEnd = true → m.categoricalOught = true) := by
  intro h; have bad := h y rfl; contradiction

theorem negative_freedom_does_not_generate_ought : ¬ (∀ m : Model, (m.negativeFreedom = true ∧ m.intelligibleGround = true) → m.categoricalOught = true) := by
  intro h; have bad := h y ⟨rfl,rfl⟩; contradiction

theorem occurrence_does_not_generate_ought : ¬ (∀ m : Model, m.reportsConsciousness = true → m.categoricalOught = true) := by
  intro h; have bad := h y rfl; contradiction

theorem self_representation_does_not_generate_absolute_value : ¬ (∀ m : Model, m.selfAsEndRepresentation = true → m.absoluteValue = true) := by
  intro h; have bad := h y rfl; contradiction

theorem all_non_normative_material_retained : descriptive x ∧ descriptive y ∧ x.categoricalOught ≠ y.categoricalOught ∧ x.absoluteValue ≠ y.absoluteValue := by
  exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,by decide,by decide⟩

theorem all_descriptive_material_does_not_generate_ought : ¬ (∀ m : Model, descriptive m → m.categoricalOught = true) := by
  intro h; have bad := h y ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩; contradiction

def normativeBridge (m : Model) : Prop := descriptive m → m.categoricalOught = true
theorem bridge_changes_material (m : Model) (h : descriptive m) (b : normativeBridge m) : m.categoricalOught = true := b h

theorem exhaustive_test (a : Bool) : (a = true ∨ a = false) ∧ ¬(a = true ∧ a = false) := by cases a <;> decide
#print axioms form_does_not_generate_ought
#print axioms consistency_does_not_generate_ought
#print axioms negative_freedom_does_not_generate_ought
#print axioms occurrence_does_not_generate_ought
#print axioms self_representation_does_not_generate_absolute_value
#print axioms all_non_normative_material_retained
#print axioms all_descriptive_material_does_not_generate_ought
#print axioms bridge_changes_material
#print axioms exhaustive_test
end KantEthicsAudit
