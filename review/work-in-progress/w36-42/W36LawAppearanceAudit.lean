import Init
namespace W36LawAppearanceAudit
structure World where
  capacity : Bool
  actualAppearance : Bool
  criterion : Bool
  knownFormula : Bool
def ofPattern (w : World) : Prop := w.actualAppearance=true ∧ w.criterion=true
def lawHolds (w : World) : Prop := ofPattern w → w.criterion=true
theorem law_every_preserving_case (w : World) : lawHolds w := fun h => h.2
theorem criterion_absent_not_ofPattern (w : World) (h : w.criterion=false) : ¬ ofPattern w := by
 intro hp
 have q:=hp.2
 rw [h] at q
 cases q
theorem actual_specificity_witness (w : World) (h : ofPattern w) : w.criterion=true := h.2
theorem capacity_not_deterministic : ∃ w : World, w.capacity=true ∧ w.actualAppearance=false :=
  ⟨⟨true,false,true,false⟩,rfl,rfl⟩
theorem real_relation_without_formulaKnowledge : ∃ w : World, ofPattern w ∧ w.knownFormula=false :=
  ⟨⟨true,true,true,false⟩,⟨rfl,rfl⟩,rfl⟩
#print axioms law_every_preserving_case
#print axioms criterion_absent_not_ofPattern
#print axioms actual_specificity_witness
#print axioms capacity_not_deterministic
#print axioms real_relation_without_formulaKnowledge
end W36LawAppearanceAudit
