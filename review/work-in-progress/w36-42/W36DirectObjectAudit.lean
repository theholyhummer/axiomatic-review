import Init
namespace W36DirectObjectAudit
structure State where
  present : Bool
  eligible : Bool
  external : Bool
def appearance (s : State) : Prop := s.present=true ∧ s.eligible=true
def actualDirect (s : State) : Prop := s.present=true ∧ s.eligible=true
theorem direct_appearance (s : State) (h : actualDirect s) : appearance s := h
theorem absence_blocks_direct (s : State) (h : s.present=false) : ¬ actualDirect s := by
  intro hd
  have hp := hd.1
  rw [h] at hp
  cases hp
theorem mental_presence_not_external :
    ∃ s : State, appearance s ∧ s.external=false :=
  ⟨⟨true,true,false⟩,⟨rfl,rfl⟩,rfl⟩
theorem direct_and_indirect_distinct :
    ∃ signal reference : State, actualDirect signal ∧ ¬ actualDirect reference :=
  ⟨⟨true,true,false⟩,⟨false,false,true⟩,⟨rfl,rfl⟩,by intro h; cases h.1⟩
theorem preserving_context_not_ontology :
    ∃ s t : State, appearance s ∧ appearance t ∧ s.external ≠ t.external :=
  ⟨⟨true,true,true⟩,⟨true,true,false⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,by decide⟩
#print axioms direct_appearance
#print axioms absence_blocks_direct
#print axioms mental_presence_not_external
#print axioms direct_and_indirect_distinct
#print axioms preserving_context_not_ontology
end W36DirectObjectAudit
