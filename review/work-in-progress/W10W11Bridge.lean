namespace W10W11Bridge
inductive Form where | a | b deriving DecidableEq
inductive Bearer where | a | b deriving DecidableEq
def first : Bearer → Prop := fun _ => True
def hasActualSpecies : Bearer → Prop := fun _ => False
def capacity : Bearer → Form → Prop
  | .a, .a => True
  | .b, .b => True
  | _, _ => False
theorem allBearersAreFirstWithoutActualSpecies :
    ∀ x, first x ∧ ¬ hasActualSpecies x := by
  intro x
  exact ⟨True.intro, fun h => h⟩
theorem eachHasCapacity : ∀ b, ∃ f, capacity b f := by
  intro b
  cases b
  · exact ⟨.a, True.intro⟩
  · exact ⟨.b, True.intro⟩
theorem eachFormHasFirstBearer : ∀ f, ∃ b, first b ∧ capacity b f := by
  intro f
  cases f
  · exact ⟨.a, True.intro, True.intro⟩
  · exact ⟨.b, True.intro, True.intro⟩
theorem noUniversalBearer : ¬ ∃ b, ∀ f, capacity b f := by
  rintro ⟨b,h⟩
  cases b
  · exact h .b
  · exact h .a
theorem noBoundNoActualSpeciesDoNotCoincide :
  (∀ b, first b ∧ ¬ hasActualSpecies b) ∧
  (∀ f, ∃ b, first b ∧ capacity b f) ∧
  ¬ ∃ b, ∀ f, capacity b f :=
    ⟨allBearersAreFirstWithoutActualSpecies, eachFormHasFirstBearer, noUniversalBearer⟩
end W10W11Bridge
#print axioms W10W11Bridge.allBearersAreFirstWithoutActualSpecies
#print axioms W10W11Bridge.eachHasCapacity
#print axioms W10W11Bridge.eachFormHasFirstBearer
#print axioms W10W11Bridge.noUniversalBearer
#print axioms W10W11Bridge.noBoundNoActualSpeciesDoNotCoincide
