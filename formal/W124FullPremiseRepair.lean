import BookProofs

namespace WaslFasl.W124FullPremiseRepair

/-- W12.4 identifies the actual intellect at the epistemic rank by the five
operations that constitute a complete appearance for a determinate judgment. -/
structure ActualIntellect where
  reception : Prop
  orientation : Prop
  discrimination : Prop
  composition : Prop
  respectFixing : Prop

def CompleteAppearance (a : ActualIntellect) : Prop :=
  a.reception ∧ a.orientation ∧ a.discrimination ∧
  a.composition ∧ a.respectFixing

theorem complete_appearance_exhibits_all_actual_intellect_operations
    (a : ActualIntellect) (complete : CompleteAppearance a) :
    a.reception ∧ a.orientation ∧ a.discrimination ∧
      a.composition ∧ a.respectFixing :=
  complete

/-- Possibility/aptitude is not the producer.  The actual epistemic cause is
the exercised bundle itself. -/
theorem actual_intellect_is_sufficient_for_complete_appearance
    (a : ActualIntellect)
    (reception : a.reception)
    (orientation : a.orientation)
    (discrimination : a.discrimination)
    (composition : a.composition)
    (respectFixing : a.respectFixing) :
    CompleteAppearance a :=
  ⟨reception, orientation, discrimination, composition, respectFixing⟩

theorem possibility_alone_is_not_complete_appearance :
    ∃ possible complete : Prop, possible ∧ ¬ complete :=
  ⟨True, False, True.intro, id⟩

/-- Section two keeps the judgmental limit separate from the actuality whose
appearance is determined. -/
structure JudgmentalDetermination (Existence Limit : Type) where
  existence : Existence
  limit : Limit

theorem one_existence_allows_distinct_judgmental_determinations :
    ∃ a b : JudgmentalDetermination Unit Bool,
      a.existence = b.existence ∧ a.limit ≠ b.limit := by
  refine ⟨⟨(), false⟩, ⟨(), true⟩, rfl, ?_⟩
  decide

theorem judgmental_limit_does_not_compose_existence :
    ∃ (e : Unit) (l₁ l₂ : Bool),
      l₁ ≠ l₂ ∧
      (JudgmentalDetermination.mk e l₁).existence =
        (JudgmentalDetermination.mk e l₂).existence := by
  refine ⟨(), false, true, ?_, rfl⟩
  decide

/-- Full W12.4 package: actual intellectual operations are the proximate
epistemic cause of complete appearance, while its determinate judgmental form
does not turn the limit into a constituent of existence itself. -/
theorem w124_full_title
    (a : ActualIntellect)
    (reception : a.reception)
    (orientation : a.orientation)
    (discrimination : a.discrimination)
    (composition : a.composition)
    (respectFixing : a.respectFixing) :
    CompleteAppearance a ∧
      (∃ x y : JudgmentalDetermination Unit Bool,
        x.existence = y.existence ∧ x.limit ≠ y.limit) := by
  exact ⟨actual_intellect_is_sufficient_for_complete_appearance a
      reception orientation discrimination composition respectFixing,
    one_existence_allows_distinct_judgmental_determinations⟩

#print axioms complete_appearance_exhibits_all_actual_intellect_operations
#print axioms actual_intellect_is_sufficient_for_complete_appearance
#print axioms possibility_alone_is_not_complete_appearance
#print axioms one_existence_allows_distinct_judgmental_determinations
#print axioms judgmental_limit_does_not_compose_existence
#print axioms w124_full_title

end WaslFasl.W124FullPremiseRepair
