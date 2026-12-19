import BookProofs

set_option warningAsError true

namespace PreliminariesOneAudit

/-- A search record distinguishes the inspected material from the external
extension governed by the definition. Conceptual completeness is recorded
separately from both fields. -/
structure SearchRecord (Candidate : Type) where
  inspected : Candidate → Prop
  conforms : Candidate → Prop
  conceptComplete : Prop

def NoCounterexampleFound {Candidate : Type} (record : SearchRecord Candidate) : Prop :=
  ¬ ∃ item, record.inspected item ∧ ¬ record.conforms item

def HasExternalMatch {Candidate : Type} (record : SearchRecord Candidate) : Prop :=
  ∃ item, record.conforms item

/-- A complete law and an empty inspection record can coexist with an
external inventory containing no matching item. -/
theorem complete_law_and_empty_search_can_lack_external_match :
    ∃ record : SearchRecord Bool,
      record.conceptComplete ∧ NoCounterexampleFound record ∧ ¬ HasExternalMatch record := by
  let record : SearchRecord Bool := {
    inspected := fun _ => False
    conforms := fun _ => False
    conceptComplete := True
  }
  refine ⟨record, True.intro, ?_, ?_⟩
  · rintro ⟨_, inspected, _⟩
    exact inspected
  · rintro ⟨_, conforms⟩
    exact conforms

/-- The absence of an encountered counterexample does not by itself entail
the positive witness required for external application. -/
theorem no_found_counterexample_alone_does_not_entail_external_match :
    ¬ (∀ (Candidate : Type) (record : SearchRecord Candidate),
      record.conceptComplete → NoCounterexampleFound record → HasExternalMatch record) := by
  intro claimed
  obtain ⟨record, complete, noCounterexample, noMatch⟩ :=
    complete_law_and_empty_search_can_lack_external_match
  exact noMatch (claimed Bool record complete noCounterexample)

#print axioms complete_law_and_empty_search_can_lack_external_match
#print axioms no_found_counterexample_alone_does_not_entail_external_match

end PreliminariesOneAudit
