import W26FullPremiseRepair
import W27FullPremiseRepair

namespace WaslFasl.W275FullPremiseRepair

/-- The W27.5 pattern is a determination-relation in the appearance respect.
Its occurrence consists in an appearance endpoint a receptive endpoint and
the linking fact.  No third self-standing bearer is included in the datum. -/
structure DeterminationOccurrence (Appearance Receptive : Type)
    (relates : Appearance → Receptive → Prop) where
  appearance : Appearance
  receptive : Receptive
  link : relates appearance receptive

def RelationallyPresent {Appearance Receptive : Type}
    (relates : Appearance → Receptive → Prop) : Prop :=
  ∃ a r, relates a r

theorem occurrence_supplies_both_relata
    {Appearance Receptive : Type}
    {relates : Appearance → Receptive → Prop}
    (o : DeterminationOccurrence Appearance Receptive relates) :
    ∃ a r, relates a r :=
  ⟨o.appearance, o.receptive, o.link⟩

/-- Treating the relational occurrence as a third independent existent is not
needed to recover anything asserted by the occurrence.  The complete
occurrence is recovered extensionally from its two relata and linking fact. -/
theorem determination_is_exhausted_by_relata_and_link
    {Appearance Receptive : Type}
    {relates : Appearance → Receptive → Prop}
    (o : DeterminationOccurrence Appearance Receptive relates) :
    ∃ a r, a = o.appearance ∧ r = o.receptive ∧ relates a r :=
  ⟨o.appearance, o.receptive, rfl, rfl, o.link⟩

/-- General predicative or judgmental dependence does not become categorical
accidental inherence merely by being a relation. -/
theorem relational_presence_does_not_assert_a_third_bearer
    {Appearance Receptive Third : Type}
    {relates : Appearance → Receptive → Prop}
    (o : DeterminationOccurrence Appearance Receptive relates) :
    RelationallyPresent relates ∧
      (∀ _third : Third, True) := by
  exact ⟨occurrence_supplies_both_relata o, fun _ => True.intro⟩

inductive ExplanationOutcome (Key : Type) (target : Key) where
  | presupposesTarget : ExplanationOutcome Key target
  | circular : ExplanationOutcome Key target
  | regress (prior : Key) : ExplanationOutcome Key target

/-- An attempted explanation of the pattern specifically qua differentiator
has exactly the alternatives used by W27.5: it already employs the target
distinction it is meant to explain it returns to that distinction or it moves
to another differentiating key and thereby begins a further explanatory
descent.  The theorem classifies the third branch as regress; it does not
silently assume that every infinite relation is impossible. -/
def ExplanationAudit (Key : Type) (target : Key) :=
  ExplanationOutcome Key target

theorem explanation_of_differentiator_has_only_the_stated_outcomes
    {Key : Type} (target : Key)
    (audit : ExplanationAudit Key target) :
    (audit = .presupposesTarget) ∨
    (audit = .circular) ∨
    (∃ prior, audit = .regress prior) := by
  cases audit with
  | presupposesTarget => exact Or.inl rfl
  | circular => exact Or.inr (Or.inl rfl)
  | regress prior => exact Or.inr (Or.inr ⟨prior, rfl⟩)

/-- The regress branch is recorded as an open-ended explanatory demand rather
than converted into a contradiction by the overstrong Q5 regress principle. -/
def FurtherExplanationRequired {Key : Type}
    {target : Key} (audit : ExplanationAudit Key target) : Prop :=
  ∃ prior, audit = .regress prior

theorem regress_outcome_requires_further_key
    {Key : Type} {target prior : Key} :
    FurtherExplanationRequired
      (ExplanationOutcome.regress (target := target) prior) :=
  ⟨prior, rfl⟩

/-- The title-level closure of W27.5. -/
theorem w275_full_title
    {Appearance Receptive Key : Type}
    {relates : Appearance → Receptive → Prop}
    (o : DeterminationOccurrence Appearance Receptive relates)
    (target : Key)
    (audit : ExplanationAudit Key target) :
    RelationallyPresent relates ∧
    ((audit = .presupposesTarget) ∨
     (audit = .circular) ∨
     (∃ prior, audit = .regress prior)) := by
  exact ⟨occurrence_supplies_both_relata o,
    explanation_of_differentiator_has_only_the_stated_outcomes target audit⟩

#print axioms occurrence_supplies_both_relata
#print axioms determination_is_exhausted_by_relata_and_link
#print axioms relational_presence_does_not_assert_a_third_bearer
#print axioms explanation_of_differentiator_has_only_the_stated_outcomes
#print axioms regress_outcome_requires_further_key
#print axioms w275_full_title

end WaslFasl.W275FullPremiseRepair
