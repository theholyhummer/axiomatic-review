import Std

set_option warningAsError true

namespace WaslFasl.PreliminariesMinusOneAudit

-- The quantified failure-extraction step in ت5 at document:00554–00562.
def RefutedUniformImpliesWitness : Prop :=
  ∀ (domain predicate : Bool → Prop),
    (¬ ∀ b, domain b → predicate b) → ∃ b, domain b ∧ ¬ predicate b

-- Varying the domain while keeping Bool as the carrier is legitimate in
-- the universal reading of ت4/ت5. This shows the classical burden exactly.
theorem t5_witness_extraction_implies_excluded_middle
    (extract : RefutedUniformImpliesWitness) (p : Prop) : p ∨ ¬ p := by
  let domain : Bool → Prop := fun b => if b then p else True
  let predicate : Bool → Prop := fun b => if b then False else p
  have refusal : ¬ ∀ b, domain b → predicate b := by
    intro uniform
    have positive : p := uniform false True.intro
    exact uniform true positive
  obtain ⟨resource, member, fails⟩ := extract domain predicate refusal
  cases resource with
  | false => exact Or.inr fails
  | true => exact Or.inl member

theorem excluded_middle_implies_t5_witness_extraction
    (excludedMiddle : ∀ p : Prop, p ∨ ¬ p) : RefutedUniformImpliesWitness := by
  intro domain predicate notUniform
  cases excludedMiddle (∃ b, domain b ∧ ¬ predicate b) with
  | inl witness => exact witness
  | inr noWitness =>
    have uniform : ∀ b, domain b → predicate b := by
      intro b member
      cases excludedMiddle (predicate b) with
      | inl present => exact present
      | inr absent => exact False.elim (noWitness ⟨b, member, absent⟩)
    exact False.elim (notUniform uniform)

-- document:00433–00437 and document:00439. A proposition true of the
-- registered witness does not determine how it fares at every resource.
theorem a_witness_does_not_establish_universality :
    ∃ predicate : Bool → Prop,
      predicate true ∧ ¬ ∀ resource, predicate resource :=
  ⟨fun resource => resource = true, rfl, fun general => nomatch general false⟩

-- document:00771 joins two independent questions as if both had the same
-- answer. This checks the classical omission independently of decidability.
theorem both_or_neither_is_not_exhaustive :
    ∃ first second : Prop,
      ¬ ((first ∧ second) ∨ (¬ first ∧ ¬ second)) := by
  refine ⟨True, False, ?_⟩
  intro proposedDivision
  cases proposedDivision with
  | inl both => exact both.2
  | inr neither => exact neither.1 True.intro

-- document:00753–00763. Exact complementarity needs the mixed cases:
-- refuting completeness does not assert that every component is absent.
theorem denying_full_determination_need_not_remove_each_component :
    ∃ content target respect : Prop,
      ¬ (content ∧ target ∧ respect) ∧ ¬ (¬ content ∧ ¬ target ∧ ¬ respect) := by
  refine ⟨True, True, False, ?_, ?_⟩
  · exact fun asserted => asserted.2.2
  · exact fun denied => denied.1 True.intro

-- A completed judgment supplies the disjunction, which is absent from
-- the arbitrary-member assumption in ق2 at document:00576–00581.
theorem q2_from_completed_judgments {Resource : Type} {domain predicate : Resource → Prop}
    (complete : ∀ r, domain r → predicate r ∨ ¬ predicate r)
    (noFailure : ¬ ∃ r, domain r ∧ ¬ predicate r) :
    ∀ r, domain r → predicate r := by
  intro resource member
  cases complete resource member with
  | inl present => exact present
  | inr absent => exact False.elim (noFailure ⟨resource, member, absent⟩)

theorem double_negated_witness_from_completed_judgments {Resource : Type}
    {domain predicate : Resource → Prop}
    (complete : ∀ r, domain r → predicate r ∨ ¬ predicate r)
    (notUniform : ¬ ∀ r, domain r → predicate r) :
    ¬ ¬ ∃ r, domain r ∧ ¬ predicate r :=
  fun deniedWitness => notUniform (q2_from_completed_judgments complete deniedWitness)

theorem t5_from_completed_judgments_and_completed_witness_test {Resource : Type}
    {domain predicate : Resource → Prop}
    (complete : ∀ r, domain r → predicate r ∨ ¬ predicate r)
    (completeWitnessTest :
      (∃ r, domain r ∧ ¬ predicate r) ∨ ¬ ∃ r, domain r ∧ ¬ predicate r)
    (notUniform : ¬ ∀ r, domain r → predicate r) :
    ∃ r, domain r ∧ ¬ predicate r := by
  cases completeWitnessTest with
  | inl witness => exact witness
  | inr notAWitness =>
    exact False.elim (double_negated_witness_from_completed_judgments
      complete notUniform notAWitness)

private theorem closedListDecision {Resource : Type} {predicate : Resource → Prop}
    (resources : List Resource) (complete : ∀ r ∈ resources, predicate r ∨ ¬ predicate r) :
    (∀ r ∈ resources, predicate r) ∨ ∃ r, r ∈ resources ∧ ¬ predicate r := by
  induction resources with
  | nil =>
    exact Or.inl (fun _ member => nomatch member)
  | cons head tail previous =>
    have headVerdict := complete head List.mem_cons_self
    have tailVerdict := previous (fun r member => complete r (List.mem_cons_of_mem head member))
    rcases headVerdict with headPresent | headAbsent
    · rcases tailVerdict with allPresent | ⟨r, member, fails⟩
      · refine Or.inl fun r member => ?_
        cases member with
        | head => exact headPresent
        | tail _ inTail => exact allPresent r inTail
      · exact Or.inr ⟨r, List.mem_cons_of_mem head member, fails⟩
    · exact Or.inr ⟨head, List.mem_cons_self, headAbsent⟩

-- This is an alternative way of providing a complete witness test. It
-- needs actual exhaustive enumeration and verdicts, absent at document:00556.
theorem t5_from_finite_completed_domain {Resource : Type} {domain predicate : Resource → Prop}
    (resources : List Resource) (covers : ∀ r, domain r ↔ r ∈ resources)
    (complete : ∀ r, domain r → predicate r ∨ ¬ predicate r)
    (notUniform : ¬ ∀ r, domain r → predicate r) :
    ∃ r, domain r ∧ ¬ predicate r := by
  rcases closedListDecision resources
      (fun r member => complete r ((covers r).mpr member)) with uniform | ⟨r, member, fails⟩
  · exact False.elim (notUniform (fun r inDomain => uniform r ((covers r).mp inDomain)))
  · exact ⟨r, (covers r).mpr member, fails⟩

#print axioms t5_witness_extraction_implies_excluded_middle
#print axioms excluded_middle_implies_t5_witness_extraction
#print axioms a_witness_does_not_establish_universality
#print axioms both_or_neither_is_not_exhaustive
#print axioms denying_full_determination_need_not_remove_each_component

#print axioms q2_from_completed_judgments
#print axioms double_negated_witness_from_completed_judgments
#print axioms t5_from_completed_judgments_and_completed_witness_test
#print axioms t5_from_finite_completed_domain

end WaslFasl.PreliminariesMinusOneAudit
