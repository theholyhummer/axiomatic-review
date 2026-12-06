import BookProofs

namespace WaslFasl.ConnectionsOneToFiveFinalClosure

namespace W1
theorem actual_change_from_two_stages {Stage : Type} (obtains : Stage → Prop)
    (before after : Stage) (prior : before ≠ after)
    (notBefore : ¬ obtains before) (atAfter : obtains after) :
    ∃ x y, x ≠ y ∧ ¬ obtains x ∧ obtains y :=
  ⟨before, after, prior, notBefore, atAfter⟩
#print axioms actual_change_from_two_stages
end W1

namespace W2
theorem no_final_limit_excludes_every_intrinsic_final
    {Limit : Type} (intrinsic final : Limit → Prop)
    (noFinal : ¬ ∃ l, final l) :
    ∀ l, intrinsic l → ¬ final l := by
  intro l _ hFinal
  exact noFinal ⟨l, hFinal⟩
#print axioms no_final_limit_excludes_every_intrinsic_final
end W2

namespace W3
structure ChangeFrame (Subject Form : Type)
    (before after : Subject → Form → Prop) where
  subject : Subject
  lost : Form
  gained : Form
  prior : before subject lost
  later : after subject gained

theorem one_change_has_one_bearer
    {Subject Form : Type} {before after : Subject → Form → Prop}
    (c : ChangeFrame Subject Form before after) :
    ∃ s, before s c.lost ∧ after s c.gained :=
  ⟨c.subject, c.prior, c.later⟩

theorem changing_the_ground_does_not_remove_the_bearer
    {Subject Form Ground : Type} {before after : Subject → Form → Prop}
    (c : ChangeFrame Subject Form before after)
    (ground : Subject → Ground → Prop) :
    ∃ s, before s c.lost ∧ after s c.gained :=
  one_change_has_one_bearer c

#print axioms one_change_has_one_bearer
#print axioms changing_the_ground_does_not_remove_the_bearer
end W3

namespace W4
theorem bare_occurrence_is_not_uniform_determination (caused : Prop) :
    ¬ (∀ taking : WaslFasl.MentalRelation.Taking Unit Bool Unit,
      ∃ D : (Prop × Prop) → Bool,
        ∀ role t, WaslFasl.MentalRelation.Endpoint taking role t →
          D (True, caused) = t) :=
  WaslFasl.WaslFourAuthorRevision.t18_revised_uniform_bare_determination_refuted caused

theorem intentional_presence_does_not_force_external_instance :
    ¬ (∀ (taking : WaslFasl.MentalRelation.Taking Unit Unit Unit)
        (registry : Unit → Unit → Prop) (t : Unit),
      WaslFasl.MentalRelation.ActualInTaking taking t →
      WaslFasl.MentalRelation.ExternallyInstantiated registry t) :=
  WaslFasl.WaslFourAuthorRevision.t19_revised_intentional_presence_not_external_entailment

#print axioms bare_occurrence_is_not_uniform_determination
#print axioms intentional_presence_does_not_force_external_instance
end W4

namespace W5
theorem distinct_occurrences_have_separator {A : Type} (a b : A) (h : a ≠ b) :
    ∃ P : A → Prop, P a ∧ ¬ P b := by
  refine ⟨fun x => x = a, rfl, ?_⟩
  intro hb
  exact h hb.symm

theorem referent_difference_from_separator {R : Type}
    (P : R → Prop) (a b : R) (ha : P a) (hb : ¬ P b) : a ≠ b := by
  intro same
  exact hb (same ▸ ha)

theorem distinct_appearances_can_share_one_referent :
    ∃ ref : Bool → Unit, false ≠ true ∧ ref false = ref true :=
  ⟨fun _ => (), by decide, rfl⟩

#print axioms distinct_occurrences_have_separator
#print axioms referent_difference_from_separator
#print axioms distinct_appearances_can_share_one_referent
end W5

end WaslFasl.ConnectionsOneToFiveFinalClosure
