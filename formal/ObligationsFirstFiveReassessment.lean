import BookProofs

set_option warningAsError true

namespace WaslFasl.ObligationsFirstFiveReassessment

theorem obligation1_middle_gap_allows_direct_endpoint_relation :
    ∃ (present : Nat → Prop) (rel : Nat → Nat → Prop),
      present 0 ∧ ¬ present 1 ∧ present 2 ∧ rel 0 2 ∧
      (∀ x y, rel x y → present x ∧ present y) :=
  WaslFasl.NumericalRestoration.direct_relation_with_empty_middle

theorem obligation2_completed_totality_can_be_nonwellfounded :
    (∀ w t x, WaslFasl.CompletedRegressIndependence.occurs w t x →
      WaslFasl.CompletedRegressIndependence.completeAt w t x) ∧
    ¬ WellFounded WaslFasl.CompletedRegressIndependence.precedes := by
  exact ⟨WaslFasl.CompletedRegressIndependence.every_actual_fact_has_completed_totality,
    WaslFasl.CompletedRegressIndependence.order_not_wellfounded⟩

theorem obligation3_rank_deficit_from_unique_absolute
    {A : Type} (absolute deficit : A → Prop) (u x : A)
    (unique : ∀ y, absolute y → y = u)
    (distinct : x ≠ u)
    (deficitIff : ∀ y, deficit y ↔ ¬ absolute y) :
    deficit x := by
  apply (deficitIff x).2
  intro hx
  exact distinct (unique x hx)

theorem obligation3_internal_denial_is_inconsistent
    {B M T : Prop} (b : B)
    (consequence : B → M) (internal : B → T)
    (decisive : B → T → ¬ M) : False :=
  decisive b (internal b) (consequence b)

theorem obligation4_internal_denial_is_inconsistent
    {B M T : Prop} (b : B)
    (consequence : B → M) (internal : B → T)
    (decisive : B → T → ¬ M) : False :=
  decisive b (internal b) (consequence b)

theorem obligation5_attribute_nonselfstanding_conflicts_with_denial
    {A : Type} (standsByItself : A → Prop) (attr : A)
    (standingBySubject : ¬ standsByItself attr)
    (deniesAllNonIndependence : ¬ (¬ standsByItself attr)) :
    False :=
  deniesAllNonIndependence standingBySubject

end WaslFasl.ObligationsFirstFiveReassessment
