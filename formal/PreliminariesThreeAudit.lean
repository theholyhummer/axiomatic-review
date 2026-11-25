/- قبلي 3 — حساب نطاق الشروط الفعلية، وفصل الإغلاق عن حق التسويغ والمطابقة.
   لا يُترجَم استعمال شرطٍ في الاستدلال إلى إثبات صلاحيته المستقلة. -/
namespace PreliminariesThreeAudit

def CoversUse {Judgment Evidence : Type}
    (active : Judgment → Prop) (requires : Judgment → Evidence → Prop)
    (domain : Evidence → Prop) : Prop :=
  ∀ j e, active j → requires j e → domain e

def ActualFootprint {Judgment Evidence : Type}
    (active : Judgment → Prop) (requires : Judgment → Evidence → Prop)
    (e : Evidence) : Prop :=
  ∃ j, active j ∧ requires j e

/-- document:02791–02792, document:02818–02823, document:02928.
    Inclusion in the actual footprint uses occurrence, not normative adequacy. -/
theorem footprint_covers_use {Judgment Evidence : Type}
    (active : Judgment → Prop) (requires : Judgment → Evidence → Prop) :
    CoversUse active requires (ActualFootprint active requires) := by
  intro j e occurring dependency
  exact ⟨j, occurring, dependency⟩

theorem footprint_least {Judgment Evidence : Type}
    {active : Judgment → Prop} {requires : Judgment → Evidence → Prop}
    {domain : Evidence → Prop} (cover : CoversUse active requires domain)
    {e : Evidence} (used : ActualFootprint active requires e) : domain e := by
  obtain ⟨j, occurring, dependency⟩ := used
  exact cover j e occurring dependency

/-- document:02848–02865. Membership checked in its actual state permits revision. -/
theorem changing_rules_are_compatible_with_footprint_closure :
    ∃ (required : Bool → Unit → Bool → Prop),
        CoversUse (fun _ => True) (required false)
          (ActualFootprint (fun _ => True) (required false)) ∧
        CoversUse (fun _ => True) (required true)
          (ActualFootprint (fun _ => True) (required true)) ∧
        ActualFootprint (fun _ => True) (required true) true ∧
        ¬ ActualFootprint (fun _ => True) (required false) true := by
  refine ⟨fun state _ evidence => evidence = state,
    footprint_covers_use _ _, footprint_covers_use _ _, ⟨(), trivial, rfl⟩, ?_⟩
  rintro ⟨_, _, impossible⟩
  cases impossible

/-- document:02922–02924, document:02949. A covered premise need not have
    evidential calibration, and closure need not make a material conclusion true. -/
theorem closure_does_not_entail_calibration_or_truth :
    ∃ (active : Unit → Prop) (requires : Unit → Unit → Prop)
        (calibrated : Unit → Prop) (matchesWorld : Unit → Prop),
      CoversUse active requires (ActualFootprint active requires) ∧
      active () ∧ requires () () ∧ ¬ calibrated () ∧ ¬ matchesWorld () := by
  refine ⟨fun _ => True, fun _ _ => True, fun _ => False, fun _ => False,
    footprint_covers_use _ _, trivial, trivial, ?_, ?_⟩
  · intro impossible
    exact impossible
  · intro impossible
    exact impossible

/-- document:02871–02875. The same function in the same act and respect
    is required and denied only by the qualified refutation that denies its use. -/
theorem no_refutation_that_denies_its_own_condition {Refutation Uses : Prop}
    (use_for_refutation : Refutation → Uses)
    (denial_in_same_respect : Refutation → ¬ Uses) : ¬ Refutation := by
  intro refutation
  exact denial_in_same_respect refutation (use_for_refutation refutation)

/-- document:02888, document:02913. Self-application of the universal testability
    requirement is warranted only when the premise covers the rule itself. -/
theorem universal_test_does_not_accept_untestable_instance {Claim : Type}
    {accepted testable : Claim → Prop}
    (universal_test : ∀ p, accepted p → testable p) {p : Claim}
    (untestable : ¬ testable p) : ¬ accepted p := by
  intro accepted_rule
  exact untestable (universal_test p accepted_rule)

/-- document:02911–02920. Testability as empirical demarcation is weaker than
    testability as a universal condition on admissible reasoning. -/
theorem demarcation_does_not_require_every_accepted_claim_to_be_testable :
    ∃ (empirical testable accepted : Bool → Prop),
      (∀ p, empirical p → testable p) ∧
      (∃ p, accepted p ∧ ¬ testable p) := by
  refine ⟨fun p => p = true, fun p => p = true, fun _ => True, ?_, ?_⟩
  · intro _ h
    exact h
  · refine ⟨false, trivial, ?_⟩
    intro impossible
    cases impossible

/-- The declared foundational premise is applied to the very right used in the act. -/
theorem appliesDeclaredFoundationToActualBinding {Node : Type} {Binding Right : Prop}
    {originInNetwork : Node → Prop}
    (bindingHasRight : Binding → Right)
    (declaredFoundation : Right → ∃ node, originInNetwork node) :
    Binding → ∃ node, originInNetwork node :=
  fun binding => declaredFoundation (bindingHasRight binding)

/-- A change can block a test without providing independent support for its acceptance. -/
theorem blockingAnObjectionDoesNotEntailWarrant :
    ¬ (∀ blocks hasWarrant : Prop, blocks → hasWarrant) :=
  fun entailment => entailment True False True.intro

#print axioms footprint_covers_use
#print axioms footprint_least
#print axioms changing_rules_are_compatible_with_footprint_closure
#print axioms closure_does_not_entail_calibration_or_truth
#print axioms no_refutation_that_denies_its_own_condition
#print axioms universal_test_does_not_accept_untestable_instance
#print axioms demarcation_does_not_require_every_accepted_claim_to_be_testable
#print axioms appliesDeclaredFoundationToActualBinding
#print axioms blockingAnObjectionDoesNotEntailWarrant

end PreliminariesThreeAudit
