import ZEthicsIntegration
import W0FullPremiseRepair
import W28W32W35StrictClosure

set_option warningAsError true

namespace WaslFasl.EthicsDerivedConnections

namespace C47

def TransferValid {W : Type} (materials conclusion : W → Prop) : Prop :=
  ∀ w, materials w → conclusion w

def Counterexample {W : Type} (materials conclusion : W → Prop) : Prop :=
  ∃ w, materials w ∧ ¬ conclusion w

inductive TransferClass
  | identity
  | validExtension
  | invalidExtension
  deriving DecidableEq

def ClassifiesTransfer (same valid : Prop) : TransferClass → Prop
  | .identity => same
  | .validExtension => ¬ same ∧ valid
  | .invalidExtension => ¬ same ∧ ¬ valid

theorem transfer_class_exhaustive
    (same valid : Prop)
    (sameCut : same ∨ ¬ same)
    (validCut : valid ∨ ¬ valid) :
    ∃ c, ClassifiesTransfer same valid c := by
  cases sameCut with
  | inl hs =>
      exact ⟨.identity, hs⟩
  | inr hns =>
      cases validCut with
      | inl hv =>
          exact ⟨.validExtension, hns, hv⟩
      | inr hnv =>
          exact ⟨.invalidExtension, hns, hnv⟩

theorem valid_transfer_has_no_counterexample
    {W : Type} (materials conclusion : W → Prop)
    (h : TransferValid materials conclusion) :
    ¬ Counterexample materials conclusion := by
  rintro ⟨w, hm, hn⟩
  exact hn (h w hm)

theorem counterexample_refutes_transfer
    {W : Type} (materials conclusion : W → Prop)
    (h : Counterexample materials conclusion) :
    ¬ TransferValid materials conclusion := by
  intro valid
  obtain ⟨w, hm, hn⟩ := h
  exact hn (valid w hm)

theorem identity_transfer
    {W : Type} (claim : W → Prop) :
    TransferValid claim claim := by
  intro w h
  exact h

theorem strengthened_material_can_close_transfer
    {W : Type} (materials added conclusion : W → Prop)
    (h : ∀ w, materials w → added w → conclusion w) :
    TransferValid (fun w => materials w ∧ added w) conclusion := by
  intro w hm
  exact h w hm.1 hm.2

theorem added_material_must_exclude_counterexample
    {W : Type} (materials added conclusion : W → Prop)
    (valid : TransferValid (fun w => materials w ∧ added w) conclusion)
    {w : W} (hm : materials w) (hn : ¬ conclusion w) :
    ¬ added w := by
  intro ha
  exact hn (valid w ⟨hm, ha⟩)

end C47

namespace C48

def BareAppearanceEntailsNaturalExternality : Prop :=
  ∀ (appears naturalExternal : Bool → Prop),
    appears false → naturalExternal false

theorem bare_appearance_does_not_entail_natural_externality :
    ¬ BareAppearanceEntailsNaturalExternality := by
  intro h
  obtain ⟨appears, naturalExternal, ha, hne⟩ :=
    WaslFasl.W0FullPremiseRepair.bare_appearance_does_not_assert_natural_externality
  exact hne (h appears naturalExternal ha)

theorem true_appearance_external_reference_uses_prior_criterion
    {A : Type} (t : WaslFasl.W0FullPremiseRepair.TrueAppearanceJudgment A) :
    ∃ reference,
      t.prior reference t.judgment ∧
      ¬ t.prior t.judgment reference :=
  WaslFasl.W0FullPremiseRepair.true_appearance_judgment_indicates_probative_external t

theorem sensory_role_is_not_intellectual_appearance :
    WaslFasl.W32FullPremiseRepair.CognitiveRole.sensoryPreparation ≠
      WaslFasl.W32FullPremiseRepair.CognitiveRole.intellectualAppearance :=
  WaslFasl.W32FullPremiseRepair.sensory_role_is_not_intellectual_appearance

theorem sensory_role_is_not_intellectual_alert :
    WaslFasl.W32FullPremiseRepair.CognitiveRole.sensoryPreparation ≠
      WaslFasl.W32FullPremiseRepair.CognitiveRole.intellectualAlert :=
  WaslFasl.W32FullPremiseRepair.sensory_role_is_not_intellectual_alert

theorem sensory_occurrence_alone_does_not_entail_discrimination :
    ∃ (sensePresent discriminatedMeaning : Bool → Prop),
      sensePresent true ∧ ¬ discriminatedMeaning true :=
  WaslFasl.W28W32W35StrictClosure.W32.sensory_occurrence_alone_does_not_entail_intellectual_discrimination

theorem practical_use_does_not_entail_justification :
    ¬ WaslFasl.W35FullPremiseRepair.PracticalEntailsJustification :=
  WaslFasl.W35FullPremiseRepair.practical_use_does_not_entail_epistemic_justification

theorem practical_success_does_not_entail_truth :
    ¬ WaslFasl.W35FullPremiseRepair.SuccessEntailsTruth :=
  WaslFasl.W35FullPremiseRepair.practical_success_does_not_entail_theoretical_truth

inductive SensoryRouteClass
  | dependent
  | nondependent
  deriving DecidableEq

def ClassifiesSensoryRoute (fullyDetermined : Prop) : SensoryRouteClass → Prop
  | .dependent => fullyDetermined
  | .nondependent => ¬ fullyDetermined

theorem sensory_route_class_exhaustive
    (fullyDetermined : Prop)
    (cut : fullyDetermined ∨ ¬ fullyDetermined) :
    ∃ c, ClassifiesSensoryRoute fullyDetermined c := by
  cases cut with
  | inl h => exact ⟨.dependent, h⟩
  | inr h => exact ⟨.nondependent, h⟩

def DeterminedBy {W S A : Type} (sense : W → S) (added : W → A) : Prop :=
  ∀ x y, sense x = sense y → added x = added y

theorem dependent_processing_preserves_equal_input
    {W S P : Type} (sense : W → S) (process : S → P)
    {x y : W} (same : sense x = sense y) :
    process (sense x) = process (sense y) :=
  congrArg process same

theorem independent_material_refutes_determination
    {W S A : Type} (sense : W → S) (added : W → A)
    {x y : W} (sameSense : sense x = sense y)
    (differentAdded : added x ≠ added y) :
    ¬ DeterminedBy sense added := by
  intro h
  exact differentAdded (h x y sameSense)

end C48

namespace C49

inductive EvidenceRoute
  | direct
  | sensory
  | nonSensory
  | mixed
  deriving DecidableEq

def ClassifiesEvidenceRoute
    (mediated allSensory allNonSensory : Prop) : EvidenceRoute → Prop
  | .direct => ¬ mediated
  | .sensory => mediated ∧ allSensory
  | .nonSensory => mediated ∧ ¬ allSensory ∧ allNonSensory
  | .mixed => mediated ∧ ¬ allSensory ∧ ¬ allNonSensory

theorem evidence_route_exhaustive_from_cuts
    (mediated allSensory allNonSensory : Prop)
    (mediatedCut : mediated ∨ ¬ mediated)
    (sensoryCut : allSensory ∨ ¬ allSensory)
    (nonSensoryCut : allNonSensory ∨ ¬ allNonSensory) :
    ∃ r, ClassifiesEvidenceRoute mediated allSensory allNonSensory r := by
  cases mediatedCut with
  | inr hnm =>
      exact ⟨.direct, hnm⟩
  | inl hm =>
      cases sensoryCut with
      | inl hs =>
          exact ⟨.sensory, hm, hs⟩
      | inr hns =>
          cases nonSensoryCut with
          | inl hn =>
              exact ⟨.nonSensory, hm, hns, hn⟩
          | inr hnn =>
              exact ⟨.mixed, hm, hns, hnn⟩

theorem mind_concept_alone_does_not_force_plurality :
    ∃ (Mind : Type), Nonempty Mind ∧ ¬ ∃ a b : Mind, a ≠ b := by
  refine ⟨Unit, ⟨()⟩, ?_⟩
  rintro ⟨a, b, different⟩
  exact different (Subsingleton.elim a b)

end C49

namespace C50

/-- Diagnostic retained from the prior basis: the source partition by itself
still admits two numerical centers through an individual constitutive
differentiator.  These declarations establish why the later local axioms are
a genuine extension rather than a hidden derivation from the old partition. -/

inductive DifferenceKind
  | constitutive
  | external
  | primitive

def BareCenter (_ : Bool) : Prop := True

theorem shared_center_kind_allows_two_numerical_bearers :
    ∃ a b : Bool, BareCenter a ∧ BareCenter b ∧ a ≠ b := by
  exact ⟨false, true, True.intro, True.intro, by decide⟩

def SampleDifferentiates :
    DifferenceKind → Bool → Bool → Prop
  | .constitutive, a, b => a ≠ b
  | .external, _, _ => False
  | .primitive, _, _ => False

theorem source_partition_allows_individual_constitutive_difference :
    (∀ {a b : Bool}, a ≠ b →
      ∃ k, SampleDifferentiates k a b) ∧
    (∃ a b : Bool,
      a ≠ b ∧ SampleDifferentiates .constitutive a b) := by
  constructor
  · intro a b different
    exact ⟨.constitutive, different⟩
  · refine ⟨false, true, by decide, ?_⟩
    change false ≠ true
    decide

theorem no_constitutive_source_is_not_forced :
    ¬ (∀ {a b : Bool},
      ¬ SampleDifferentiates .constitutive a b) := by
  intro h
  have source : SampleDifferentiates .constitutive false true := by
    change false ≠ true
    decide
  exact h source

structure SourceTheory (Center : Type) where
  differentiates : DifferenceKind → Center → Center → Prop
  equality_cut :
    ∀ a b : Center, a = b ∨ a ≠ b
  distinct_has_source :
    ∀ {a b : Center}, a ≠ b → ∃ k, differentiates k a b
  no_external_source :
    ∀ {a b : Center}, ¬ differentiates .external a b
  no_primitive_source :
    ∀ {a b : Center}, ¬ differentiates .primitive a b

def ConstitutiveEliminated
    {Center : Type} (theory : SourceTheory Center) : Prop :=
  ∀ {a b : Center}, ¬ theory.differentiates .constitutive a b

theorem distinct_centers_force_constitutive_source_after_other_eliminations
    {Center : Type}
    (theory : SourceTheory Center)
    {a b : Center}
    (different : a ≠ b) :
    theory.differentiates .constitutive a b := by
  obtain ⟨kind, source⟩ := theory.distinct_has_source different
  cases kind with
  | constitutive =>
      exact source
  | external =>
      exact False.elim (theory.no_external_source source)
  | primitive =>
      exact False.elim (theory.no_primitive_source source)

def SampleSourceTheory : SourceTheory Bool := {
  differentiates := SampleDifferentiates
  equality_cut := by
    intro a b
    cases a <;> cases b
    · exact Or.inl rfl
    · exact Or.inr (by decide)
    · exact Or.inr (by decide)
    · exact Or.inl rfl
  distinct_has_source := by
    intro a b different
    exact ⟨.constitutive, different⟩
  no_external_source := by
    intro a b source
    exact source
  no_primitive_source := by
    intro a b source
    exact source
}

theorem source_partition_with_external_and_primitive_eliminated_allows_two_centers :
    ∃ theory : SourceTheory Bool,
      ∃ a b : Bool,
        a ≠ b ∧ theory.differentiates .constitutive a b := by
  refine ⟨SampleSourceTheory, false, true, by decide, ?_⟩
  change false ≠ true
  decide

theorem constitutive_elimination_is_not_derivable_from_source_partition :
    ¬ ConstitutiveEliminated SampleSourceTheory := by
  intro eliminated
  have source :
      SampleSourceTheory.differentiates .constitutive false true := by
    change false ≠ true
    decide
  exact eliminated source


theorem conditional_all_centers_identical
    {Center : Type}
    (theory : SourceTheory Center)
    (noConstitutive : ConstitutiveEliminated theory)
    (a b : Center) :
    a = b := by
  cases theory.equality_cut a b with
  | inl same =>
      exact same
  | inr different =>
      exact False.elim
        (noConstitutive
          (distinct_centers_force_constitutive_source_after_other_eliminations
            theory different))

theorem conditional_no_other_mind
    {Center : Type}
    (theory : SourceTheory Center)
    (noConstitutive : ConstitutiveEliminated theory)
    (canonical : Center) :
    ¬ ∃ other : Center, other ≠ canonical := by
  rintro ⟨other, different⟩
  exact different
    (conditional_all_centers_identical
      theory noConstitutive other canonical)

theorem conditional_no_two_distinct_minds
    {Center : Type}
    (theory : SourceTheory Center)
    (noConstitutive : ConstitutiveEliminated theory) :
    ¬ ∃ a b : Center, a ≠ b := by
  rintro ⟨a, b, different⟩
  exact different
    (conditional_all_centers_identical theory noConstitutive a b)

theorem external_reality_compatible_with_a_single_center_model :
    ∃ (Center External : Type),
      Nonempty Center ∧ Nonempty External ∧
      (∀ a b : Center, a = b) := by
  exact ⟨Unit, Bool, ⟨()⟩, ⟨true⟩,
    fun a b => Subsingleton.elim a b⟩


/-- The C50 axiomatic basis is decomposed into three independently weaker
principles.  No field says that every judgment already has the canonical
bearer.  The closure follows only after combining actual-center coverage,
unity of the exact total-awareness token, and preservation of the bearer from
an actual judgment constituent to that total-awareness token. -/
def CenterCoverage
    {Center Judgment : Type}
    (actual : Judgment → Prop)
    (bearer : Judgment → Center) : Prop :=
  ∀ c : Center, ∃ j : Judgment, actual j ∧ bearer j = c

def OneExactTotal
    {Judgment Total : Type}
    (actual : Judgment → Prop)
    (totalOf : Judgment → Total) : Prop :=
  ∀ {j k : Judgment}, actual j → actual k → totalOf j = totalOf k

def ConstituentCarrierPreserved
    {Center Judgment Total : Type}
    (actual : Judgment → Prop)
    (bearer : Judgment → Center)
    (totalOf : Judgment → Total)
    (totalBearer : Total → Center) : Prop :=
  ∀ {j : Judgment}, actual j →
    bearer j = totalBearer (totalOf j)

structure ActualAwarenessFrame (Center Judgment Total : Type) where
  canonical : Center
  actual : Judgment → Prop
  bearer : Judgment → Center
  totalOf : Judgment → Total
  totalBearer : Total → Center
  centerCoverage : CenterCoverage actual bearer
  oneExactTotal : OneExactTotal actual totalOf
  constituentCarrierPreserved :
    ConstituentCarrierPreserved actual bearer totalOf totalBearer

theorem every_center_is_canonical
    {Center Judgment Total : Type}
    (frame : ActualAwarenessFrame Center Judgment Total)
    (c : Center) :
    c = frame.canonical := by
  obtain ⟨j, hjActual, hjBearer⟩ := frame.centerCoverage c
  obtain ⟨k, hkActual, hkBearer⟩ :=
    frame.centerCoverage frame.canonical
  have sameTotal : frame.totalOf j = frame.totalOf k :=
    frame.oneExactTotal hjActual hkActual
  have jCarrier :
      frame.bearer j = frame.totalBearer (frame.totalOf j) :=
    frame.constituentCarrierPreserved hjActual
  have kCarrier :
      frame.bearer k = frame.totalBearer (frame.totalOf k) :=
    frame.constituentCarrierPreserved hkActual
  calc
    c = frame.bearer j := hjBearer.symm
    _ = frame.totalBearer (frame.totalOf j) := jCarrier
    _ = frame.totalBearer (frame.totalOf k) :=
      congrArg frame.totalBearer sameTotal
    _ = frame.bearer k := kCarrier.symm
    _ = frame.canonical := hkBearer

theorem no_other_mind
    {Center Judgment Total : Type}
    (frame : ActualAwarenessFrame Center Judgment Total) :
    ¬ ∃ other : Center, other ≠ frame.canonical := by
  rintro ⟨other, different⟩
  exact different (every_center_is_canonical frame other)

theorem no_two_distinct_minds
    {Center Judgment Total : Type}
    (frame : ActualAwarenessFrame Center Judgment Total) :
    ¬ ∃ a b : Center, a ≠ b := by
  rintro ⟨a, b, different⟩
  have ha : a = frame.canonical := every_center_is_canonical frame a
  have hb : b = frame.canonical := every_center_is_canonical frame b
  exact different (ha.trans hb.symm)

/-- Coverage plus one exact total still allows two centers when constituent
carrier preservation is absent. -/
theorem coverage_and_one_exact_total_allow_two_centers_without_carrier_preservation :
    ∃ (actual : Bool → Prop)
      (bearer : Bool → Bool)
      (totalOf : Bool → Unit)
      (totalBearer : Unit → Bool),
      CenterCoverage actual bearer ∧
      OneExactTotal actual totalOf ∧
      ¬ ConstituentCarrierPreserved actual bearer totalOf totalBearer ∧
      false ≠ true := by
  refine ⟨fun _ => True, fun j => j, fun _ => (), fun _ => false, ?_⟩
  constructor
  · intro c
    exact ⟨c, True.intro, rfl⟩
  constructor
  · intro j k _ _
    rfl
  constructor
  · intro preserved
    have h := preserved (j := true) True.intro
    change true = false at h
    exact Bool.noConfusion h
  · decide

/-- Coverage plus carrier preservation still allows two centers when actual
judgments need not belong to one exact total-awareness token. -/
theorem coverage_and_carrier_preservation_allow_two_centers_without_one_exact_total :
    ∃ (actual : Bool → Prop)
      (bearer : Bool → Bool)
      (totalOf : Bool → Bool)
      (totalBearer : Bool → Bool),
      CenterCoverage actual bearer ∧
      ConstituentCarrierPreserved actual bearer totalOf totalBearer ∧
      ¬ OneExactTotal actual totalOf ∧
      false ≠ true := by
  refine ⟨fun _ => True, fun j => j, fun j => j, fun t => t, ?_⟩
  constructor
  · intro c
    exact ⟨c, True.intro, rfl⟩
  constructor
  · intro j _
    rfl
  constructor
  · intro oneTotal
    have h := oneTotal (j := false) (k := true) True.intro True.intro
    exact Bool.noConfusion h
  · decide

/-- One exact total plus carrier preservation does not collapse the center
type when some centers are not actualized by any judgment. -/
theorem one_exact_total_and_carrier_preservation_allow_two_centers_without_coverage :
    ∃ (actual : Unit → Prop)
      (bearer : Unit → Bool)
      (totalOf : Unit → Unit)
      (totalBearer : Unit → Bool),
      OneExactTotal actual totalOf ∧
      ConstituentCarrierPreserved actual bearer totalOf totalBearer ∧
      ¬ CenterCoverage actual bearer ∧
      false ≠ true := by
  refine ⟨fun _ => True, fun _ => false, fun _ => (), fun _ => false, ?_⟩
  constructor
  · intro j k _ _
    rfl
  constructor
  · intro j _
    rfl
  constructor
  · intro coverage
    obtain ⟨j, _, h⟩ := coverage true
    change false = true at h
    exact Bool.noConfusion h
  · decide

/-- The old Boolean source-partition countermodel cannot satisfy all three
decomposed principles at once. -/
theorem two_centers_cannot_satisfy_actual_awareness_frame :
    ¬ Nonempty (ActualAwarenessFrame Bool Bool Bool) := by
  rintro ⟨frame⟩
  have hf : false = frame.canonical :=
    every_center_is_canonical frame false
  have ht : true = frame.canonical :=
    every_center_is_canonical frame true
  have h : false = true := hf.trans ht.symm
  exact Bool.noConfusion h

/-- Numerical unity of judgment centers remains compatible with a nonmental
external domain. -/
theorem external_reality_compatible_with_no_other_minds :
    ∃ (Center Judgment Total External : Type),
      Nonempty External ∧
      Nonempty (ActualAwarenessFrame Center Judgment Total) := by
  let frame : ActualAwarenessFrame Unit Unit Unit := {
    canonical := ()
    actual := fun _ => True
    bearer := fun _ => ()
    totalOf := fun _ => ()
    totalBearer := fun _ => ()
    centerCoverage := by
      intro c
      cases c
      exact ⟨(), True.intro, rfl⟩
    oneExactTotal := by
      intro j k _ _
      rfl
    constituentCarrierPreserved := by
      intro j _
      rfl
  }
  exact ⟨Unit, Unit, Unit, Bool, ⟨true⟩, ⟨frame⟩⟩

#print axioms every_center_is_canonical
#print axioms no_other_mind
#print axioms no_two_distinct_minds
#print axioms coverage_and_one_exact_total_allow_two_centers_without_carrier_preservation
#print axioms coverage_and_carrier_preservation_allow_two_centers_without_one_exact_total
#print axioms one_exact_total_and_carrier_preservation_allow_two_centers_without_coverage
#print axioms two_centers_cannot_satisfy_actual_awareness_frame
#print axioms external_reality_compatible_with_no_other_minds

end C50

namespace C51

theorem empirical_practical_boundary :
    (¬ WaslFasl.W35FullPremiseRepair.PracticalEntailsJustification) ∧
    (¬ WaslFasl.W35FullPremiseRepair.SuccessEntailsTruth) :=
  WaslFasl.W35FullPremiseRepair.w35_full_title

def OtherSubjectClaim {Center : Type} (canonical : Center) : Prop :=
  ∃ other : Center, other ≠ canonical

def NoOtherSubject {Center : Type} (canonical : Center) : Prop :=
  ¬ OtherSubjectClaim canonical

def DescriptiveUse (Model : Type) : Prop :=
  Nonempty Model

theorem descriptive_use_does_not_entail_other_subject :
    ¬ (∀ (Center Model : Type) (canonical : Center),
      DescriptiveUse Model → OtherSubjectClaim canonical) := by
  intro entails
  have other : OtherSubjectClaim (Center := Unit) () :=
    entails Unit Unit () ⟨()⟩
  obtain ⟨x, different⟩ := other
  exact different (Subsingleton.elim x ())

theorem descriptive_use_does_not_entail_no_other_subject :
    ¬ (∀ (Center Model : Type) (canonical : Center),
      DescriptiveUse Model → NoOtherSubject canonical) := by
  intro entails
  have none : NoOtherSubject (Center := Bool) false :=
    entails Bool Unit false ⟨()⟩
  exact none ⟨true, by decide⟩

theorem descriptive_use_is_ontologically_underdetermining :
    (¬ (∀ (Center Model : Type) (canonical : Center),
      DescriptiveUse Model → OtherSubjectClaim canonical)) ∧
    (¬ (∀ (Center Model : Type) (canonical : Center),
      DescriptiveUse Model → NoOtherSubject canonical)) :=
  ⟨descriptive_use_does_not_entail_other_subject,
    descriptive_use_does_not_entail_no_other_subject⟩

theorem empirical_and_descriptive_boundary :
    (¬ WaslFasl.W35FullPremiseRepair.PracticalEntailsJustification) ∧
    (¬ WaslFasl.W35FullPremiseRepair.SuccessEntailsTruth) ∧
    (¬ (∀ (Center Model : Type) (canonical : Center),
      DescriptiveUse Model → OtherSubjectClaim canonical)) := by
  exact ⟨empirical_practical_boundary.1,
    empirical_practical_boundary.2,
    descriptive_use_does_not_entail_other_subject⟩

end C51

namespace C52

inductive Formula (Ground : Type)
  | atom (value : Ground)
  | objectiveOught
  | conjunction (left right : Formula Ground)
  | implication (antecedent consequent : Formula Ground)

def Neutral {Ground : Type}
    (neutralAtom : Ground → Prop) : Formula Ground → Prop
  | .atom a => neutralAtom a
  | .objectiveOught => False
  | .conjunction a b => Neutral neutralAtom a ∧ Neutral neutralAtom b
  | .implication a b => Neutral neutralAtom a ∧ Neutral neutralAtom b

theorem objective_ought_not_neutral
    {Ground : Type} (neutralAtom : Ground → Prop) :
    ¬ Neutral neutralAtom (Formula.objectiveOught : Formula Ground) := by
  intro h
  exact h

theorem formula_neutrality_exhaustive
    {Ground : Type}
    (neutralAtom : Ground → Prop)
    (atomCut : ∀ a, neutralAtom a ∨ ¬ neutralAtom a)
    (f : Formula Ground) :
    Neutral neutralAtom f ∨ ¬ Neutral neutralAtom f := by
  induction f with
  | atom a =>
      exact atomCut a
  | objectiveOught =>
      exact Or.inr (objective_ought_not_neutral neutralAtom)
  | conjunction a b ihA ihB =>
      cases ihA with
      | inl ha =>
          cases ihB with
          | inl hb =>
              exact Or.inl ⟨ha, hb⟩
          | inr hnb =>
              exact Or.inr (fun h => hnb h.2)
      | inr hna =>
          exact Or.inr (fun h => hna h.1)
  | implication a b ihA ihB =>
      cases ihA with
      | inl ha =>
          cases ihB with
          | inl hb =>
              exact Or.inl ⟨ha, hb⟩
          | inr hnb =>
              exact Or.inr (fun h => hnb h.2)
      | inr hna =>
          exact Or.inr (fun h => hna h.1)

inductive Derivation {Ground : Type}
    (Premise : Formula Ground → Prop)
    (Step : Formula Ground → Formula Ground → Prop) :
    Formula Ground → Prop
  | premise {f : Formula Ground} :
      Premise f → Derivation Premise Step f
  | infer {a b : Formula Ground} :
      Derivation Premise Step a →
      Step a b →
      Derivation Premise Step b

def PremisesNeutral {Ground : Type}
    (neutralAtom : Ground → Prop)
    (Premise : Formula Ground → Prop) : Prop :=
  ∀ {f}, Premise f → Neutral neutralAtom f

def RulesNeutral {Ground : Type}
    (neutralAtom : Ground → Prop)
    (Step : Formula Ground → Formula Ground → Prop) : Prop :=
  ∀ {a b}, Step a b → Neutral neutralAtom a → Neutral neutralAtom b

def PremiseBreak {Ground : Type}
    (neutralAtom : Ground → Prop)
    (Premise : Formula Ground → Prop) : Prop :=
  ∃ f, Premise f ∧ ¬ Neutral neutralAtom f

def RuleBreak {Ground : Type}
    (neutralAtom : Ground → Prop)
    (Step : Formula Ground → Formula Ground → Prop) : Prop :=
  ∃ a b, Neutral neutralAtom a ∧ Step a b ∧ ¬ Neutral neutralAtom b

theorem derivation_preserves_neutrality
    {Ground : Type}
    {neutralAtom : Ground → Prop}
    {Premise : Formula Ground → Prop}
    {Step : Formula Ground → Formula Ground → Prop}
    (premisesNeutral : PremisesNeutral neutralAtom Premise)
    (rulesNeutral : RulesNeutral neutralAtom Step)
    {f : Formula Ground}
    (h : Derivation Premise Step f) :
    Neutral neutralAtom f := by
  induction h with
  | premise hp =>
      exact premisesNeutral hp
  | infer _ hstep ih =>
      exact rulesNeutral hstep ih

theorem no_objective_ought_from_neutral_system
    {Ground : Type}
    {neutralAtom : Ground → Prop}
    {Premise : Formula Ground → Prop}
    {Step : Formula Ground → Formula Ground → Prop}
    (premisesNeutral : PremisesNeutral neutralAtom Premise)
    (rulesNeutral : RulesNeutral neutralAtom Step) :
    ¬ Derivation Premise Step
      (Formula.objectiveOught : Formula Ground) := by
  intro h
  exact objective_ought_not_neutral neutralAtom
    (derivation_preserves_neutrality premisesNeutral rulesNeutral h)

theorem nonneutral_derivation_has_break
    {Ground : Type}
    (neutralAtom : Ground → Prop)
    (atomCut : ∀ a, neutralAtom a ∨ ¬ neutralAtom a)
    {Premise : Formula Ground → Prop}
    {Step : Formula Ground → Formula Ground → Prop}
    {f : Formula Ground}
    (h : Derivation Premise Step f)
    (nonneutral : ¬ Neutral neutralAtom f) :
    PremiseBreak neutralAtom Premise ∨ RuleBreak neutralAtom Step := by
  induction h with
  | premise hp =>
      exact Or.inl ⟨_, hp, nonneutral⟩
  | @infer a b hprev hstep ih =>
      cases formula_neutrality_exhaustive neutralAtom atomCut a with
      | inl ha =>
          exact Or.inr ⟨a, b, ha, hstep, nonneutral⟩
      | inr hna =>
          exact ih hna

theorem objective_ought_derivation_has_bridge
    {Ground : Type}
    (neutralAtom : Ground → Prop)
    (atomCut : ∀ a, neutralAtom a ∨ ¬ neutralAtom a)
    {Premise : Formula Ground → Prop}
    {Step : Formula Ground → Formula Ground → Prop}
    (h : Derivation Premise Step
      (Formula.objectiveOught : Formula Ground)) :
    PremiseBreak neutralAtom Premise ∨ RuleBreak neutralAtom Step :=
  nonneutral_derivation_has_break neutralAtom atomCut h
    (objective_ought_not_neutral neutralAtom)

theorem explicit_rule_break_is_not_neutral_preserving
    {Ground : Type}
    {neutralAtom : Ground → Prop}
    {Step : Formula Ground → Formula Ground → Prop}
    (bridge : RuleBreak neutralAtom Step) :
    ¬ RulesNeutral neutralAtom Step := by
  intro preserves
  obtain ⟨a, b, ha, hstep, hnb⟩ := bridge
  exact hnb (preserves hstep ha)

abbrev AllAtomsNeutral {Ground : Type} : Ground → Prop :=
  fun _ => True

inductive SystemProof {Ground : Type} : Formula Ground → Prop
  | premise {f : Formula Ground} :
      Neutral (AllAtomsNeutral : Ground → Prop) f → SystemProof f
  | conjunctionIntro {a b : Formula Ground} :
      SystemProof a → SystemProof b → SystemProof (.conjunction a b)
  | conjunctionLeft {a b : Formula Ground} :
      SystemProof (.conjunction a b) → SystemProof a
  | conjunctionRight {a b : Formula Ground} :
      SystemProof (.conjunction a b) → SystemProof b
  | modusPonens {a b : Formula Ground} :
      SystemProof (.implication a b) → SystemProof a → SystemProof b

theorem system_proof_preserves_norm_free
    {Ground : Type} {f : Formula Ground}
    (h : SystemProof f) :
    Neutral (AllAtomsNeutral : Ground → Prop) f := by
  induction h with
  | premise hNeutral =>
      exact hNeutral
  | conjunctionIntro _ _ ihA ihB =>
      exact ⟨ihA, ihB⟩
  | conjunctionLeft _ ih =>
      exact ih.1
  | conjunctionRight _ ih =>
      exact ih.2
  | modusPonens _ _ ihImp _ =>
      exact ihImp.2

theorem no_objective_ought_in_neutral_system
    {Ground : Type} :
    ¬ SystemProof (Formula.objectiveOught : Formula Ground) := by
  intro h
  exact objective_ought_not_neutral
    (AllAtomsNeutral : Ground → Prop)
    (system_proof_preserves_norm_free h)

end C52

namespace C53

def InstrumentalLE {Action Outcome : Type}
    (outcome : Action → Outcome)
    (atLeastAsGood : Outcome → Outcome → Prop)
    (x y : Action) : Prop :=
  atLeastAsGood (outcome x) (outcome y)

theorem instrumental_preference_transitive
    {Action Outcome : Type}
    (outcome : Action → Outcome)
    (atLeastAsGood : Outcome → Outcome → Prop)
    (transitive :
      ∀ {a b c : Outcome},
        atLeastAsGood a b →
        atLeastAsGood b c →
        atLeastAsGood a c)
    {x y z : Action}
    (xy : InstrumentalLE outcome atLeastAsGood x y)
    (yz : InstrumentalLE outcome atLeastAsGood y z) :
    InstrumentalLE outcome atLeastAsGood x z :=
  transitive xy yz

theorem instrumental_preference_reflexive
    {Action Outcome : Type}
    (outcome : Action → Outcome)
    (atLeastAsGood : Outcome → Outcome → Prop)
    (reflexive : ∀ a : Outcome, atLeastAsGood a a)
    (x : Action) :
    InstrumentalLE outcome atLeastAsGood x x :=
  reflexive (outcome x)

def OperationalUse
    (policy : Bool → Bool)
    (input : Bool) : Prop :=
  policy input = input

theorem operational_use_without_assent :
    ∃ (policy : Bool → Bool) (input : Bool) (assent : Prop),
      OperationalUse policy input ∧ ¬ assent :=
  ⟨id, false, False, rfl, fun h => h⟩

theorem operational_use_does_not_entail_assent :
    ¬ (∀ (policy : Bool → Bool) (input : Bool) (assent : Prop),
      OperationalUse policy input → assent) := by
  intro h
  exact h id false False rfl

theorem neutral_instrumental_derivation_cannot_yield_ought
    {Ground : Type}
    {neutralAtom : Ground → Prop}
    {Premise : C52.Formula Ground → Prop}
    {Step : C52.Formula Ground → C52.Formula Ground → Prop}
    (premisesNeutral : C52.PremisesNeutral neutralAtom Premise)
    (rulesNeutral : C52.RulesNeutral neutralAtom Step) :
    ¬ C52.Derivation Premise Step
      (C52.Formula.objectiveOught : C52.Formula Ground) :=
  C52.no_objective_ought_from_neutral_system
    premisesNeutral rulesNeutral

theorem instrumental_ought_requires_bridge
    {Ground : Type}
    (neutralAtom : Ground → Prop)
    (atomCut : ∀ a, neutralAtom a ∨ ¬ neutralAtom a)
    {Premise : C52.Formula Ground → Prop}
    {Step : C52.Formula Ground → C52.Formula Ground → Prop}
    (h : C52.Derivation Premise Step
      (C52.Formula.objectiveOught : C52.Formula Ground)) :
    C52.PremiseBreak neutralAtom Premise ∨
      C52.RuleBreak neutralAtom Step :=
  C52.objective_ought_derivation_has_bridge
    neutralAtom atomCut h

theorem instrumental_policy_does_not_entail_moral_duty :
    ¬ (∀ policy moralDuty : Prop, policy → moralDuty) := by
  intro h
  exact h True False True.intro

theorem instrumental_policy_does_not_create_moral_duty :
    ∃ (policy moralDuty : Prop), policy ∧ ¬ moralDuty :=
  ⟨True, False, True.intro, fun h => h⟩

end C53

namespace C54

structure PracticalGoal (Center Content : Type) where
  owner : Center
  content : Content

inductive PracticalSource (Center External Content : Type)
  | goal (value : PracticalGoal Center Content)
  | externalEffect (thing : External) (target : PracticalGoal Center Content)

def SelfRelevant
    {Center External Content : Type}
    (canonical : Center)
    (source : PracticalSource Center External Content) : Prop :=
  match source with
  | .goal value => value.owner = canonical
  | .externalEffect _ target => target.owner = canonical

inductive AdmittedWithoutOtherMindClaim
    {Center External Content : Type}
    (canonical : Center) :
    PracticalSource Center External Content → Prop
  | ownGoal (content : Content) :
      AdmittedWithoutOtherMindClaim canonical
        (.goal ⟨canonical, content⟩)
  | externalEffect (thing : External) (content : Content) :
      AdmittedWithoutOtherMindClaim canonical
        (.externalEffect thing ⟨canonical, content⟩)

def EvidenceRelativeSelfInterestMaximal
    {Center External Content : Type}
    (canonical : Center) : Prop :=
  ∀ source : PracticalSource Center External Content,
    AdmittedWithoutOtherMindClaim canonical source →
      SelfRelevant canonical source

theorem admitted_source_is_self_relevant
    {Center External Content : Type}
    (canonical : Center)
    {source : PracticalSource Center External Content}
    (admitted : AdmittedWithoutOtherMindClaim canonical source) :
    SelfRelevant canonical source := by
  cases admitted with
  | ownGoal content =>
      rfl
  | externalEffect thing content =>
      rfl

theorem self_interest_is_evidence_relative_maximal
    {Center External Content : Type}
    (canonical : Center) :
    EvidenceRelativeSelfInterestMaximal
      (External := External) (Content := Content) canonical := by
  intro source admitted
  exact admitted_source_is_self_relevant canonical admitted

theorem other_owned_goal_requires_evidence_base_extension
    {Center External Content : Type}
    (canonical : Center)
    (goal : PracticalGoal Center Content)
    (different : goal.owner ≠ canonical) :
    ¬ AdmittedWithoutOtherMindClaim
      (External := External) canonical
      (PracticalSource.goal goal) := by
  intro admitted
  have relevant :
      SelfRelevant canonical
        (PracticalSource.goal
          (External := External) goal) :=
    admitted_source_is_self_relevant canonical admitted
  exact different relevant

theorem other_owned_external_target_requires_evidence_base_extension
    {Center External Content : Type}
    (canonical : Center)
    (thing : External)
    (goal : PracticalGoal Center Content)
    (different : goal.owner ≠ canonical) :
    ¬ AdmittedWithoutOtherMindClaim canonical
      (PracticalSource.externalEffect thing goal) := by
  intro admitted
  have relevant :
      SelfRelevant canonical
        (PracticalSource.externalEffect thing goal) :=
    admitted_source_is_self_relevant canonical admitted
  exact different relevant

theorem external_factor_is_relevant_through_an_admitted_goal
    {Center External Content : Type}
    (canonical : Center)
    (thing : External)
    (content : Content) :
    SelfRelevant canonical
      (PracticalSource.externalEffect thing
        (PracticalGoal.mk canonical content)) := by
  rfl

theorem neutral_self_interest_cannot_yield_objective_ought
    {Ground : Type}
    {neutralAtom : Ground → Prop}
    {Premise : C52.Formula Ground → Prop}
    {Step : C52.Formula Ground → C52.Formula Ground → Prop}
    (premisesNeutral : C52.PremisesNeutral neutralAtom Premise)
    (rulesNeutral : C52.RulesNeutral neutralAtom Step) :
    ¬ C52.Derivation Premise Step
      (C52.Formula.objectiveOught : C52.Formula Ground) :=
  C52.no_objective_ought_from_neutral_system
    premisesNeutral rulesNeutral

theorem objective_ought_added_to_self_interest_requires_bridge
    {Ground : Type}
    (neutralAtom : Ground → Prop)
    (atomCut : ∀ a, neutralAtom a ∨ ¬ neutralAtom a)
    {Premise : C52.Formula Ground → Prop}
    {Step : C52.Formula Ground → C52.Formula Ground → Prop}
    (h : C52.Derivation Premise Step
      (C52.Formula.objectiveOught : C52.Formula Ground)) :
    C52.PremiseBreak neutralAtom Premise ∨
      C52.RuleBreak neutralAtom Step :=
  C52.objective_ought_derivation_has_bridge
    neutralAtom atomCut h

theorem external_operational_input_does_not_require_assent :
    ∃ (policy : Bool → Bool) (input : Bool) (assent : Prop),
      C53.OperationalUse policy input ∧ ¬ assent :=
  C53.operational_use_without_assent

end C54

#print axioms C47.transfer_class_exhaustive
#print axioms C47.valid_transfer_has_no_counterexample
#print axioms C47.counterexample_refutes_transfer
#print axioms C47.identity_transfer
#print axioms C47.strengthened_material_can_close_transfer
#print axioms C47.added_material_must_exclude_counterexample
#print axioms C48.bare_appearance_does_not_entail_natural_externality
#print axioms C48.true_appearance_external_reference_uses_prior_criterion
#print axioms C48.sensory_role_is_not_intellectual_appearance
#print axioms C48.sensory_role_is_not_intellectual_alert
#print axioms C48.sensory_occurrence_alone_does_not_entail_discrimination
#print axioms C48.practical_use_does_not_entail_justification
#print axioms C48.practical_success_does_not_entail_truth
#print axioms C48.sensory_route_class_exhaustive
#print axioms C48.dependent_processing_preserves_equal_input
#print axioms C48.independent_material_refutes_determination
#print axioms C49.evidence_route_exhaustive_from_cuts
#print axioms C49.mind_concept_alone_does_not_force_plurality



#print axioms C50.shared_center_kind_allows_two_numerical_bearers
#print axioms C50.source_partition_allows_individual_constitutive_difference
#print axioms C50.no_constitutive_source_is_not_forced
#print axioms C50.distinct_centers_force_constitutive_source_after_other_eliminations
#print axioms C50.source_partition_with_external_and_primitive_eliminated_allows_two_centers
#print axioms C50.constitutive_elimination_is_not_derivable_from_source_partition
#print axioms C50.conditional_all_centers_identical
#print axioms C50.conditional_no_other_mind
#print axioms C50.conditional_no_two_distinct_minds
#print axioms C50.external_reality_compatible_with_a_single_center_model
#print axioms C50.every_center_is_canonical
#print axioms C50.no_other_mind
#print axioms C50.no_two_distinct_minds
#print axioms C50.coverage_and_one_exact_total_allow_two_centers_without_carrier_preservation
#print axioms C50.coverage_and_carrier_preservation_allow_two_centers_without_one_exact_total
#print axioms C50.one_exact_total_and_carrier_preservation_allow_two_centers_without_coverage
#print axioms C50.two_centers_cannot_satisfy_actual_awareness_frame
#print axioms C50.external_reality_compatible_with_no_other_minds

#print axioms C51.empirical_practical_boundary
#print axioms C51.descriptive_use_does_not_entail_other_subject
#print axioms C51.descriptive_use_does_not_entail_no_other_subject
#print axioms C51.descriptive_use_is_ontologically_underdetermining
#print axioms C51.empirical_and_descriptive_boundary

#print axioms C52.objective_ought_not_neutral
#print axioms C52.formula_neutrality_exhaustive
#print axioms C52.derivation_preserves_neutrality
#print axioms C52.no_objective_ought_from_neutral_system
#print axioms C52.nonneutral_derivation_has_break
#print axioms C52.objective_ought_derivation_has_bridge
#print axioms C52.explicit_rule_break_is_not_neutral_preserving
#print axioms C52.system_proof_preserves_norm_free
#print axioms C52.no_objective_ought_in_neutral_system

#print axioms C53.instrumental_preference_transitive
#print axioms C53.instrumental_preference_reflexive
#print axioms C53.operational_use_without_assent
#print axioms C53.operational_use_does_not_entail_assent
#print axioms C53.neutral_instrumental_derivation_cannot_yield_ought
#print axioms C53.instrumental_ought_requires_bridge
#print axioms C53.instrumental_policy_does_not_entail_moral_duty
#print axioms C53.instrumental_policy_does_not_create_moral_duty


#print axioms C54.admitted_source_is_self_relevant
#print axioms C54.self_interest_is_evidence_relative_maximal
#print axioms C54.other_owned_goal_requires_evidence_base_extension
#print axioms C54.other_owned_external_target_requires_evidence_base_extension
#print axioms C54.external_factor_is_relevant_through_an_admitted_goal
#print axioms C54.neutral_self_interest_cannot_yield_objective_ought
#print axioms C54.objective_ought_added_to_self_interest_requires_bridge
#print axioms C54.external_operational_input_does_not_require_assent

end WaslFasl.EthicsDerivedConnections
