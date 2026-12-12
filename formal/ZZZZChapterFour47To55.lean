import ZZZEthicsDerivedConnections

set_option warningAsError true

namespace WaslFasl.ChapterFour47To55

namespace C47

theorem counterexample_refutes_unlicensed_transfer
    {W : Type} (materials conclusion : W → Prop)
    (h : WaslFasl.EthicsDerivedConnections.C47.Counterexample materials conclusion) :
    ¬ WaslFasl.EthicsDerivedConnections.C47.TransferValid materials conclusion :=
  WaslFasl.EthicsDerivedConnections.C47.counterexample_refutes_transfer
    materials conclusion h

theorem hidden_transfer_requires_added_material
    {W : Type} (materials added conclusion : W → Prop)
    (valid : WaslFasl.EthicsDerivedConnections.C47.TransferValid
      (fun w => materials w ∧ added w) conclusion)
    {w : W} (hm : materials w) (hn : ¬ conclusion w) :
    ¬ added w :=
  WaslFasl.EthicsDerivedConnections.C47.added_material_must_exclude_counterexample
    materials added conclusion valid hm hn

end C47

namespace C48

theorem bare_sensory_occurrence_does_not_supply_external_warrant :
    ¬ WaslFasl.EthicsDerivedConnections.C48.BareAppearanceEntailsNaturalExternality :=
  WaslFasl.EthicsDerivedConnections.C48.bare_appearance_does_not_entail_natural_externality

theorem sensory_role_is_distinct_from_intellectual_appearance :
    WaslFasl.W32FullPremiseRepair.CognitiveRole.sensoryPreparation ≠
      WaslFasl.W32FullPremiseRepair.CognitiveRole.intellectualAppearance :=
  WaslFasl.EthicsDerivedConnections.C48.sensory_role_is_not_intellectual_appearance

theorem sensory_occurrence_can_lack_discriminated_content :
    ∃ (sensePresent discriminatedMeaning : Bool → Prop),
      sensePresent true ∧ ¬ discriminatedMeaning true :=
  WaslFasl.EthicsDerivedConnections.C48.sensory_occurrence_alone_does_not_entail_discrimination

end C48

namespace C49

theorem bare_sensory_datum_does_not_entail_external_referent :
    ¬ WaslFasl.EthicsDerivedConnections.C48.BareAppearanceEntailsNaturalExternality :=
  WaslFasl.EthicsDerivedConnections.C48.bare_appearance_does_not_entail_natural_externality

theorem independent_material_changes_the_premise_set
    {W S A : Type} (sense : W → S) (added : W → A)
    {x y : W} (sameSense : sense x = sense y)
    (differentAdded : added x ≠ added y) :
    ¬ WaslFasl.EthicsDerivedConnections.C48.DeterminedBy sense added :=
  WaslFasl.EthicsDerivedConnections.C48.independent_material_refutes_determination
    sense added sameSense differentAdded

end C49

namespace C50

def OperationalPolicy := Bool → Bool

theorem operational_use_without_assent :
    ∃ (policy : OperationalPolicy) (input output : Bool) (assent : Prop),
      policy input = output ∧ ¬ assent := by
  exact ⟨fun x => x, true, true, False, rfl, fun h => h⟩

theorem practical_use_does_not_entail_warrant :
    ¬ WaslFasl.W35FullPremiseRepair.PracticalEntailsJustification :=
  WaslFasl.EthicsDerivedConnections.C48.practical_use_does_not_entail_justification

theorem practical_success_does_not_entail_truth :
    ¬ WaslFasl.W35FullPremiseRepair.SuccessEntailsTruth :=
  WaslFasl.EthicsDerivedConnections.C48.practical_success_does_not_entail_truth

end C50

namespace C51

theorem sensory_only_basis_cannot_establish_revelatory_knowledge
    (sensoryWarrant revelatoryKnowledge : Prop)
    (knowledgeNeedsWarrant : revelatoryKnowledge → sensoryWarrant)
    (noSensoryWarrant : ¬ sensoryWarrant) :
    ¬ revelatoryKnowledge := by
  intro knowledge
  exact noSensoryWarrant (knowledgeNeedsWarrant knowledge)

theorem instrumental_model_survives_without_assent :
    ∃ (policy : C50.OperationalPolicy) (input output : Bool) (assent : Prop),
      policy input = output ∧ ¬ assent :=
  C50.operational_use_without_assent

end C51

namespace C52

structure CompleteCenterConstitution (Center Feature : Type) where
  profile : Center → Feature
  identityComplete : ∀ a b, profile a = profile b → a = b

def HasConstitutiveDifference
    {Center Feature : Type}
    (c : CompleteCenterConstitution Center Feature)
    (a b : Center) : Prop :=
  c.profile a ≠ c.profile b

theorem numerical_distinction_requires_constitutive_profile_difference
    {Center Feature : Type}
    (c : CompleteCenterConstitution Center Feature)
    {a b : Center}
    (different : a ≠ b) :
    HasConstitutiveDifference c a b := by
  intro same
  exact different (c.identityComplete a b same)

theorem same_complete_constitution_excludes_numerical_plurality
    {Center Feature : Type}
    (c : CompleteCenterConstitution Center Feature)
    {a b : Center}
    (same : c.profile a = c.profile b) :
    ¬ a ≠ b := by
  intro different
  exact different (c.identityComplete a b same)

end C52

namespace C53

inductive EvidenceRoute
  | direct
  | rational
  | sensory
  | mixed
  deriving DecidableEq

structure EvidenceProfile where
  mediated : Prop
  hasSensory : Prop
  hasNonSensoryInference : Prop
  mediatedHasMaterial :
    mediated → hasSensory ∨ hasNonSensoryInference

def Classifies (p : EvidenceProfile) : EvidenceRoute → Prop
  | .direct => ¬ p.mediated
  | .rational =>
      p.mediated ∧ ¬ p.hasSensory ∧ p.hasNonSensoryInference
  | .sensory =>
      p.mediated ∧ p.hasSensory ∧ ¬ p.hasNonSensoryInference
  | .mixed =>
      p.mediated ∧ p.hasSensory ∧ p.hasNonSensoryInference

theorem evidence_routes_are_exhaustive
    (p : EvidenceProfile)
    (mediatedCut : p.mediated ∨ ¬ p.mediated)
    (sensoryCut : p.hasSensory ∨ ¬ p.hasSensory)
    (nonSensoryCut :
      p.hasNonSensoryInference ∨ ¬ p.hasNonSensoryInference) :
    ∃ r, Classifies p r := by
  cases mediatedCut with
  | inr h =>
      exact ⟨.direct, h⟩
  | inl hm =>
      cases sensoryCut with
      | inl hs =>
          cases nonSensoryCut with
          | inl hn =>
              exact ⟨.mixed, hm, hs, hn⟩
          | inr hnn =>
              exact ⟨.sensory, hm, hs, hnn⟩
      | inr hns =>
          have hn : p.hasNonSensoryInference := by
            rcases p.mediatedHasMaterial hm with hs | hn
            · exact False.elim (hns hs)
            · exact hn
          exact ⟨.rational, hm, hns, hn⟩

theorem no_fifth_route (r : EvidenceRoute) :
    r = .direct ∨ r = .rational ∨ r = .sensory ∨ r = .mixed := by
  cases r with
  | direct =>
      exact Or.inl rfl
  | rational =>
      exact Or.inr (Or.inl rfl)
  | sensory =>
      exact Or.inr (Or.inr (Or.inl rfl))
  | mixed =>
      exact Or.inr (Or.inr (Or.inr rfl))

end C53

namespace C54

theorem direct_presence_does_not_entail_distinct_center :
    ¬ (∀ (Center : Type) (direct : Center → Center → Prop)
      (subject object : Center), direct subject object → subject ≠ object) :=
  WaslFasl.EthicsDerivedConnections.C49.direct_presentation_alone_does_not_entail_numerical_otherness

theorem one_center_model_realizes_direct_presence :
    ∃ (Center : Type) (direct : Center → Center → Prop) (subject object : Center),
      direct subject object ∧ subject = object := by
  exact ⟨Unit, fun _ _ => True, (), (), True.intro, rfl⟩

end C54

namespace C55

theorem mind_concept_does_not_entail_plurality :
    ∃ (Mind : Type), Nonempty Mind ∧ ¬ ∃ a b : Mind, a ≠ b :=
  WaslFasl.EthicsDerivedConnections.C49.mind_concept_alone_does_not_force_plurality

theorem single_center_model_satisfies_mind_concept :
    ∃ (Mind : Type), Nonempty Mind ∧ ∀ a b : Mind, a = b := by
  exact ⟨Unit, ⟨()⟩, fun _ _ => Subsingleton.elim _ _⟩

end C55

#print axioms C47.counterexample_refutes_unlicensed_transfer
#print axioms C47.hidden_transfer_requires_added_material
#print axioms C48.bare_sensory_occurrence_does_not_supply_external_warrant
#print axioms C48.sensory_occurrence_can_lack_discriminated_content
#print axioms C49.bare_sensory_datum_does_not_entail_external_referent
#print axioms C49.independent_material_changes_the_premise_set
#print axioms C50.operational_use_without_assent
#print axioms C50.practical_use_does_not_entail_warrant
#print axioms C51.sensory_only_basis_cannot_establish_revelatory_knowledge
#print axioms C51.instrumental_model_survives_without_assent
#print axioms C52.numerical_distinction_requires_constitutive_profile_difference
#print axioms C52.same_complete_constitution_excludes_numerical_plurality
#print axioms C53.evidence_routes_are_exhaustive
#print axioms C53.no_fifth_route
#print axioms C54.direct_presence_does_not_entail_distinct_center
#print axioms C54.one_center_model_realizes_direct_presence
#print axioms C55.mind_concept_does_not_entail_plurality
#print axioms C55.single_center_model_satisfies_mind_concept

end WaslFasl.ChapterFour47To55
