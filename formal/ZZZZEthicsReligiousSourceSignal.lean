import Init

set_option warningAsError true

namespace WaslFasl.EthicsReligiousSourceSignal

def ReligiousFactsSatisfied
    {R : Type} (bundle : R → Prop) (religiousTruth : R → Prop) : Prop :=
  ∀ r, bundle r → religiousTruth r

def PureReligiousEntailment
    {R N : Type} (bundle : R → Prop) (target : N) : Prop :=
  ∀ (religiousTruth : R → Prop) (normativeTruth : N → Prop),
    ReligiousFactsSatisfied bundle religiousTruth →
    normativeTruth target

def BridgeSuffices
    {R N : Type}
    (bundle : R → Prop)
    (bridge : (R → Prop) → (N → Prop) → Prop)
    (target : N) : Prop :=
  ∀ (religiousTruth : R → Prop) (normativeTruth : N → Prop),
    ReligiousFactsSatisfied bundle religiousTruth →
    bridge religiousTruth normativeTruth →
    normativeTruth target

def NormativeEffect
    {R N : Type}
    (bridge : (R → Prop) → (N → Prop) → Prop) : Prop :=
  ¬ bridge (fun _ => True) (fun _ => False)

def CompleteReligiousSourcehood
    {R N : Type} (bundle : R → Prop) (target : N) : Prop :=
  PureReligiousEntailment bundle target

theorem all_religious_facts_can_hold_with_no_normative_truth
    {R N : Type} (bundle : R → Prop) (target : N) :
    ∃ (religiousTruth : R → Prop) (normativeTruth : N → Prop),
      ReligiousFactsSatisfied bundle religiousTruth ∧
      ¬ normativeTruth target := by
  refine ⟨fun _ => True, fun _ => False, ?_, ?_⟩
  · intro r hr
    exact True.intro
  · intro h
    exact h

theorem no_bare_religious_entailment
    {R N : Type} (bundle : R → Prop) (target : N) :
    ¬ PureReligiousEntailment bundle target := by
  intro h
  obtain ⟨religiousTruth, normativeTruth, hBundle, hTarget⟩ :=
    all_religious_facts_can_hold_with_no_normative_truth bundle target
  exact hTarget (h religiousTruth normativeTruth hBundle)

theorem sufficient_bridge_excludes_separating_model
    {R N : Type}
    (bundle : R → Prop)
    (bridge : (R → Prop) → (N → Prop) → Prop)
    (target : N)
    (h : BridgeSuffices bundle bridge target) :
    ¬ bridge (fun _ => True) (fun _ => False) := by
  intro hBridge
  have hBundle :
      ReligiousFactsSatisfied bundle (fun _ => True) := by
    intro r hr
    exact True.intro
  have hTarget :
      (fun _ : N => False) target :=
    h (fun _ => True) (fun _ => False) hBundle hBridge
  exact hTarget

theorem sufficient_bridge_is_normative_effect
    {R N : Type}
    (bundle : R → Prop)
    (bridge : (R → Prop) → (N → Prop) → Prop)
    (target : N)
    (h : BridgeSuffices bundle bridge target) :
    NormativeEffect bridge := by
  exact sufficient_bridge_excludes_separating_model bundle bridge target h

theorem no_complete_religious_sourcehood
    {R N : Type} (bundle : R → Prop) (target : N) :
    ¬ CompleteReligiousSourcehood bundle target := by
  exact no_bare_religious_entailment bundle target

#print axioms all_religious_facts_can_hold_with_no_normative_truth
#print axioms no_bare_religious_entailment
#print axioms sufficient_bridge_excludes_separating_model
#print axioms sufficient_bridge_is_normative_effect
#print axioms no_complete_religious_sourcehood

end WaslFasl.EthicsReligiousSourceSignal
