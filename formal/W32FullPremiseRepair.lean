import BookProofs

namespace WaslFasl.W32FullPremiseRepair

inductive CognitiveRole
  | sensoryPreparation
  | intellectualAppearance
  | intellectualAlert
  deriving DecidableEq

structure SensoryDatum (Token : Type) where
  token : Token

structure IntellectualContent (Meaning : Type) where
  meaning : Meaning

structure IntellectualAlert (Meaning : Type) where
  meaning : Meaning

def sensoryRole {Token : Type} (_ : SensoryDatum Token) : CognitiveRole :=
  .sensoryPreparation

def intellectualAppearanceRole {Meaning : Type}
    (_ : IntellectualContent Meaning) : CognitiveRole :=
  .intellectualAppearance

def intellectualAlertRole {Meaning : Type}
    (_ : IntellectualAlert Meaning) : CognitiveRole :=
  .intellectualAlert

def SensoryAsSense {Token : Type} (_ : SensoryDatum Token) : Prop :=
  True

def AppearsToIntellect {Meaning : Type}
    (_ : IntellectualContent Meaning) : Prop :=
  True

theorem sensory_role_is_not_intellectual_appearance :
    CognitiveRole.sensoryPreparation ≠
      CognitiveRole.intellectualAppearance := by
  decide

theorem sensory_role_is_not_intellectual_alert :
    CognitiveRole.sensoryPreparation ≠
      CognitiveRole.intellectualAlert := by
  decide

theorem every_sensory_datum_is_preparatory
    {Token : Type} (s : SensoryDatum Token) :
    sensoryRole s = .sensoryPreparation ∧ SensoryAsSense s := by
  exact ⟨rfl, True.intro⟩

theorem intellectual_appearance_without_sensory_token :
    ∃ (Meaning : Type) (x : IntellectualContent Meaning),
      AppearsToIntellect x := by
  exact ⟨Unit, ⟨()⟩, True.intro⟩

def SenseConstitutesIntellectualAppearance : Prop :=
  ∀ (Meaning Token : Type)
    (x : IntellectualContent Meaning),
    AppearsToIntellect x →
    ∃ s : SensoryDatum Token,
      sensoryRole s = intellectualAppearanceRole x

theorem sense_is_not_constitutive_condition_of_intellectual_appearance :
    ¬ SenseConstitutesIntellectualAppearance := by
  intro constitutes
  let x : IntellectualContent Unit := ⟨()⟩
  obtain ⟨s, sameRole⟩ := constitutes Unit Unit x True.intro
  exact sensory_role_is_not_intellectual_appearance sameRole

def SenseAlertsIntellect : Prop :=
  ∃ (Token Meaning : Type)
    (s : SensoryDatum Token)
    (a : IntellectualAlert Meaning),
    sensoryRole s = intellectualAlertRole a

theorem sense_qua_sense_does_not_alert_intellect :
    ¬ SenseAlertsIntellect := by
  rintro ⟨Token, Meaning, s, a, sameRole⟩
  exact sensory_role_is_not_intellectual_alert sameRole

theorem preparation_and_intellectual_appearance_are_compatible :
    ∃ (Token Meaning : Type)
      (s : SensoryDatum Token)
      (x : IntellectualContent Meaning),
      SensoryAsSense s ∧
      AppearsToIntellect x ∧
      sensoryRole s ≠ intellectualAppearanceRole x := by
  refine ⟨Unit, Unit, ⟨()⟩, ⟨()⟩,
    True.intro, True.intro, ?_⟩
  exact sensory_role_is_not_intellectual_appearance

theorem w32_full_title :
    (¬ SenseConstitutesIntellectualAppearance) ∧
    (¬ SenseAlertsIntellect) := by
  exact ⟨sense_is_not_constitutive_condition_of_intellectual_appearance,
    sense_qua_sense_does_not_alert_intellect⟩

#print axioms sensory_role_is_not_intellectual_appearance
#print axioms sensory_role_is_not_intellectual_alert
#print axioms every_sensory_datum_is_preparatory
#print axioms intellectual_appearance_without_sensory_token
#print axioms sense_is_not_constitutive_condition_of_intellectual_appearance
#print axioms sense_qua_sense_does_not_alert_intellect
#print axioms preparation_and_intellectual_appearance_are_compatible
#print axioms w32_full_title

end WaslFasl.W32FullPremiseRepair
