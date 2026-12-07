import BookProofs

namespace WaslFasl.W32FullPremiseRepair

inductive CognitiveRole
  | sensoryPreparation
  | intellectualAppearance
  | intellectualAlert
  deriving DecidableEq

structure SensoryDatum (Token : Type) where
  token : Token
  role : CognitiveRole := .sensoryPreparation

structure IntellectualContent (Meaning : Type) where
  meaning : Meaning
  role : CognitiveRole := .intellectualAppearance

def SensoryAsSense {Token : Type} (s : SensoryDatum Token) : Prop :=
  s.role = .sensoryPreparation

def AppearsToIntellect {Meaning : Type}
    (x : IntellectualContent Meaning) : Prop :=
  x.role = .intellectualAppearance

/-- An intellectual alert is not mere causal co-occurrence.  It is a directed
cognitive act whose role is intellectual discrimination of a determinate
meaning. -/
structure IntellectualAlert (Meaning : Type) where
  meaning : Meaning
  role : CognitiveRole := .intellectualAlert

theorem sensory_role_is_not_intellectual_appearance :
    CognitiveRole.sensoryPreparation ≠
      CognitiveRole.intellectualAppearance := by
  decide

theorem sensory_role_is_not_intellectual_alert :
    CognitiveRole.sensoryPreparation ≠
      CognitiveRole.intellectualAlert := by
  decide

/-- A sensory datum remains a preparatory datum in its own respect. -/
theorem every_sensory_datum_is_preparatory
    {Token : Type} (s : SensoryDatum Token) :
    SensoryAsSense s := by
  rfl

/-- Intellectual appearance has its own constitutive role and can therefore
be instantiated without a sensory token.  This is an independence witness
against sense as a constitutive condition of intellectual appearance. -/
theorem intellectual_appearance_without_sensory_token :
    ∃ (Meaning : Type) (x : IntellectualContent Meaning),
      AppearsToIntellect x := by
  exact ⟨Unit, ⟨()⟩, rfl⟩

def SenseConstitutesIntellectualAppearance : Prop :=
  ∀ (Meaning Token : Type)
    (x : IntellectualContent Meaning),
    AppearsToIntellect x →
    ∃ s : SensoryDatum Token,
      s.role = x.role

theorem sense_is_not_constitutive_condition_of_intellectual_appearance :
    ¬ SenseConstitutesIntellectualAppearance := by
  intro constitutes
  let x : IntellectualContent Unit := ⟨()⟩
  obtain ⟨s⟩ := constitutes Unit Empty x rfl
  exact sensory_role_is_not_intellectual_appearance s

/-- Alerting a rational subject to an intelligible is itself an intellectual
directed role.  A datum retained qua sensory preparation cannot be that role. -/
def SenseAlertsIntellect : Prop :=
  ∃ (Token Meaning : Type)
    (s : SensoryDatum Token)
    (a : IntellectualAlert Meaning),
    s.role = a.role

theorem sense_qua_sense_does_not_alert_intellect :
    ¬ SenseAlertsIntellect := by
  rintro ⟨Token, Meaning, s, a, sameRole⟩
  have hs : s.role = .sensoryPreparation := rfl
  have ha : a.role = .intellectualAlert := rfl
  exact sensory_role_is_not_intellectual_alert
    (hs.symm.trans (sameRole.trans ha))

/-- Preparatory relevance is compatible with non-constitution.  The sensory
datum can be retained as a resource while the intellectual content has a
different constitutive role. -/
theorem preparation_and_intellectual_appearance_are_compatible :
    ∃ (Token Meaning : Type)
      (s : SensoryDatum Token)
      (x : IntellectualContent Meaning),
      SensoryAsSense s ∧ AppearsToIntellect x ∧ s.role ≠ x.role := by
  refine ⟨Unit, Unit, ⟨()⟩, ⟨()⟩, rfl, rfl, ?_⟩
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
