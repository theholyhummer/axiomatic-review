namespace GeneralAppearanceLaw
-- A law may govern a ratio of possible outcomes, an individual outcome,
-- or a distribution. No determinism or efficient cause is assumed.
structure AppearanceTheory (Law Visible Recipient : Type) where
  governs : Law → Visible → Recipient → Prop
  existsRecipient : Recipient → Prop
  appearance : Visible → Recipient → Prop
  affinity : Visible → Recipient → Prop
  recipientNecessary : ∀ v q, appearance v q → existsRecipient q
  appearanceSpecific : ∀ v q, appearance v q → affinity v q

def bears {L V R : Type} (T : AppearanceTheory L V R) (q : R) (k : L) : Prop :=
  ∃ v, T.governs k v q

def lawOfAnAppearance {L V R : Type} (T : AppearanceTheory L V R) (k : L) (q : R) : Prop :=
  ∃ v, T.governs k v q ∧ T.appearance v q

theorem allLawRatiosOfAppearanceAreBorneByTheirRecipient
    {L V R : Type} (T : AppearanceTheory L V R) :
    ∀ k q, lawOfAnAppearance T k q →
      bears T q k ∧ T.existsRecipient q ∧
        ∃ v, T.governs k v q ∧ T.affinity v q := by
  intro k q ⟨v,g,p⟩
  exact ⟨⟨v,g⟩,T.recipientNecessary v q p,⟨v,g,T.appearanceSpecific v q p⟩⟩

theorem noActualAppearanceForAbsentRecipient {L V R : Type}
    (T : AppearanceTheory L V R) (q : R) (h : ¬ T.existsRecipient q) :
    ∀ k, ¬ lawOfAnAppearance T k q := by
  intro k ⟨v,_,p⟩
  exact h (T.recipientNecessary v q p)

-- A law ratio may be borne by same recipient and concern several possible outcomes.
def manyOutcomeTheory : AppearanceTheory Unit Bool Unit :=
  ⟨(fun _ _ _ => True), (fun _ => True), (fun _ _ => True),
    (fun _ _ => True), (fun _ _ _ => trivial), (fun _ _ _ => trivial)⟩
theorem oneBearerManyGovernedManifestations :
    bears manyOutcomeTheory () () ∧
      manyOutcomeTheory.governs () false () ∧
      manyOutcomeTheory.governs () true () ∧ false ≠ true := by
  exact ⟨⟨false,trivial⟩,trivial,trivial,by decide⟩
theorem lawBearingAloneDoesNotFixOneOutcome :
    ¬ (∀ v w, manyOutcomeTheory.governs () v () →
      manyOutcomeTheory.governs () w () → v = w) := by
  intro h
  have z := h false true trivial trivial
  cases z
#print axioms allLawRatiosOfAppearanceAreBorneByTheirRecipient
#print axioms noActualAppearanceForAbsentRecipient
#print axioms oneBearerManyGovernedManifestations
#print axioms lawBearingAloneDoesNotFixOneOutcome
end GeneralAppearanceLaw