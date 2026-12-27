namespace AllAppearanceLawRatios
-- A scope constraint: a law of appearance governs an appearance relation.
-- The relation may concern possible outcomes prior to any actual occurrence.
structure Theory (L V R : Type) where
  relation : V → R → Prop
  governs : L → V → R → Prop
  affinity : V → R → Prop
  actual : V → R → Prop
  recipientPresent : R → Prop
  lawScope : ∀ k v q, governs k v q → relation v q
  relationAffinity : ∀ v q, relation v q → affinity v q
  actualRelation : ∀ v q, actual v q → relation v q
  actualRequiresRecipient : ∀ v q, actual v q → recipientPresent q

def lawConcerningRecipient {L V R : Type} (T : Theory L V R) (k : L) (q : R) : Prop :=
  ∃ v, T.governs k v q

def bearerOfRatio {L V R : Type} (T : Theory L V R) (q : R) (k : L) : Prop :=
  ∃ v, T.relation v q ∧ T.governs k v q

theorem everyRatioLawConcerningRecipientIsBorneByIt
    {L V R : Type} (T : Theory L V R) :
    ∀ k q, lawConcerningRecipient T k q →
      bearerOfRatio T q k ∧ ∃ v, T.governs k v q ∧ T.affinity v q := by
  intro k q ⟨v,g⟩
  have rel := T.lawScope k v q g
  exact ⟨⟨v,rel,g⟩,⟨v,g,T.relationAffinity v q rel⟩⟩

theorem everyActualGovernedOccurrenceHasRecipientAndAffinity
    {L V R : Type} (T : Theory L V R) :
    ∀ k v q, T.governs k v q → T.actual v q →
      T.recipientPresent q ∧ T.affinity v q ∧ bearerOfRatio T q k := by
  intro k v q g a
  exact ⟨T.actualRequiresRecipient v q a,
    T.relationAffinity v q (T.actualRelation v q a),
    ⟨v,T.lawScope k v q g,g⟩⟩

theorem absentRecipientExcludesActualAppearance {L V R : Type}
    (T : Theory L V R) (q : R) (h : ¬ T.recipientPresent q) :
    ∀ v, ¬ T.actual v q := by
  intro v a; exact h (T.actualRequiresRecipient v q a)

-- The general law can govern two possible manifestations with one actual.
-- Model law-bearing without claiming deterministic individuation of an outcome.
def twoOutcomes : Theory Unit Bool Unit :=
  ⟨(fun _ _ => True), (fun _ _ _ => True), (fun _ _ => True),
    (fun v _ => v = true), (fun _ => True),
    (fun _ _ _ _ => trivial), (fun _ _ _ => trivial),
    (fun _ _ _ => trivial), (fun _ _ _ => trivial)⟩
theorem oneLawBorneWithPossibleAndActualManifestations :
    bearerOfRatio twoOutcomes () () ∧ twoOutcomes.governs () false () ∧
    twoOutcomes.governs () true () ∧ ¬ twoOutcomes.actual false () ∧
    twoOutcomes.actual true () := by
  refine ⟨⟨false,trivial,trivial⟩,trivial,trivial,?_,rfl⟩
  intro h; cases h
#print axioms everyRatioLawConcerningRecipientIsBorneByIt
#print axioms everyActualGovernedOccurrenceHasRecipientAndAffinity
#print axioms absentRecipientExcludesActualAppearance
#print axioms oneLawBorneWithPossibleAndActualManifestations
end AllAppearanceLawRatios