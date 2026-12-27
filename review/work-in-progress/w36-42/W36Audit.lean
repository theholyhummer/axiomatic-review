-- Local logical consequences; not a formalization of unproved universal
-- claims about external flux or numerical identity.
structure Inquiry where
  subject : Bool
  determinateAppearance : Bool
  pattern : Bool
  knowsLaw : Bool
  hasLaw : Bool
  trueJudgment : Bool
def singleAppearanceInquiry : Inquiry := ⟨true,true,true,false,true,true⟩
def allFour (x : Inquiry) : Prop :=
  x.determinateAppearance = true ∧ x.pattern = true ∧
  x.knowsLaw = true ∧ x.trueJudgment = true
theorem law_exists_without_law_knowledge :
    singleAppearanceInquiry.hasLaw = true ∧
    singleAppearanceInquiry.trueJudgment = true ∧
    ¬ allFour singleAppearanceInquiry := by
  exact ⟨rfl,rfl,fun h => Bool.noConfusion h.2.2.1⟩
theorem no_all_four_from_judgment :
    ¬(∀ x : Inquiry, x.trueJudgment = true → x.subject = true →
        x.determinateAppearance = true → x.pattern = true → allFour x) := by
  intro h
  exact Bool.noConfusion (h singleAppearanceInquiry rfl rfl rfl rfl).2.2.1
-- The direct presentation and the intended referent may differ while
-- the presentation is used to obtain a judgment about the referent.
structure RelationWitness where
  immediate : Bool
  intended : Bool
  truthful : Bool
def indirectJudgment : RelationWitness := ⟨true,false,true⟩
theorem immediate_not_necessarily_intended :
    indirectJudgment.truthful = true ∧
    indirectJudgment.immediate ≠ indirectJudgment.intended :=
  ⟨rfl, fun h => Bool.noConfusion h⟩
theorem no_reference_identity_from_truth :
    ¬ (∀ w : RelationWitness, w.truthful = true →
         w.immediate = w.intended) :=
  fun h => Bool.noConfusion (h indirectJudgment rfl)
-- The role of a distinction and being an ontic accident are logically
-- different conditions; a proof excluding their conjunction needs more
-- than the first condition by itself.
structure PatternRole where
   differentiates : Bool
   accidental : Bool
def both : PatternRole := ⟨true,true⟩
theorem not_nonaccident_from_difference :
    ¬ (∀ x : PatternRole, x.differentiates = true →
        x.accidental = false) :=
   fun h => Bool.noConfusion (h both rfl)

-- A truth condition for the particular judgment entails its application
-- to the specified subject: this does not establish any ontology beyond
-- the role of that relation.
theorem negated_application_refutes_truth
    {Truth Application : Prop} (warrant : Truth → Application)
    (truth : Truth) (notApplication : ¬ Application) : False :=
  notApplication (warrant truth)
theorem no_inclusion_without_subject
    {Inclusion Subject : Prop} (requiresSubject : Inclusion → Subject)
    (missingSubject : ¬ Subject) : ¬ Inclusion :=
  fun p => missingSubject (requiresSubject p)
theorem no_inclusion_without_truth
    {Inclusion Truth : Prop} (requiresTruth : Inclusion → Truth)
    (missingTruth : ¬ Truth) : ¬ Inclusion :=
  fun p => missingTruth (requiresTruth p)

#print axioms law_exists_without_law_knowledge
#print axioms no_all_four_from_judgment
#print axioms immediate_not_necessarily_intended
#print axioms no_reference_identity_from_truth
#print axioms not_nonaccident_from_difference
#print axioms negated_application_refutes_truth
#print axioms no_inclusion_without_subject
#print axioms no_inclusion_without_truth
