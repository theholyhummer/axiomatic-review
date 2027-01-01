/- W03: local actual-revision evidence + exact directional change.
   Documentary authenticity is established separately by byte locks and native receipt.
   No universal excluded middle, no choice, no Q0/Q1, no held Q5 proposition.
-/
namespace W03

def oldText : String := "١٠ الفصل في تحقق إدراك فرق معين بين المأخوذين في المقارنة أو انتفائه (حصر، م٢). ويحفظ متعلق التمييز المعطى في ٩ من جهته في شقي الفصل."
def newText : String := "١٠ قد حصل من فرض ٩ شاهد إدراك الفرق بين المأخوذين بحسب ت١ و٤. فندخل من هذا الشاهد الفصل: الفرق مدرك في المقارنة أو منتف منها (م٢، الإدخال من طرف الثبوت)."

inductive Phase where
  | pre
  | post
  deriving DecidableEq

def actualTextAt : Phase → String
  | .pre => oldText
  | .post => newText

def written (p : Phase) : Prop := actualTextAt p = newText

theorem exactOldTextNotNew : oldText ≠ newText := by decide
theorem oldReportAbsent : ¬written .pre := exactOldTextNotNew
theorem newReportPresent : written .post := rfl
-- Finite exact match, not a universal theorem of bivalent judgment.
theorem finiteMatchDivision (a b : String) : a = b ∨ a ≠ b := Decidable.em (a = b)
-- Stronger concrete route: actual negative branch is positively witnessed.
theorem oldReportSplit : written .pre ∨ ¬written .pre := Or.inr oldReportAbsent
theorem oldAffirmationRejected (h : written .pre) : False := oldReportAbsent h
theorem noThirdForActualSplit (h₁ : ¬written .pre) (h₂ : ¬¬written .pre) : False := h₂ h₁

def obtainedAfterAbsence {S : Type} (P : S → Prop) (u v : S) : Prop := ¬ P u ∧ P v

def preserved {S : Type} (P : S → Prop) (u v : S) : Prop := P u ↔ P v

theorem actualAcquisition : obtainedAfterAbsence written .pre .post :=
  ⟨oldReportAbsent, newReportPresent⟩

theorem actualAcquisitionNotPreserved : ¬preserved written .pre .post := by
  intro h
  exact oldReportAbsent (h.mpr newReportPresent)

theorem differentActualPhases : Phase.pre ≠ Phase.post := by
  intro h
  exact oldReportAbsent (h ▸ newReportPresent)

-- General signed state change. A witnessed alteration includes its particular
-- direction of state-difference; this doesn't assert excluded middle.
def stateChange {S : Type} (P : S → Prop) (u v : S) : Prop :=
  (¬P u ∧ P v) ∨ (P u ∧ ¬P v)

inductive LaterState where
  | obtaining
  | notObtaining

def stateObtains {S : Type} (P : S → Prop) (s : LaterState) (p : S) : Prop :=
  match s with
  | .obtaining => P p
  | .notObtaining => ¬P p

-- In a loss, later *absence* is the newly obtaining state;
-- no existential assertion that absence is a separate positive thing.
theorem laterStateNew {S : Type} {P : S → Prop} {u v : S}
    (h : stateChange P u v) :
    ∃ s : LaterState, ¬ stateObtains P s u ∧ stateObtains P s v := by
  cases h with
  | inl hpos =>
    exact ⟨.obtaining, hpos.1, hpos.2⟩
  | inr hneg =>
    exact ⟨.notObtaining, (fun hn => hn hneg.1), hneg.2⟩

theorem arisingDistinct {S : Type} {P : S → Prop} {u v : S}
    (h : obtainedAfterAbsence P u v) : u ≠ v := by
  intro e
  exact h.1 (e.symm ▸ h.2)

theorem changingDistinct {S : Type} {P : S → Prop} {u v : S}
    (h : stateChange P u v) : u ≠ v := by
  obtain ⟨s, hnone, hthere⟩ := laterStateNew h
  exact arisingDistinct (P := stateObtains P s) ⟨hnone,hthere⟩

-- Direction of the *particular* recorded transition. Not global causal rank.
structure ActualOperation (S : Type) where
  pre : S
  post : S

def beforeIn {S : Type} (op : ActualOperation S) (u v : S) : Prop :=
  u = op.pre ∧ v = op.post

def actualRevision : ActualOperation Phase := ⟨.pre,.post⟩

theorem actualDirection : beforeIn actualRevision .pre .post := ⟨rfl,rfl⟩
theorem actualNotReverse : ¬beforeIn actualRevision .post .pre := by
  intro h
  exact differentActualPhases h.1.symm

theorem genericDirection {S : Type} {P : S → Prop} (op : ActualOperation S)
    (h : stateChange P op.pre op.post) :
    beforeIn op op.pre op.post ∧ ¬ beforeIn op op.post op.pre := by
  refine ⟨⟨rfl,rfl⟩, ?_⟩
  intro e
  exact changingDistinct h e.1.symm

theorem genericWholePoles {S : Type} {P : S → Prop} (op : ActualOperation S)
    (h : stateChange P op.pre op.post) :
    ∃ s, (¬stateObtains P s op.pre) ∧ stateObtains P s op.post ∧
       op.pre ≠ op.post ∧ beforeIn op op.pre op.post ∧
       ¬ beforeIn op op.post op.pre := by
  obtain ⟨s,hs₁,hs₂⟩ := laterStateNew h
  obtain ⟨hd,hn⟩ := genericDirection op h
  exact ⟨s,hs₁,hs₂,changingDistinct h,hd,hn⟩

theorem actualWholePoles :
    ∃ s, (¬stateObtains written s actualRevision.pre) ∧
       stateObtains written s actualRevision.post ∧
       actualRevision.pre ≠ actualRevision.post ∧
       beforeIn actualRevision actualRevision.pre actualRevision.post ∧
       ¬beforeIn actualRevision actualRevision.post actualRevision.pre :=
  genericWholePoles actualRevision (Or.inl actualAcquisition)

def noChange {S : Type} (P : S → Prop) : Prop := ∀ u v, ¬stateChange P u v
theorem denyAllRefuted : ¬noChange written := by
  intro h
  exact h .pre .post (Or.inl actualAcquisition)

-- Same proof for either truth of the inscribed proposition or its falsity.
-- The truth of the quoted Q5 assertion is intentionally absent from the premises.
theorem changeIndependentOfContent (inscribedContent : Prop) :
    (inscribedContent → stateChange written .pre .post) ∧
    (¬inscribedContent → stateChange written .pre .post) :=
  ⟨fun _ => Or.inl actualAcquisition, fun _ => Or.inl actualAcquisition⟩

theorem noNeedMentalEpisode (mentalEpisode : Prop) :
    (mentalEpisode → stateChange written .pre .post) ∧
    (¬mentalEpisode → stateChange written .pre .post) :=
  ⟨fun _ => Or.inl actualAcquisition, fun _ => Or.inl actualAcquisition⟩

-- A removal instance is not an acquisition of the old positive inscription.
def removed : Phase → Prop
  | .pre => True
  | .post => False

theorem removalIsChange : stateChange removed .pre .post :=
  Or.inr ⟨True.intro, id⟩
theorem removalLaterNegativeState :
    ¬ stateObtains removed .notObtaining .pre ∧ stateObtains removed .notObtaining .post :=
  ⟨fun h => h True.intro, id⟩
theorem removalNotOldPositiveAcquisition : ¬obtainedAfterAbsence removed .pre .post :=
  fun h => h.1 True.intro

#print axioms exactOldTextNotNew
#print axioms oldReportAbsent
#print axioms newReportPresent
#print axioms finiteMatchDivision
#print axioms oldReportSplit
#print axioms oldAffirmationRejected
#print axioms noThirdForActualSplit
#print axioms actualAcquisition
#print axioms actualAcquisitionNotPreserved
#print axioms differentActualPhases
#print axioms laterStateNew
#print axioms arisingDistinct
#print axioms changingDistinct
#print axioms actualDirection
#print axioms actualNotReverse
#print axioms genericDirection
#print axioms genericWholePoles
#print axioms actualWholePoles
#print axioms denyAllRefuted
#print axioms changeIndependentOfContent
#print axioms noNeedMentalEpisode
#print axioms removalIsChange
#print axioms removalLaterNegativeState
#print axioms removalNotOldPositiveAcquisition

end W03
