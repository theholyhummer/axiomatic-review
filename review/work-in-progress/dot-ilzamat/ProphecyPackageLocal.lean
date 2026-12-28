namespace E9
structure Data where
  truthfulReports : Bool
  occurrence : Bool
  extraordinary : Bool
  divineAct : Bool
  challenge : Bool
  noOpposition : Bool
  context : Bool
  predictions : Bool
  historicalImpact : Bool
  socialChange : Bool
  wisdom : Bool
  justice : Bool
  linguisticProperties : Bool
  virtue : Bool
  communityAgreement : Bool
  privateExperienceReport : Bool
  practicalNeed : Bool
  deriving DecidableEq
structure World where
  data : Data
  appointment : Bool
  communication : Bool
  intendedConfirmation : Bool
  guaranteeOfMessage : Bool
  -- An actual alternative wise aim with no claim of divine deception.
  altWiseAim : Bool
  subjectMistakesAim : Bool
  deriving DecidableEq
def packageData : Data :=
  ⟨true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true⟩
def package (w : World) : Prop := w.data = packageData
def prophecy (w : World) : Prop :=
  w.appointment = true ∧ w.communication = true ∧
  w.intendedConfirmation = true ∧ w.guaranteeOfMessage = true
def yesWorld : World := ⟨packageData,true,true,true,true,false,false⟩
def noWorld : World := ⟨packageData,false,false,false,false,true,true⟩
theorem sameFullData : yesWorld.data = noWorld.data := rfl
theorem firstWorld : package yesWorld ∧ prophecy yesWorld :=
  ⟨rfl, rfl,rfl,rfl,rfl⟩
theorem secondWorld : package noWorld ∧ ¬ prophecy noWorld ∧
  noWorld.altWiseAim = true ∧ noWorld.subjectMistakesAim = true := by
  refine ⟨rfl, ?_, rfl, rfl⟩
  intro h; exact Bool.false_ne_true h.1
theorem dataNotEntailingProphecy : ¬ ∀ w, package w → prophecy w := by
  intro h; exact secondWorld.2.1 (h noWorld secondWorld.1)
theorem dataNotEntailingAbsence : ¬ ∀ w, package w → ¬ prophecy w := by
  intro h; exact h yesWorld firstWorld.1 firstWorld.2
theorem trueAppointmentAndGuaranteeSuffice (w : World)
    (a : w.appointment = true) (c : w.communication = true)
    (i : w.intendedConfirmation = true) (g : w.guaranteeOfMessage = true) :
    prophecy w := ⟨a,c,i,g⟩
theorem incompleteJustificationExcluded (complete missing : Prop)
    (dependency : complete → missing) (h : ¬ missing) : ¬ complete :=
  fun done => h (dependency done)
#print axioms sameFullData
#print axioms firstWorld
#print axioms secondWorld
#print axioms dataNotEntailingProphecy
#print axioms dataNotEntailingAbsence
#print axioms trueAppointmentAndGuaranteeSuffice
#print axioms incompleteJustificationExcluded
end E9
