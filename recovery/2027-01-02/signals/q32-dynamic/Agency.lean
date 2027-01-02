set_option warningAsError true
inductive Party | a | b
deriving DecidableEq
structure AltWorld where
 active : Party → Bool
 ready : Party → Bool
def altOccurs (w : AltWorld) := w.active Party.a || w.active Party.b
def altAdmissible (w : AltWorld) : Prop :=
 (∀ p, w.active p = true → w.ready p = true) ∧
 ¬(w.active Party.a = true ∧ w.active Party.b = true)
def altAttrib (w : AltWorld) (p : Party) := altOccurs w && w.active p
def left : AltWorld := ⟨fun p => match p with | .a => true | .b => false, fun _ => true⟩
def right : AltWorld := ⟨fun p => match p with | .a => false | .b => true, fun _ => true⟩
def altRecord (w : AltWorld) := (altOccurs w, w.ready Party.a, w.ready Party.b)
theorem leftAdmissible : altAdmissible left := ⟨fun _ _ => rfl, fun h => by cases h.2⟩
theorem rightAdmissible : altAdmissible right := ⟨fun _ _ => rfl, fun h => by cases h.1⟩
theorem altRecordEqual : altRecord left = altRecord right := rfl
theorem leftActualA : altAttrib left .a = true := rfl
theorem rightNotActualA : altAttrib right .a = false := rfl
theorem leftNotActualB : altAttrib left .b = false := rfl
theorem rightActualB : altAttrib right .b = true := rfl
theorem noActualAttributionAFromRecord (F : Bool × Bool × Bool → Bool) :
  ¬∀ w, altAdmissible w → F (altRecord w) = altAttrib w .a := by
  intro h
  have l : F (altRecord left) = true := h left leftAdmissible
  have r : F (altRecord left) = false := (congrArg F altRecordEqual).trans (h right rightAdmissible)
  cases l.symm.trans r
theorem noActualAttributionBFromRecord (F : Bool × Bool × Bool → Bool) :
  ¬∀ w, altAdmissible w → F (altRecord w) = altAttrib w .b := by
  intro h
  have l : F (altRecord left) = false := h left leftAdmissible
  have r : F (altRecord left) = true := (congrArg F altRecordEqual).trans (h right rightAdmissible)
  cases l.symm.trans r
def jointOccurs (a b : Bool) := a && b
def jointAttribA (a b : Bool) := jointOccurs a b && a
def jointAttribB (a b : Bool) := jointOccurs a b && b
theorem jointActualA : jointAttribA true true = true := rfl
theorem jointActualB : jointAttribB true true = true := rfl
theorem jointActualBoth : jointOccurs true true = true := rfl
theorem removingBPreventsJoint : jointOccurs true false = false := rfl
theorem removingAPreventsJoint : jointOccurs false true = false := rfl
theorem jointRequiresA (a b : Bool) (h : jointOccurs a b = true) : a = true := by
  cases a
  · cases h
  · rfl
theorem jointRequiresB (a b : Bool) (h : jointOccurs a b = true) : b = true := by
  cases b
  · cases a <;> cases h
  · rfl
theorem jointActualDoesNotImplyIndependentA :
  ¬(jointAttribA true true = true → jointOccurs true false = true) :=
  fun h => by cases h jointActualA
theorem jointActualDoesNotImplyIndependentB :
  ¬(jointAttribB true true = true → jointOccurs false true = true) :=
  fun h => by cases h jointActualB
def optionalOccurs (a b : Bool) := a || b
theorem optionalActualSame : optionalOccurs true true = jointOccurs true true := rfl
theorem optionalAIndependent : optionalOccurs true false = true := rfl
theorem optionalBIndependent : optionalOccurs false true = true := rfl
#print axioms leftAdmissible
#print axioms rightAdmissible
#print axioms altRecordEqual
#print axioms leftActualA
#print axioms rightNotActualA
#print axioms leftNotActualB
#print axioms rightActualB
#print axioms noActualAttributionAFromRecord
#print axioms noActualAttributionBFromRecord
#print axioms jointActualA
#print axioms jointActualB
#print axioms jointActualBoth
#print axioms removingBPreventsJoint
#print axioms removingAPreventsJoint
#print axioms jointRequiresA
#print axioms jointRequiresB
#print axioms jointActualDoesNotImplyIndependentA
#print axioms jointActualDoesNotImplyIndependentB
#print axioms optionalActualSame
#print axioms optionalAIndependent
#print axioms optionalBIndependent
