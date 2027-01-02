set_option warningAsError true
universe u
inductive Model (R : Type u) where
| free : R → Model R
| bound : R → Model R
def record {R : Type u} : Model R → R
| .free r => r
| .bound r => r
def common {R : Type u} : Model R → Bool
| .free _ => false
| .bound _ => true
def admissibleAbsence {R : Type u} (w : Model R) : Prop := common w = false
def Carrier := Unit
theorem simpleCarrier (x y : Carrier) : x = y := by cases x; cases y; rfl
theorem eachProjection {R : Type u} (r : R) :
  record (.free r) = record (.bound r) := rfl
theorem preservation {R : Type u} (P : R → Prop) (r : R) :
  P (record (.free r)) ↔ P (record (.bound r)) := Iff.rfl
theorem absenceFree {R : Type u} (r : R) : admissibleAbsence (.free r) := rfl
theorem absenceBound {R : Type u} (r : R) : ¬admissibleAbsence (.bound r) := by
  intro h; cases h
theorem noSufficiency {R : Type u} (P : R → Prop) (r : R) (h : P r) :
  ¬∀ w : Model R, P (record w) → admissibleAbsence w :=
  fun f => absenceBound r (f (.bound r) h)
theorem noDenial {R : Type u} (P : R → Prop) (r : R) (h : P r) :
  ¬∀ w : Model R, P (record w) → ¬admissibleAbsence w :=
  fun f => f (.free r) h (absenceFree r)
theorem noExactDecision {R : Type u} (F : R → Bool) (r : R) :
  ¬∀ w : Model R, F (record w) = common w := by
  intro h
  have a : F r = false := h (.free r)
  have b : F r = true := h (.bound r)
  have c : false = true := a.symm.trans b
  cases c
#print axioms simpleCarrier
#print axioms eachProjection
#print axioms preservation
#print axioms absenceFree
#print axioms absenceBound
#print axioms noSufficiency
#print axioms noDenial
#print axioms noExactDecision
