-- Formal skeleton for W13 t5*, t7* and I 7–17.
-- The domain is the author's subject of judgment; each member supplies an actual change
-- with a conserved subject and a previously absent, subsequently present state.
-- This proves persistence of potentiality in that domain. It does not identify all conserved subjects.
namespace W13Closure
variable {R T H : Type}
variable (actual : T → Prop) (state : H → T → Prop)
def Necessity (h : H) : Prop := ∀ t, actual t → state h t
def Impossibility (h : H) : Prop := ∀ t, actual t → ¬ state h t
def Possibility (h : H) : Prop := ¬ Necessity actual state h ∧ ¬ Impossibility actual state h
-- Witnessed non-possession and possession in one conserved subject negate both modalities.
theorem actualChangeGivesPossibility {h : H} {t0 t1 : T}
    (ha0 : actual t0) (ha1 : actual t1)
    (hn : ¬ state h t0) (hy : state h t1) :
    Possibility actual state h :=
  ⟨fun hn0 => hn (hn0 t0 ha0), fun hi => hi t1 ha1 hy⟩
-- For every rank in the preserved field of judgment, an actual change is present.
def ChangedField (inField : R → Prop) : Prop :=
  ∀ r, inField r → ∃ h t0 t1, actual t0 ∧ actual t1 ∧ ¬ state h t0 ∧ state h t1

theorem possibilityPersistsOverJudgmentField (inField : R → Prop)
    (hfield : ChangedField actual state inField) :
    ∀ r, inField r → ∃ h, Possibility actual state h := by
  intro r hr
  obtain ⟨h,t0,t1,ha0,ha1,hn,hy⟩ := hfield r hr
  exact ⟨h, actualChangeGivesPossibility actual state ha0 ha1 hn hy⟩

-- Negating the persistence result while the domain remains yields contradiction.
theorem noPossibilityAbsenceInField (inField : R → Prop)
    (hfield : ChangedField actual state inField)
    (r : R) (hr : inField r) (hno : ¬ ∃ h, Possibility actual state h) : False :=
  hno (possibilityPersistsOverJudgmentField actual state inField hfield r hr)

-- The per-rank existence of a subject of predication is insufficient for unique
-- bearer across ranks, retained as a countervaluation rather than hidden hypothesis.
def carrier (r h : Bool) := r = h
theorem eachRankBearer (r : Bool) : ∃ h, carrier r h := ⟨r,rfl⟩
theorem noNumericallyUniformBearer : ¬ ∃ h, ∀ r, carrier r h := by
  intro he
  obtain ⟨h,hh⟩ := he
  have e : false = true := (hh false).trans (hh true).symm
  cases e

#print axioms actualChangeGivesPossibility
#print axioms possibilityPersistsOverJudgmentField
#print axioms noPossibilityAbsenceInField
#print axioms eachRankBearer
#print axioms noNumericallyUniformBearer
end W13Closure
