-- Logical formalization of the explicitly stated definitions in W12 steps 9, 45, 65, 99.
-- "Ontic delimitation" is the distinguishability of two determinations within one bearer, as in ت٨*.
-- This does not prove that an object merely occupying an extended location is intrinsically extended.
namespace W12Closure
variable {S D L : Type}
structure Determination (s : S) where
  value : D

def TrueDifference (s : S) (a b : D) (inside : S → D → Prop) : Prop :=
  inside s a ∧ inside s b ∧ a ≠ b

def InternalDelimitation (s : S) (inside : S → D → Prop) : Prop :=
  ∃ a b, inside s a ∧ inside s b ∧
    ∃ P : D → Prop, P a ∧ ¬ P b

def InternalDifference (s : S) (inside : S → D → Prop) : Prop :=
  ∃ a b, TrueDifference s a b inside

-- W12 14, 73–77. The predicate a = · is determinate under actual inequality,
-- rather than an observable or a third individuating substance.
theorem differenceToDelimitation {s : S} {inside : S → D → Prop}
    (h : InternalDifference s inside) : InternalDelimitation s inside := by
  obtain ⟨a,b,ha,hb,hn⟩ := h
  exact ⟨a,b,ha,hb,fun d => a = d,rfl,hn⟩

theorem delimitationToDifference {s : S} {inside : S → D → Prop}
    (h : InternalDelimitation s inside) : InternalDifference s inside := by
  obtain ⟨a,b,ha,hb,P,hPa,hnPb⟩ := h
  refine ⟨a,b,ha,hb,?_⟩
  intro e; subst b; exact hnPb hPa

-- W12 ت٧* 45: intrinsic extension has two spatial determinations in the bearer itself.
def IntrinsicExtent (s : S) (insideSpatial : S → D → Prop) : Prop :=
  ∃ a b, insideSpatial s a ∧ insideSpatial s b ∧ a ≠ b

def AbsoluteIndividual (s : S) (insideSpatial : S → D → Prop) : Prop :=
  ¬ InternalDifference s insideSpatial

theorem extentImpliesDifference {s : S} {insideSpatial : S → D → Prop}
    (h : IntrinsicExtent s insideSpatial) : InternalDifference s insideSpatial := h

theorem extentImpliesDelimitation {s : S} {insideSpatial : S → D → Prop}
    (h : IntrinsicExtent s insideSpatial) : InternalDelimitation s insideSpatial :=
  differenceToDelimitation (extentImpliesDifference h)

theorem noAbsoluteIntrinsicExtended {s : S} {insideSpatial : S → D → Prop}
    (h : IntrinsicExtent s insideSpatial) (hn : AbsoluteIndividual s insideSpatial) :
    False := hn (extentImpliesDifference h)

-- Occupying an extent is a separate relation. A formal countervaluation keeps
-- two occupied positions and no intrinsic determinations. This is not a claim of physical existence.
def occupies (_s : Unit) (_l : Bool) : Prop := True
def insideNone (_s : Unit) (_l : Bool) : Prop := False

theorem occupiedExtentWithoutIntrinsicExtent :
    occupies () false ∧ occupies () true ∧ false ≠ true ∧
      ¬ IntrinsicExtent () insideNone := by
  refine ⟨True.intro,True.intro,by decide,?_⟩
  intro h
  obtain ⟨a,b,ha,_,_⟩ := h
  exact ha

-- Two names for one subject do not generate two actual determinates, and two
-- distinct predicates alone need not denote distinct bearers.
theorem identityPreservesPredicate {α : Type} {a b : α} (P : α → Prop)
    (h : a = b) (ha : P a) : P b := h ▸ ha

#print axioms differenceToDelimitation
#print axioms delimitationToDifference
#print axioms extentImpliesDifference
#print axioms extentImpliesDelimitation
#print axioms noAbsoluteIntrinsicExtended
#print axioms occupiedExtentWithoutIntrinsicExtent
#print axioms identityPreservesPredicate
end W12Closure
