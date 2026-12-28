structure Prop3 where
  a : Bool
  b : Bool
  c : Bool
abbrev val (x : Bool) : Nat := if x then 1 else 0
def count (p : Prop3) : Nat := val p.a + val p.b + val p.c
def Positive (p : Prop3) : Prop := 2 ≤ count p
def neg (p : Prop3) : Prop3 := ⟨!p.a,!p.b,!p.c⟩
def entails (p q : Prop3) : Prop :=
  (p.a = true → q.a = true) ∧ (p.b = true → q.b = true) ∧ (p.c = true → q.c = true)
theorem positivityComplement (p : Prop3) :
  (Positive p ∨ Positive (neg p)) ∧ ¬ (Positive p ∧ Positive (neg p)) := by
  rcases p with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> unfold Positive count val neg <;> decide
theorem positivityMonotone (p q : Prop3) :
  Positive p → entails p q → Positive q := by
  rcases p with ⟨a,b,c⟩
  rcases q with ⟨d,e,f⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> unfold Positive count val entails <;> decide
def pAB : Prop3 := ⟨true,true,false⟩
def pAC : Prop3 := ⟨true,false,true⟩
def pBC : Prop3 := ⟨false,true,true⟩
def common : Prop3 := ⟨pAB.a && pAC.a && pBC.a,pAB.b && pAC.b && pBC.b,pAB.c && pAC.c && pBC.c⟩
theorem finite_majority_common_not_positive :
  Positive pAB ∧ Positive pAC ∧ Positive pBC ∧ ¬ Positive common := by unfold Positive count val common pAB pAC pBC; decide
#print axioms positivityComplement
#print axioms positivityMonotone
#print axioms finite_majority_common_not_positive
