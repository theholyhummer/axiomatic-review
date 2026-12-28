import Lean
def v (b : Bool) : Int := if b then 1 else -1
theorem chsh (a a' b b' : Bool) : -2 ≤ v a*v b+v a*v b'+v a'*v b-v a'*v b' ∧ v a*v b+v a*v b'+v a'*v b-v a'*v b' ≤ 2 := by
  cases a <;> cases a' <;> cases b <;> cases b' <;> decide
def parity (a b c : Bool) := Bool.xor (Bool.xor a b) c
theorem mermin (a b c d e f g h i : Bool) : ¬ (parity a b c=false ∧ parity d e f=false ∧ parity g h i=false ∧ parity a d g=false ∧ parity b e h=false ∧ parity c f i=true) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> cases h <;> cases i <;> decide
def out (r a b : Bool) := Bool.xor r (a && b)
theorem noSignal (a b : Bool) : out false a b ≠ out true a b := by cases a <;> cases b <;> decide
theorem remoteDependence : out false false true ≠ out false true true := by decide
inductive D where | z | p | q | r | t deriving DecidableEq
open D
def meet (a b : D) := if a=b then a else if a=t then b else if b=t then a else z
def join (a b : D) := if a=b then a else if a=z then b else if b=z then a else t
theorem nonDist : meet p (join q r) ≠ join (meet p q) (meet p r) := by decide
theorem distinct {α : Type} (R : α → α → Prop) (x y : α) (h : ∀ z, ¬ R z z) (hr : R x y) : x ≠ y := by intro e; subst y; exact h x hr
theorem dependency (E C D : Prop) (h : E → C) : ¬ C → ¬ E := by intro nc e; exact nc (h e)
theorem incompleteCondition : (true && false) = false ∧ (true && true) = true := by decide
theorem failedConjunction : (true && false) = false ∧ true ≠ false := by decide
theorem lorentzSigns : (-2 : Int) < 0 ∧ 0 < (2 : Int) := by decide
theorem uncertainty (a b : Nat) (hp : a*b > 0) : ¬ (a=0 ∧ b=0) := by
  intro h
  rw [h.1,h.2] at hp
  exact Nat.not_lt_zero _ hp
theorem holeWitness : (true, false).1 = (true,true).1 ∧ (true,false).2 ≠ (true,true).2 := by decide
#print axioms chsh
#print axioms mermin
#print axioms noSignal
#print axioms remoteDependence
#print axioms nonDist
#print axioms distinct
#print axioms dependency
#print axioms incompleteCondition
#print axioms failedConjunction
#print axioms lorentzSigns
#print axioms uncertainty
#print axioms holeWitness
