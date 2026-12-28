import Init
set_option autoImplicit false
namespace W38Comparative
abbrev V := Bool × Bool
def neg (p : V) : V := (p.2,p.1)
def andV (p q : V) : V := (p.1 && q.1,p.2 || q.2)
def accepted (p : V) : Prop := p.1 = true
def gap (p : V) : Prop := p.1 = false ∧ p.2 = false
def glut (p : V) : Prop := p.1 = true ∧ p.2 = true
theorem nonExplosion : ∃ p q : V, accepted p ∧ accepted (neg p) ∧ ¬ accepted q :=
  ⟨(true,true),(false,true),rfl,rfl,Bool.noConfusion⟩
theorem negAcceptedNotRejection : ∃ p : V, accepted (neg p) ∧ accepted p :=
  ⟨(true,true),rfl,rfl⟩
theorem fixedpoints (p : V) : neg p = p ↔ glut p ∨ gap p := by
  rcases p with ⟨a,b⟩
  unfold neg glut gap
  cases a <;> cases b <;> decide
theorem lpFixedpoint (p : V) (h : ¬ gap p) (e : neg p = p) : glut p := by
  cases (fixedpoints p).mp e with
  | inl g => exact g
  | inr g => exact False.elim (h g)
theorem gapSymmetry : ∃ p : V, neg p = p ∧ ¬ accepted p ∧ ¬ accepted (neg p) :=
  ⟨(false,false),rfl,Bool.noConfusion,Bool.noConfusion⟩
theorem liarNoTotalValue (b : Bool) : ¬ (b = !b) := by
  cases b <;> decide
theorem constructiveNoCoexistence (P : Prop) : ¬ (P ∧ (P → False)) :=
  fun h => h.2 h.1
def f (t : Nat) : Nat := t
def atAt (t r : Nat) : V := (decide (r = f t),decide (r ≠ f t))
def spread (t r : Nat) : V := (decide (r = f t ∨ r = f (t+1)),decide (r ≠ f t))
theorem sameTrajectoryDifferentSemantics : atAt 0 1 = (false,true) ∧ spread 0 1 = (true,true) := by decide
theorem atAtNoGlut (t r : Nat) : ¬ glut (atAt t r) := by
  intro h
  have e : r = f t := of_decide_eq_true h.1
  have ne : r ≠ f t := of_decide_eq_true h.2
  exact ne e
def report (caseN reportN : Nat) : Prop := reportN ≠ caseN
theorem eachReportPossible (i : Nat) (h : i < 100) :
    ∃ j : Nat, j < 100 ∧ report j i := by
  cases i with
  | zero => exact ⟨1,by decide, by intro e; cases e⟩
  | succ n => exact ⟨0,by decide,by intro e; cases e⟩
theorem noStateAllReports (j : Nat) (h : j < 100) :
    ¬ (∀ i : Nat, i < 100 → report j i) := by
  intro e
  exact e j h rfl
theorem typedTruth (b : Bool) : let higher : Bool := b; higher = b := rfl
#print axioms nonExplosion
#print axioms negAcceptedNotRejection
#print axioms fixedpoints
#print axioms lpFixedpoint
#print axioms gapSymmetry
#print axioms liarNoTotalValue
#print axioms constructiveNoCoexistence
#print axioms sameTrajectoryDifferentSemantics
#print axioms atAtNoGlut
#print axioms eachReportPossible
#print axioms noStateAllReports
#print axioms typedTruth
end W38Comparative
