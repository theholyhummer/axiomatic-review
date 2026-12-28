-- Exact algebra at c=1 using rational factors scaled to integer numerators.
-- These verify restricted mathematics, not empirical validity or metaphysical ontology.
def boostT (t x : Int) := 5*t - 3*x
def boostX (t x : Int) := 5*x - 3*t
theorem spacelikeOrderFlip : (1 : Int) > 0 ∧ boostT 1 2 = -1 := by decide
theorem scaledIntervalWitness :
    boostT 1 2 * boostT 1 2 - boostX 1 2 * boostX 1 2 = 16*(1*1-2*2) := by decide
theorem specificTimelikeOrder : boostT 1 0 > 0 ∧ boostT 5 3 > 0 := by decide
theorem properTimePathWitness : (10 : Nat)^2 - 0^2 = 10^2 ∧
    5^2 - 3^2 = 4^2 ∧ 4+4 = 8 ∧ 8 ≠ 10 := by decide
-- For pairs A=(0,0), B=(0,2), C=(1,0), coordinates are in (t,x).
def simNumerator (p q : Int × Int) (vNum vDen : Int) :=
    vDen*(q.1-p.1)-vNum*(q.2-p.2)
theorem crossFrameSimultaneity :
    simNumerator (0,0) (0,2) 0 1 = 0 ∧
    simNumerator (0,2) (1,0) (-1) 2 = 0 ∧
    (∀ (n : Int) (d : Nat), 0 < (d : Int) → simNumerator (0,0) (1,0) n d > 0) := by
  refine ⟨by decide, by decide, ?_⟩
  intro n d hd
  change (d : Int) * 1 - n * 0 > 0
  have he : (d : Int) * 1 = (d : Int) := congrArg Int.ofNat (Nat.mul_one d)
  have h1 : (d : Int) * 1 - n * 0 = (d : Int) - n * 0 := congrArg (fun q : Int => q - n * 0) he
  have h2 : (d : Int) - n * 0 = (d : Int) - 0 := congrArg (fun q : Int => (d : Int) - q) (Int.mul_zero n)
  have h3 : (d : Int) - 0 = (d : Int) := Int.add_zero d
  have e := h1.trans (h2.trans h3)
  exact Eq.mpr (congrArg (fun q : Int => q > 0) e) hd
def val (x : Bool) : Int := if x then 1 else -1
def chsh (a0 a1 b0 b1 : Bool) : Int :=
    val a0*(val b0 + val b1) + val a1*(val b0 - val b1)
theorem CHSH_local_pointwise (a0 a1 b0 b1 : Bool) :
    chsh a0 a1 b0 b1 = 2 ∨ chsh a0 a1 b0 b1 = -2 := by
  cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> decide
theorem CHSH_local_bound (a0 a1 b0 b1 : Bool) :
    -2 ≤ chsh a0 a1 b0 b1 ∧ chsh a0 a1 b0 b1 ≤ 2 := by
  rcases CHSH_local_pointwise a0 a1 b0 b1 with h | h <;> rw [h] <;> decide
-- Square of quantum bound 2√2 is 8, exceeds local bound squared 4.
theorem quantumSquareWitness : (8 : Nat) > 4 := by decide
def prod3 (a b c : Bool) : Int := val a * val b * val c
theorem merminNoncontextualParity
    (a b c d e f g h i : Bool) :
    ¬ (prod3 a b c = 1 ∧ prod3 d e f = 1 ∧ prod3 g h i = 1 ∧
      prod3 a d g = 1 ∧ prod3 b e h = 1 ∧ prod3 c f i = -1) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> cases h <;> cases i <;> decide
-- Same physical relation with independent alternative interpretation of an
-- extra actuality predicate: purely logical underdetermination witness.
inductive Event where | earlier | later deriving DecidableEq
structure Geometry where causal : Event → Event → Prop
def geometry : Geometry := ⟨fun a b => a = b ∨ (a = .earlier ∧ b = .later)⟩
def allActual (_ _ : Event) : Prop := True
def localPastActual (p q : Event) : Prop := geometry.causal q p
theorem sameGeometryDifferentActuality :
    allActual .earlier .later ∧ ¬ localPastActual .earlier .later := by
  refine ⟨trivial, ?_⟩
  intro h
  rcases h with h | h
  · cases h
  · cases h.1
#print axioms spacelikeOrderFlip
#print axioms scaledIntervalWitness
#print axioms specificTimelikeOrder
#print axioms properTimePathWitness
#print axioms crossFrameSimultaneity
#print axioms CHSH_local_pointwise
#print axioms CHSH_local_bound
#print axioms quantumSquareWitness
#print axioms merminNoncontextualParity
#print axioms sameGeometryDifferentActuality
