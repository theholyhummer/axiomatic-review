-- Re-authored January 2. A and B are judgment families with distinct
-- constructions; A's designated slot is distinct from the proof data
-- inside an independently granted B conjunction.
set_option warningAsError true

inductive End where | a | b
deriving DecidableEq
inductive Origin where | a | b
deriving DecidableEq

def A (s : Bool) : Prop := s = true
def B (s : Bool) : Prop := A s ∧ A s

def Claim (e : End) (s : Bool) : Prop := match e with
| .a => A s
| .b => B s

def Signed (e : End) (s : Bool) : Prop := match s with
| false => ¬ Claim e false
| true => Claim e true

theorem positiveA : Signed .a true := rfl
theorem positiveB : Signed .b true := ⟨rfl,rfl⟩
theorem negativeA : Signed .a false := by intro h; exact Bool.noConfusion h
theorem negativeB : Signed .b false := by intro h; exact Bool.noConfusion h.1

def aToB (s : Bool) : Signed .a s → Signed .b s := by
  cases s
  · exact fun na hb => na hb.1
  · exact fun a => ⟨a,a⟩
def bToA (s : Bool) : Signed .b s → Signed .a s := by
  cases s
  · exact fun nb a => nb ⟨a,a⟩
  · exact fun b => b.1

theorem aToBPos (a : A true) : aToB true a = (show B true from ⟨a,a⟩) := rfl
theorem aToBNeg (na : ¬ A false) (b : B false) : aToB false na b = na b.1 := rfl
theorem bToAPos (b : B true) : bToA true b = b.1 := rfl
theorem bToANeg (nb : ¬ B false) (a : A false) : bToA false nb a = nb ⟨a,a⟩ := rfl

inductive Receipt (s : Bool) : End → Type where
| initialA : Signed .a s → Receipt s .a
| initialB : Signed .b s → Receipt s .b
| fromA : Receipt s .a → Receipt s .b
| fromB : Receipt s .b → Receipt s .a

def Receipt.payload {e : End} {s : Bool} : Receipt s e → Signed e s
| .initialA a => a
| .initialB b => b
| .fromA r => aToB s r.payload
| .fromB r => bToA s r.payload

def Receipt.origin {e : End} {s : Bool} : Receipt s e → Origin
| .initialA _ => .a
| .initialB _ => .b
| .fromA r => r.origin
| .fromB r => r.origin

def Receipt.depth {s : Bool} {e : End} : Receipt s e → Nat
| .initialA _ => 0
| .initialB _ => 0
| .fromA r => r.depth+1
| .fromB r => r.depth+1

def initialA (s : Bool) : Receipt s .a := match s with
| false => .initialA negativeA
| true => .initialA positiveA

def initialB (s : Bool) : Receipt s .b := match s with
| false => .initialB negativeB
| true => .initialB positiveB

def receipt (s : Bool) (r : Origin) (e : End) : Receipt s e :=
match r,e with
| .a,.a => initialA s
| .a,.b => .fromA (initialA s)
| .b,.a => .fromB (initialB s)
| .b,.b => initialB s

theorem signedActual (r : Origin) (e : End) (s : Bool) : Signed e s :=
  (receipt s r e).payload
theorem receiptOrigin (r : Origin) (e : End) (s : Bool) : (receipt s r e).origin = r := by
  cases s <;> cases r <;> cases e <;> rfl
theorem originA_pos : (receipt true .a .b).origin = .a := rfl
theorem originB_pos : (receipt true .b .a).origin = .b := rfl
theorem originA_neg : (receipt false .a .b).origin = .a := rfl
theorem originB_neg : (receipt false .b .a).origin = .b := rfl

-- Length of the source-occurrence address exceeds the length of the use
-- address for a derivation with one transfer, rather than content identity.
def addressLength (r : Origin) (e : End) : Nat :=
  match r,e with
  | .a,.a => 1
  | .a,.b => 0
  | .b,.a => 0
  | .b,.b => 1

theorem aAddress : addressLength .a .a = addressLength .a .b + 1 := rfl
theorem bAddress : addressLength .b .b = addressLength .b .a + 1 := rfl
theorem aReverseImpossible : ¬ addressLength .a .b > addressLength .a .a := by
  change ¬ 1 < 0
  exact Nat.not_lt_zero 1
theorem bReverseImpossible : ¬ addressLength .b .a > addressLength .b .b := by
  change ¬ 1 < 0
  exact Nat.not_lt_zero 1

def row (_r : Origin) (s : Bool) : Bool × Bool := (s,s)
def table (r : Origin) : (Bool × Bool) × (Bool × Bool) := (row r false,row r true)
theorem sameRow (s : Bool) : row .a s = row .b s := rfl
theorem sameTable : table .a = table .b := rfl

theorem positiveCells (r : Origin) :
  Claim .a true ∧ Claim .b true := ⟨signedActual r .a true,signedActual r .b true⟩
theorem negativeCells (r : Origin) :
  (¬ Claim .a false) ∧ (¬ Claim .b false) := ⟨signedActual r .a false,signedActual r .b false⟩
theorem mutualPositive (_r : Origin) (s : Bool) : Claim .a s ↔ Claim .b s :=
  ⟨fun a => ⟨a,a⟩, fun b => b.1⟩
theorem mutualNegative (_r : Origin) (s : Bool) : (¬ Claim .a s) ↔ (¬ Claim .b s) :=
  ⟨fun na b => na b.1, fun nb a => nb ⟨a,a⟩⟩

theorem exactPositiveValue (r : Origin) (e : End) (s : Bool) :
    Claim e s ↔ s = true := by
  cases s
  · constructor
    · intro c; exact False.elim ((signedActual r e false) c)
    · intro h; exact False.elim (Bool.noConfusion h)
  · constructor
    · intro _; rfl
    · intro _; exact signedActual r e true

theorem exactNegativeValue (r : Origin) (e : End) (s : Bool) :
    (¬ Claim e s) ↔ s = false := by
  cases s
  · constructor
    · intro _; rfl
    · intro _; exact signedActual r e false
  · constructor
    · intro n; exact False.elim (n (signedActual r e true))
    · intro h; exact False.elim (Bool.noConfusion h)

theorem noCompleteTableRoot (f : ((Bool × Bool) × (Bool × Bool)) → Origin) :
  ¬ (∀ r : Origin, f (table r) = r) := by
  intro h
  have ha := h Origin.a
  have hb := h Origin.b
  have hEq : Origin.a = Origin.b := ha.symm.trans (sameTable ▸ hb)
  cases hEq

def indexedData {I : Type} (r : Origin) (s : I → Bool) (i : I) := row r (s i)
theorem indexedEqual {I : Type} (s : I → Bool) (i : I) :
  indexedData .a s i = indexedData .b s i := rfl

def nextHistory (r : Origin) (choose : List (Bool×Bool) → Bool) (h : List (Bool×Bool)) :
  List (Bool×Bool) := h ++ [row r (choose h)]
def history (r : Origin) (choose : List (Bool×Bool) → Bool) (h : List (Bool×Bool)) : Nat → List (Bool×Bool)
| 0 => h
| n+1 => history r choose (nextHistory r choose h) n

theorem adaptiveEqual (choose : List (Bool×Bool) → Bool) (h : List (Bool×Bool)) (n : Nat) :
    history .a choose h n = history .b choose h n := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    change history .a choose (nextHistory .a choose h) n =
           history .b choose (nextHistory .b choose h) n
    have h' : nextHistory .a choose h = nextHistory .b choose h := rfl
    rw [h']
    exact ih _

theorem noAdaptiveRecovery (choose : List (Bool×Bool) → Bool) (h : List (Bool×Bool)) (n : Nat)
    (f : List (Bool×Bool) → Origin) :
  ¬ (∀ r : Origin, f (history r choose h n) = r) := by
  intro k
  have ha := k Origin.a
  have hb := k Origin.b
  rw [← adaptiveEqual choose h n] at hb
  have hEq : Origin.a = Origin.b := ha.symm.trans hb
  cases hEq

theorem noIndexedRecovery {I : Type} (s : I → Bool) (f : (I → Bool×Bool) → Origin) :
  ¬ (∀ r : Origin, f (indexedData r s) = r) := by
  intro h
  have ha := h Origin.a
  have hb := h Origin.b
  -- Both functions are definitionally equal; no funext axiom needed.
  have heq : indexedData .a s = indexedData .b s := rfl
  rw [← heq] at hb
  have q : Origin.a = Origin.b := ha.symm.trans hb
  cases q

theorem occurrenceRootDistinguishes (s : Bool) :
    (receipt s .a .a).origin ≠ (receipt s .b .a).origin := by
  rw [receiptOrigin,receiptOrigin]
  intro h; cases h

#print axioms positiveA
#print axioms positiveB
#print axioms negativeA
#print axioms negativeB
#print axioms aToBPos
#print axioms aToBNeg
#print axioms bToAPos
#print axioms bToANeg
#print axioms signedActual
#print axioms receiptOrigin
#print axioms originA_pos
#print axioms originB_pos
#print axioms originA_neg
#print axioms originB_neg
#print axioms aAddress
#print axioms bAddress
#print axioms aReverseImpossible
#print axioms bReverseImpossible
#print axioms sameRow
#print axioms sameTable
#print axioms positiveCells
#print axioms negativeCells
#print axioms mutualPositive
#print axioms mutualNegative
#print axioms exactPositiveValue
#print axioms exactNegativeValue
#print axioms noCompleteTableRoot
#print axioms indexedEqual
#print axioms adaptiveEqual
#print axioms noAdaptiveRecovery
#print axioms noIndexedRecovery
#print axioms occurrenceRootDistinguishes
