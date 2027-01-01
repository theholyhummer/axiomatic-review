inductive Field | free | dependent deriving DecidableEq
abbrev Val := Bool × Bool
structure TestRecord where
  meaningA : Val → Bool
  meaningB : Val → Bool
  distinctionAt : Val
  base : Val
  observedConnection : Bool
def meaningA (v : Val) : Bool := v.1
def meaningB (v : Val) : Bool := v.2
def record (_ : Field) : TestRecord :=
  ⟨meaningA, meaningB, (true,false), (true,true), false⟩
def admissible : Field → Val → Prop
  | .free, _ => True
  | .dependent, v => meaningA v = true → meaningB v = true
def possibleSeparate (f : Field) : Prop :=
  ∃ v : Val, admissible f v ∧ (record f).meaningA v = true ∧ (record f).meaningB v = false
def depends (f : Field) : Prop :=
  ∀ v : Val, admissible f v → (record f).meaningA v = true → (record f).meaningB v = true
theorem meaningBoth (f : Field) (v : Val) :
    (record f).meaningA v = v.1 ∧ (record f).meaningB v = v.2 := ⟨rfl,rfl⟩
theorem actualDistinction (f : Field) :
    (record f).meaningA (record f).distinctionAt = true ∧
    (record f).meaningB (record f).distinctionAt = false := ⟨rfl,rfl⟩
theorem distinctLaws (f : Field) :
    (record f).meaningA ≠ (record f).meaningB := by
  intro h
  have q := congrArg (fun g : Val → Bool => g (record f).distinctionAt) h
  exact Bool.noConfusion q
theorem sameRecord : record .free = record .dependent := rfl
theorem basePositive (f : Field) :
    (record f).meaningA (record f).base = true ∧
    (record f).meaningB (record f).base = true := ⟨rfl,rfl⟩
theorem baseFree : admissible .free (record .free).base := True.intro
theorem baseDependent : admissible .dependent (record .dependent).base := fun h => h
theorem freeWitness : possibleSeparate .free := ⟨(true,false),True.intro,rfl,rfl⟩
theorem depLaw : depends .dependent := fun _ h => h
theorem lawExcludes {f : Field} (h : depends f) : ¬possibleSeparate f := by
  rintro ⟨v,hv,ha,hb⟩
  exact Bool.noConfusion (hb.symm.trans (h v hv ha))
theorem noSeparate : ¬possibleSeparate .dependent := lawExcludes depLaw
theorem noDecode (dec : TestRecord → Bool) :
    ¬(∀ f, dec (record f) = true ↔ possibleSeparate f) := by
  intro h
  have positive := (h .free).mpr freeWitness
  have negative := (h .dependent).mp (sameRecord ▸ positive)
  exact noSeparate negative
theorem freeNotDepends : ¬depends .free := fun h =>
  Bool.noConfusion (h (true,false) True.intro rfl)
theorem absentObservation (f : Field) : (record f).observedConnection = false := rfl
theorem absentDoesNotNegate :
    ¬(∀ f, (record f).observedConnection = false → ¬depends f) := fun h =>
  h .dependent (absentObservation .dependent) depLaw
theorem absentDoesNotAssert :
    ¬(∀ f, (record f).observedConnection = false → depends f) := fun h =>
  freeNotDepends (h .free (absentObservation .free))
theorem conditionalNegation {A B : Prop} (h : A → B) (hn : ¬B) : ¬A :=
  fun ha => hn (h ha)
structure Tie where
  left : Nat
  right : Nat
def tieOccurrence (t : Tie) (present : Nat → Bool) : Prop :=
  present t.left = true ∧ present t.right = true
def tied : Tie := ⟨0,1⟩
def full (_ : Nat) : Bool := true
def removed (n : Nat) : Bool := if n = 1 then false else true
theorem actualPositiveRole : tieOccurrence tied full := ⟨rfl,rfl⟩
theorem roleLost (t : Tie) (p : Nat → Bool) (h : p t.right = false) :
    ¬tieOccurrence t p := by
  intro ht
  exact Bool.noConfusion (h.symm.trans ht.2)
theorem fixedTieNotSeparable : ¬tieOccurrence tied removed :=
  roleLost tied removed rfl
def copy (v : Val) : Val := v
theorem copyPreservesMeanings (v : Val) :
    (record .dependent).meaningA (copy v) = (record .free).meaningA v ∧
    (record .dependent).meaningB (copy v) = (record .free).meaningB v := ⟨rfl,rfl⟩
theorem copyPreservesBase :
    copy (record .free).base = (record .dependent).base := rfl
theorem copyPreservesObservation :
    (record .free).observedConnection = (record .dependent).observedConnection := rfl
theorem copyNotModal :
    ¬(∀ v : Val, admissible .free v → admissible .dependent (copy v)) := by
  intro h
  exact Bool.noConfusion ((h (true,false) True.intro) rfl)
theorem modalPreservationSuffices (f g : Field) (k : Val → Val)
    (a : ∀ v, (record g).meaningA (k v) = (record f).meaningA v)
    (b : ∀ v, (record g).meaningB (k v) = (record f).meaningB v)
    (m : ∀ v, admissible f v → admissible g (k v)) :
    possibleSeparate f → possibleSeparate g := by
  rintro ⟨v,hv,ha,hb⟩
  exact ⟨k v,m v hv,(a v).trans ha,(b v).trans hb⟩
#print axioms meaningBoth
#print axioms actualDistinction
#print axioms distinctLaws
#print axioms sameRecord
#print axioms basePositive
#print axioms baseFree
#print axioms baseDependent
#print axioms freeWitness
#print axioms depLaw
#print axioms lawExcludes
#print axioms noSeparate
#print axioms noDecode
#print axioms freeNotDepends
#print axioms absentObservation
#print axioms absentDoesNotNegate
#print axioms absentDoesNotAssert
#print axioms conditionalNegation
#print axioms actualPositiveRole
#print axioms roleLost
#print axioms fixedTieNotSeparable
#print axioms copyPreservesMeanings
#print axioms copyPreservesBase
#print axioms copyPreservesObservation
#print axioms copyNotModal
#print axioms modalPreservationSuffices
