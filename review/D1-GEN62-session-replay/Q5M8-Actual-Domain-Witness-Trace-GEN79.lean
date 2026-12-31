import Lean
namespace Q5M8ActualDomainWitnessTrace
abbrev Val := Nat → Prop
def Domain (V : Val) : Prop := ∀ i, ∃ m, i ≤ m ∧ V m
-- The support witness is an operative authorization condition even where
-- the output strict comparison is copied from the immediate input. The
-- observed selected grant is defined only when both conditions are present.
-- The actual domain-satisfaction witness used by the grant at n is obtained
-- only from strictly higher selected positions, not from a global direct
-- certificate that grants H independently.
def Support (n : Nat) (V : Val) : Prop :=
 ∀ i, ∃ m, n < m ∧ i ≤ m ∧ V m
def Law (V : Val) : Prop :=
 ∀ n, V (n+1) → Support n V → V n

theorem domainGivesSupport (V : Val) (hd : Domain V) (n : Nat) :
 Support n V := by
 intro i
 obtain ⟨m,hm,hmv⟩ := hd ((n+1)+i)
 exact ⟨m, Nat.lt_of_lt_of_le (Nat.lt_succ_self n)
   (Nat.le_trans (Nat.le_add_right _ _) hm),
   Nat.le_trans (Nat.le_add_left _ _) hm, hmv⟩

theorem descend (V : Val) (hd : Domain V) (hl : Law V) (n : Nat) :
 ∀ k, V (n+k) → V n := by
 intro k
 induction k with
 | zero => exact fun h => h
 | succ k ih =>
   intro hv
   exact ih (hl (n+k) hv (domainGivesSupport V hd (n+k)))

theorem anyAdmittedProfilePositive (V : Val) (hd : Domain V) (hl : Law V) :
 ∀ n, V n := by
 intro n
 obtain ⟨m,hm,hp⟩ := hd n
 obtain ⟨k,hk⟩ := Nat.le.dest hm
 exact descend V hd hl n k (Eq.mpr (congrArg V hk) hp)

def actualAcceptRank (_ : Nat) : Nat := 1
def actualRejectRank (_ : Nat) : Nat := 0
def actual (n : Nat) : Prop := actualRejectRank n < actualAcceptRank n
theorem actualRankWitness (n : Nat) : actual n := Nat.zero_lt_succ 0
def zero (_ : Nat) : Prop := False
def omitted (n : Nat) (m : Nat) : Prop := m ≠ n

theorem actualLaw : Law actual := fun _ immediate _authorizedBySupport => immediate
theorem actualDomain : Domain actual :=
 fun i => ⟨i,Nat.le_refl _,actualRankWitness i⟩
theorem allZeroPreservesLaw : Law zero := fun _ p _ => False.elim p
theorem allZeroNotAdmitted : ¬ Domain zero := by
 intro hd
 obtain ⟨m,_,h⟩ := hd 0
 exact h
theorem domainAloneNotSelectedRight (n : Nat) :
 Domain (omitted n) ∧ ¬ omitted n n := by
 refine ⟨?_,fun h => h rfl⟩
 intro i
 let m := (n+1)+i
 have hn : n < m := Nat.lt_of_lt_of_le (Nat.lt_succ_self n)
   (Nat.le_add_right _ _)
 exact ⟨m,Nat.le_add_left _ _, fun e => by
   have h := hn
   rw [e] at h
   exact Nat.lt_irrefl _ h⟩

-- Exact witness selection: every query in W_n selects a higher actual
-- normative right. Its explicit source is a V(m) input. Each selected
-- event also consumes V(n+1), and the conditional grant law.
def select (n i : Nat) : Nat := (n+1)+i
def edge (m n : Nat) : Prop := n < m
theorem selectHigher (n i : Nat) : edge (select n i) n :=
 Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_add_right _ _)
theorem actualSupportFromHigherRights (n : Nat)
 (hs : ∀ m, edge m n → actual m) : Support n actual := by
 intro i
 exact ⟨select n i, selectHigher n i, Nat.le_add_left _ _,
   hs _ (selectHigher n i)⟩
-- For every higher source m, some concrete query i uses exactly m.
theorem everyHigherSourceUsed (n m : Nat) (h : edge m n) :
 ∃ i, select n i = m := Nat.le.dest (Nat.succ_le_of_lt h)

-- Exact chosen cofinal witness source availability (the grant rule accepts
-- any adequate Support witness; the actual selected instance is fixed).
def SelectedSupport (n : Nat) (V : Val) : Prop := ∀ i, V (select n i)
theorem selectedSupportGivesSupport (n : Nat) (V : Val)
 (s : SelectedSupport n V) : Support n V := by
 intro i
 exact ⟨select n i, selectHigher n i, Nat.le_add_left _ _,s i⟩
theorem removedSelectedSourceDisablesWitness (n m : Nat) (V : Val)
 (hm : edge m n) (no : ¬ V m) : ¬ SelectedSupport n V := by
 intro s
 obtain ⟨i,he⟩ := everyHigherSourceUsed n m hm
 exact no (Eq.mp (congrArg V he) (s i))

structure ActualGrant (n : Nat) where
  immediate : actual (n+1)
  selectedWitness : SelectedSupport n actual
  domainWitness : Support n actual
  result : actual n

def actualGrant (n : Nat) : ActualGrant n :=
 let immediate : actual (n+1) := actualRankWitness (n+1)
 let selected : SelectedSupport n actual := fun i => actualRankWitness (select n i)
 let support : Support n actual := selectedSupportGivesSupport n actual selected
 ⟨immediate,selected,support,actualLaw n immediate support⟩

def root (n : Nat) : Prop := ¬ ∃ m, edge m n
theorem noRoot (n : Nat) : ¬ root n :=
 fun h => h ⟨n+1, Nat.lt_succ_self n⟩
theorem actualEdgesStrict (m n : Nat) (h : edge m n) : ¬ edge n m :=
 Nat.not_lt_of_ge (Nat.le_of_lt h)
theorem allActualDomainWitnessesTracedNoRoot :
 (∀ n i, edge (select n i) n) ∧ (∀ n, ActualGrant n) ∧
 (∀ n, ¬ root n) ∧
 (∀ V, Domain V → Law V → ∀ n, V n) ∧
 Law zero ∧ ¬ Domain zero :=
 ⟨selectHigher,actualGrant,noRoot,anyAdmittedProfilePositive,
   allZeroPreservesLaw,allZeroNotAdmitted⟩
#print axioms domainGivesSupport
#print axioms descend
#print axioms anyAdmittedProfilePositive
#print axioms domainAloneNotSelectedRight
#print axioms actualSupportFromHigherRights
#print axioms everyHigherSourceUsed
#print axioms selectedSupportGivesSupport
#print axioms removedSelectedSourceDisablesWitness
#print axioms actualGrant
#print axioms noRoot
#print axioms allActualDomainWitnessesTracedNoRoot
end Q5M8ActualDomainWitnessTrace
