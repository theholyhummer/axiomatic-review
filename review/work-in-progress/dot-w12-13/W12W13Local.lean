-- Local logical skeletons, not a formalization of prime matter in the world.
-- No axioms; physical/metaphysical premises are not asserted.
namespace W12W13
-- W12 7B7113E2, 016C8F56, 3CC37710: a strict relation cannot be mutual if transitive and irreflexive.
theorem strictNoMutual {α : Type} {r : α → α → Prop}
    (trans : ∀ {a b c}, r a b → r b c → r a c)
    (irrefl : ∀ a, ¬ r a a) {a b : α}
    (ab : r a b) (ba : r b a) : False :=
  irrefl a (trans ab ba)
-- W12 31BB69B8, W13 11B5FEF9: shared unary predicate does not identify its bearers.
theorem sharedPredicateCounterexample :
    ∃ (P : Bool → Prop) (a b : Bool), P a ∧ P b ∧ a ≠ b :=
  ⟨fun _ => True, false, true, True.intro, True.intro, by decide⟩
-- W12 226E07AE: contradictory property ascribed to two subjects precludes identity.
theorem oppositePropertyDistinguishes {α : Type} (P : α → Prop)
    {a b : α} (ha : P a) (hb : ¬ P b) : a ≠ b := by
  intro h
  subst b
  exact hb ha
-- W13: every rank has one bearer; bearer is not identical across all ranks.
def bearer (r a : Bool) := a = r
theorem perRankUnique (r : Bool) :
    ∃ a, bearer r a ∧ ∀ b, bearer r b → b = a :=
  ⟨r, rfl, fun _ h => h⟩
theorem noUniformBearer : ¬ ∃ a, ∀ r, bearer r a := by
  intro h
  obtain ⟨a, h⟩ := h
  have hf : a = false := h false
  have ht : a = true := h true
  have bad : false = true := hf.symm.trans ht
  cases bad
-- W13 proof skeleton: trans-rank uniqueness gives global identity, conditional on both real premises.
theorem uniformFromGlobalUniqueness {R A : Type} (P : R → A → Prop)
    (r0 : R) (a0 : A) (h0 : P r0 a0)
    (hex : ∀ r, ∃ a, P r a)
    (hu : ∀ r s a b, P r a → P s b → a = b) :
    ∀ r, P r a0 := by
  intro r
  obtain ⟨a, ha⟩ := hex r
  have e := hu r r0 a a0 ha h0
  simpa only [e] using ha
-- W12 exact division of affirmative/negative with a decidable predicate.
theorem dichotomy {p : Prop} [Decidable p] : (p ∨ ¬ p) ∧ ¬ (p ∧ ¬ p) :=
  ⟨if h : p then Or.inl h else Or.inr h, fun h => h.2 h.1⟩
-- W12 5368C951 etc.: contradictory denial of the defined proposition.
theorem contradictionFromEquivalent {p q : Prop} (hpq : p ↔ q) (hp : p) (hn : ¬ q) : False :=
  hn (hpq.mp hp)
-- W13 3E328B5A: two valuations agreeing on mediation and differing in efficient causation.
def med (_b : Bool) : Prop := True
def efficient (b : Bool) : Prop := b = true
theorem mediationNotEfficient : ∃ a b, med a ∧ med b ∧ efficient a ∧ ¬ efficient b :=
  ⟨true,false,True.intro,True.intro,rfl,by intro h; cases h⟩
-- W12 atomism: sum of two zero lengths zero, yet point positions can differ.
theorem zeroLengthsDistinctPositions : (0 : Nat) + 0 = 0 ∧ (0 : Nat) ≠ 1 := by decide
-- W12 potential division: each finite number can be enlarged.
theorem finiteCanIncrease (n : Nat) : ∃ m, n < m := ⟨n+1,Nat.lt_succ_self n⟩
#print axioms strictNoMutual
#print axioms sharedPredicateCounterexample
#print axioms oppositePropertyDistinguishes
#print axioms perRankUnique
#print axioms noUniformBearer
#print axioms uniformFromGlobalUniqueness
#print axioms dichotomy
#print axioms contradictionFromEquivalent
#print axioms mediationNotEfficient
#print axioms zeroLengthsDistinctPositions
#print axioms finiteCanIncrease
end W12W13
