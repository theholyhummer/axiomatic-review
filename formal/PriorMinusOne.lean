import Std

set_option warningAsError true

namespace WaslFasl.PriorMinusOne

variable {Resource : Type} (domain predicate : Resource → Prop)

-- ت4* 57661B81 and ت5* 153B44A1. Domain membership keeps the original جهة.
def NecessaryIn : Prop := ∀ r, domain r → predicate r
def DecisiveFailure : Prop := ∃ r, domain r ∧ ¬ predicate r

-- ت4* 57661B81. Membership is given for the resource being instantiated.
theorem necessity_instantiates {r : Resource} (uniform : NecessaryIn domain predicate)
    (member : domain r) : predicate r :=
  uniform r member

theorem contrary_at_member_impossible {r : Resource} (uniform : NecessaryIn domain predicate)
    (member : domain r) (contrary : ¬ predicate r) : False :=
  contrary (necessity_instantiates domain predicate uniform member)

def restrictedScope (r : Bool) : Prop := r = true

-- Both predicates agree inside the same nonempty scope but differ outside it.
theorem uniform_necessity_leaves_outside_scope_open :
    ∃ positive negative : Bool → Prop,
      NecessaryIn restrictedScope positive ∧ NecessaryIn restrictedScope negative ∧
        restrictedScope true ∧ ¬ restrictedScope false ∧ positive false ∧ ¬ negative false := by
  refine ⟨fun _ => True, restrictedScope, fun _ _ => True.intro, fun _ member => member,
    rfl, ?_, True.intro, ?_⟩
  · intro outsideIsInside
    exact nomatch outsideIsInside
  · intro negativeHolds
    exact nomatch negativeHolds

-- تعريف صفر ش 5FDD36D8. A local witness gives existential introduction.
theorem witness_exists {r : Resource} (present : predicate r) : ∃ x, predicate x :=
  ⟨r, present⟩

-- ق1 054D1B88 and 7A65BE70. This is negation introduction.
theorem necessity_excludes_failure
    (necessary : NecessaryIn domain predicate) : ¬ DecisiveFailure domain predicate := by
  rintro ⟨r, member, opposite⟩
  exact opposite (necessary r member)

-- ق2 2C47CBBF and 32DA3B3B. These are the positive deductive resources
-- supplied by steps 1 and 3–7 when the proposition at each resource is arbitrary.
theorem no_failure_yields_pointwise_double_negation
    (noFailure : ¬ DecisiveFailure domain predicate) :
    ∀ r, domain r → ¬ ¬ predicate r := by
  intro r member opposite
  exact noFailure ⟨r, member, opposite⟩

theorem no_failure_iff_pointwise_double_negation :
    (¬ DecisiveFailure domain predicate) ↔ (∀ r, domain r → ¬ ¬ predicate r) := by
  constructor
  · exact no_failure_yields_pointwise_double_negation domain predicate
  · rintro pointwise ⟨r, member, opposite⟩
    exact pointwise r member opposite

-- The intended positive result is recoverable where stability has already been proved.
theorem no_failure_yields_necessity_for_stable_predicates
    (stability : ∀ r, domain r → ¬ ¬ predicate r → predicate r)
    (noFailure : ¬ DecisiveFailure domain predicate) : NecessaryIn domain predicate :=
  fun r member => stability r member
    (no_failure_yields_pointwise_double_negation domain predicate noFailure r member)

theorem decisively_failing_refutes_necessity
    (failure : DecisiveFailure domain predicate) : ¬ NecessaryIn domain predicate :=
  fun necessary => necessity_excludes_failure domain predicate necessary failure

-- For a singleton domain, the exact implication in ق2 1E24DB58 becomes DNE.
theorem q2_implies_double_negation_elimination
    (q2 : ∀ p : Unit → Prop,
      ¬ DecisiveFailure (fun _ => True) p → NecessaryIn (fun _ => True) p)
    (P : Prop) (doubleNegation : ¬ ¬ P) : P := by
  apply q2 (fun _ => P) _ () True.intro
  rintro ⟨_, _, opposite⟩
  exact doubleNegation opposite

-- This equivalence is proved conditionally without adopting either rule.
theorem universal_dne_iff_excluded_middle :
    (∀ P : Prop, ¬ ¬ P → P) ↔ (∀ P : Prop, P ∨ ¬ P) := by
  constructor
  · intro dne P
    apply dne
    intro impossible
    have opposite : ¬ P := fun positive => impossible (Or.inl positive)
    exact impossible (Or.inr opposite)
  · intro em P doubleNegation
    cases em P with
    | inl positive => exact positive
    | inr opposite => exact False.elim (doubleNegation opposite)

namespace T3

-- This syntax records the expressly represented operations in القضية صفر 7
-- 41F03316 and ت3* 48EF22CC. It is an isolated fragment of the manuscript.
inductive Formula where
  | atom : Nat → Formula
  | neg : Formula → Formula
  | bottom : Formula

inductive Derivation : List Formula → Formula → Type where
  | premise {Γ : List Formula} {P : Formula} : P ∈ Γ → Derivation Γ P
  | weaken {Γ : List Formula} {P Q : Formula} : Derivation Γ P → Derivation (Q :: Γ) P
  | contradiction {Γ : List Formula} {P : Formula} :
      Derivation Γ P → Derivation Γ (.neg P) → Derivation Γ .bottom
  | t3 {Γ : List Formula} {P : Formula} :
      Derivation Γ P → Derivation (.neg P :: Γ) .bottom → Derivation Γ P

def Meaning (atoms : Nat → Prop) : Formula → Prop
  | .atom index => atoms index
  | .neg formula => ¬ Meaning atoms formula
  | .bottom => False

theorem derivation_sound (atoms : Nat → Prop) {Γ : List Formula} {P : Formula}
    (proof : Derivation Γ P) (truth : ∀ Q ∈ Γ, Meaning atoms Q) : Meaning atoms P := by
  induction proof with
  | premise member => exact truth _ member
  | weaken _ previous => exact previous (fun Q member => truth Q (List.mem_cons_of_mem _ member))
  | contradiction _ _ positive opposite => exact opposite truth (positive truth)
  | t3 _ _ positive _ => exact positive truth

def extended_contradiction {Γ : List Formula} {P : Formula} (original : Derivation Γ P) :
    Derivation (.neg P :: Γ) .bottom :=
  .contradiction (.weaken original) (.premise List.mem_cons_self)

-- قبلي -1 003577AF and 541D4BDF. The result has the same Γ and P by type.
-- Its last constructor is the actual weak t3 of 48EF22CC and 0BFD15C7.
def preservation_transform {Γ : List Formula} {P : Formula} (original : Derivation Γ P) :
    Derivation Γ P :=
  .t3 original (extended_contradiction original)

theorem transform_ends_in_t3 {Γ : List Formula} {P : Formula} (original : Derivation Γ P) :
    preservation_transform original = .t3 original (extended_contradiction original) :=
  rfl

-- A proof tree with t3 cannot yield any new derivable formula in this fragment.
inductive PlainDerivation : List Formula → Formula → Type where
  | premise {Γ : List Formula} {P : Formula} : P ∈ Γ → PlainDerivation Γ P
  | weaken {Γ : List Formula} {P Q : Formula} :
      PlainDerivation Γ P → PlainDerivation (Q :: Γ) P
  | contradiction {Γ : List Formula} {P : Formula} :
      PlainDerivation Γ P → PlainDerivation Γ (.neg P) → PlainDerivation Γ .bottom

def erase_t3 {Γ : List Formula} {P : Formula} : Derivation Γ P → PlainDerivation Γ P
  | .premise member => .premise member
  | .weaken proof => .weaken (erase_t3 proof)
  | .contradiction positive opposite => .contradiction (erase_t3 positive) (erase_t3 opposite)
  | .t3 positive _ => erase_t3 positive

end T3

#print axioms witness_exists
#print axioms necessity_instantiates
#print axioms contrary_at_member_impossible
#print axioms uniform_necessity_leaves_outside_scope_open
#print axioms necessity_excludes_failure
#print axioms no_failure_iff_pointwise_double_negation
#print axioms no_failure_yields_necessity_for_stable_predicates
#print axioms q2_implies_double_negation_elimination
#print axioms universal_dne_iff_excluded_middle
#print axioms T3.derivation_sound
#print axioms T3.transform_ends_in_t3
#print axioms T3.erase_t3

end WaslFasl.PriorMinusOne
