import Std

set_option warningAsError true

namespace WaslFasl.PriorMinusOneModels

-- A constant-domain Kripke frame with two incompatible terminal extensions.
inductive World where
  | root | left | right

def Extends (w v : World) : Prop := w = .root ∨ w = v

theorem extends_reflexive (w : World) : Extends w w := Or.inr rfl

theorem extends_transitive {w v u : World} (first : Extends w v)
    (second : Extends v u) : Extends w u := by
  rcases first with root | same
  · exact Or.inl root
  · subst v
    exact second

def ForcedNegation (predicate : World → Prop) (w : World) : Prop :=
  ∀ v, Extends w v → ¬ predicate v

def UniversalAt {Resource : Type} (predicate : World → Resource → Prop) (w : World) : Prop :=
  ∀ r, predicate w r

def FailureAt {Resource : Type} (predicate : World → Resource → Prop) (w : World) : Prop :=
  ∃ r, ForcedNegation (fun v => predicate v r) w

def singletonTruth (w : World) (_ : Unit) : Prop := w = .left ∨ w = .right

theorem singleton_truth_persistent {w v : World} (ext : Extends w v) {p : Unit}
    (present : singletonTruth w p) : singletonTruth v p := by
  rcases ext with root | same
  · subst w
    cases present with
    | inl left => exact nomatch left
    | inr right => exact nomatch right
  · subst v
    exact present

-- ق2 1E24DB58. The root forces ¬∃r¬P(r), while it fails to force ∀r P(r).
-- Reflexivity makes the root itself eligible when evaluating an implication at the root.
theorem q2_countermodel :
    ForcedNegation (FailureAt singletonTruth) .root ∧ ¬ UniversalAt singletonTruth .root := by
  constructor
  · rintro v _ ⟨resource, negative⟩
    cases v with
    | root => exact negative .left (Or.inl rfl) (Or.inl rfl)
    | left => exact negative .left (extends_reflexive .left) (Or.inl rfl)
    | right => exact negative .right (extends_reflexive .right) (Or.inr rfl)
  · intro universal
    cases universal () with
    | inl left => exact nomatch left
    | inr right => exact nomatch right

def splitTruth (w : World) : Bool → Prop
  | false => w = .right
  | true => w = .left

theorem split_truth_persistent {w v : World} (ext : Extends w v) {r : Bool}
    (present : splitTruth w r) : splitTruth v r := by
  rcases ext with root | same
  · subst w
    cases r with
    | false => exact nomatch present
    | true => exact nomatch present
  · subst v
    exact present

-- ت5* 153B44A1 steps 1–7 and 16AF6B45. The root forces ¬∀r P(r), but fails
-- to force ∃r ¬P(r). It also fails both disjuncts of the asserted exhaustive split.
theorem t5_countermodel :
    ForcedNegation (UniversalAt splitTruth) .root ∧ ¬ FailureAt splitTruth .root := by
  constructor
  · intro v _ universal
    cases v with
    | root => exact nomatch universal true
    | left => exact nomatch universal false
    | right => exact nomatch universal true
  · rintro ⟨r, negative⟩
    cases r with
    | false => exact negative .right (Or.inl rfl) rfl
    | true => exact negative .left (Or.inl rfl) rfl

theorem t5_split_not_forced_at_root :
    ¬ (UniversalAt splitTruth .root ∨ FailureAt splitTruth .root) := by
  intro split
  cases split with
  | inl universal => exact t5_countermodel.1 .root (extends_reflexive .root) universal
  | inr failure => exact t5_countermodel.2 failure

-- ت4* 033A001B and 6322BB63. The disjunction does not identify its first disjunct.
theorem t4_disjunct_not_selected : ∃ P : Prop, (P ∨ ¬ P) ∧ ¬ P :=
  ⟨False, Or.inr id, id⟩

#print axioms singleton_truth_persistent
#print axioms split_truth_persistent
#print axioms q2_countermodel
#print axioms t5_countermodel
#print axioms t5_split_not_forced_at_root
#print axioms t4_disjunct_not_selected

end WaslFasl.PriorMinusOneModels
