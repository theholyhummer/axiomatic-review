import Std

set_option warningAsError true

namespace WaslFasl.AnnexEleven

-- إلزام 11 04F7767A treats W as a nullary propositional symbol. Option.none
-- is reserved for W. Existing symbols are represented by Option.some.
inductive Formula (Atom : Type) where
  | atom : Option Atom → Formula Atom
  | bottom : Formula Atom
  | conj : Formula Atom → Formula Atom → Formula Atom
  | disj : Formula Atom → Formula Atom → Formula Atom
  | implies : Formula Atom → Formula Atom → Formula Atom

variable {Atom : Type}

def revelation : Formula Atom := .atom none

def Eval (valuation : Option Atom → Prop) : Formula Atom → Prop
  | .atom atom => valuation atom
  | .bottom => False
  | .conj P Q => Eval valuation P ∧ Eval valuation Q
  | .disj P Q => Eval valuation P ∨ Eval valuation Q
  | .implies P Q => Eval valuation P → Eval valuation Q

def WFree : Formula Atom → Prop
  | .atom none => False
  | .atom (some _) => True
  | .bottom => True
  | .conj P Q | .disj P Q | .implies P Q => WFree P ∧ WFree Q

def expansion (original : Atom → Prop) (WValue : Prop) : Option Atom → Prop
  | none => WValue
  | some atom => original atom

-- 1978157D through 1B066736 and 2396941A through 03E40F36. A W-free
-- formula has invariant truth under changing only W's interpretation.
theorem eval_stable_on_w_free (original : Atom → Prop) (first second : Prop)
    (formula : Formula Atom) (free : WFree formula) :
    Eval (expansion original first) formula ↔ Eval (expansion original second) formula := by
  induction formula with
  | atom symbol =>
    cases symbol with
    | none => exact False.elim free
    | some _ => exact Iff.rfl
  | bottom => exact Iff.rfl
  | conj _ _ left right =>
    exact ⟨fun evidence => ⟨(left free.1).mp evidence.1, (right free.2).mp evidence.2⟩,
      fun evidence => ⟨(left free.1).mpr evidence.1, (right free.2).mpr evidence.2⟩⟩
  | disj _ _ left right =>
    exact ⟨Or.imp (left free.1).mp (right free.2).mp,
      Or.imp (left free.1).mpr (right free.2).mpr⟩
  | implies _ _ left right =>
    exact ⟨fun implication evidence => (right free.2).mp (implication ((left free.1).mpr evidence)),
      fun implication evidence => (right free.2).mpr (implication ((left free.1).mp evidence))⟩

abbrev Theory (Atom : Type) := Formula Atom → Prop

def Models (valuation : Option Atom → Prop) (Γ : Theory Atom) : Prop :=
  ∀ formula, Γ formula → Eval valuation formula

def Entails (Γ : Theory Atom) (formula : Formula Atom) : Prop :=
  ∀ valuation, Models valuation Γ → Eval valuation formula

theorem two_expansions {Γ : Theory Atom} (original : Atom → Prop) (initial : Prop)
    (satisfies : Models (expansion original initial) Γ) (free : ∀ formula, Γ formula → WFree formula) :
    Models (expansion original True) Γ ∧ Models (expansion original False) Γ :=
  ⟨fun formula member => (eval_stable_on_w_free original initial True formula (free formula member)).mp
      (satisfies formula member),
    fun formula member => (eval_stable_on_w_free original initial False formula (free formula member)).mp
      (satisfies formula member)⟩

theorem fresh_atom_not_entailed {Γ : Theory Atom} (original : Atom → Prop) (initial : Prop)
    (satisfies : Models (expansion original initial) Γ) (free : ∀ formula, Γ formula → WFree formula) :
    ¬ Entails Γ revelation :=
  fun entails => entails (expansion original False) (two_expansions original initial satisfies free).2

def Adjunction (Γ : Theory Atom) (extra : Formula Atom) : Theory Atom :=
  fun formula => formula = extra ∨ Γ formula

-- Implication introduction and elimination suffice for single cut. The
-- calculus additionally supplies the propositional connectives used above.
inductive Proves : Theory Atom → Formula Atom → Prop where
  | premise {Γ : Theory Atom} {P : Formula Atom} : Γ P → Proves Γ P
  | falsum {Γ : Theory Atom} {P : Formula Atom} : Proves Γ .bottom → Proves Γ P
  | conj_intro {Γ : Theory Atom} {P Q : Formula Atom} : Proves Γ P → Proves Γ Q → Proves Γ (.conj P Q)
  | conj_left {Γ : Theory Atom} {P Q : Formula Atom} : Proves Γ (.conj P Q) → Proves Γ P
  | conj_right {Γ : Theory Atom} {P Q : Formula Atom} : Proves Γ (.conj P Q) → Proves Γ Q
  | disj_left {Γ : Theory Atom} {P Q : Formula Atom} : Proves Γ P → Proves Γ (.disj P Q)
  | disj_right {Γ : Theory Atom} {P Q : Formula Atom} : Proves Γ Q → Proves Γ (.disj P Q)
  | disj_cases {Γ : Theory Atom} {P Q R : Formula Atom} : Proves Γ (.disj P Q) →
      Proves (Adjunction Γ P) R → Proves (Adjunction Γ Q) R → Proves Γ R
  | implies_intro {Γ : Theory Atom} {P Q : Formula Atom} :
      Proves (Adjunction Γ P) Q → Proves Γ (.implies P Q)
  | implies_elim {Γ : Theory Atom} {P Q : Formula Atom} :
      Proves Γ (.implies P Q) → Proves Γ P → Proves Γ Q

theorem extend_model {Γ : Theory Atom} {P : Formula Atom} {valuation : Option Atom → Prop}
    (model : Models valuation Γ) (extra : Eval valuation P) : Models valuation (Adjunction Γ P) := by
  intro formula present
  cases present with
  | inl same => exact same ▸ extra
  | inr original => exact model formula original

theorem sound {Γ : Theory Atom} {P : Formula Atom} (proof : Proves Γ P) : Entails Γ P := by
  intro valuation model
  induction proof with
  | premise premise => exact model _ premise
  | falsum _ impossible => exact False.elim (impossible model)
  | conj_intro _ _ left right => exact ⟨left model, right model⟩
  | conj_left _ pair => exact (pair model).1
  | conj_right _ pair => exact (pair model).2
  | disj_left _ present => exact Or.inl (present model)
  | disj_right _ present => exact Or.inr (present model)
  | disj_cases _ _ _ alternative left right =>
    exact Or.elim (alternative model) (fun lp => left (extend_model model lp))
      (fun rp => right (extend_model model rp))
  | implies_intro _ implication =>
    exact fun input => implication (extend_model model input)
  | implies_elim _ _ implication input => exact implication model (input model)

-- 25443BD6 to 250E39F6. Semantic countermodels exclude derivation by
-- soundness, whose direction is derivability to entailment.
theorem countermodel_excludes_derivation {Γ : Theory Atom} {P : Formula Atom}
    (valuation : Option Atom → Prop) (model : Models valuation Γ) (denies : ¬ Eval valuation P) :
    ¬ Proves Γ P :=
  fun proof => denies (sound proof valuation model)

theorem fresh_atom_not_derivable {Γ : Theory Atom} (original : Atom → Prop) (initial : Prop)
    (satisfies : Models (expansion original initial) Γ) (free : ∀ formula, Γ formula → WFree formula) :
    ¬ Proves Γ revelation :=
  fun proof => fresh_atom_not_entailed original initial satisfies free (sound proof)

theorem cut {Γ : Theory Atom} {C W : Formula Atom} (bridge : Proves Γ C)
    (usesBridge : Proves (Adjunction Γ C) W) : Proves Γ W :=
  .implies_elim (.implies_intro usesBridge) bridge

-- 1DA0AF00 3866432E 462C0DAF 2315C17A 14AC2310. The relevant premise is
-- that the bridge suffices with Γ to derive W. Occurrence of the symbol alone is insufficient.
theorem productive_bridge_not_derivable {Γ : Theory Atom} {C W : Formula Atom}
    (notW : ¬ Proves Γ W) (usesBridge : Proves (Adjunction Γ C) W) : ¬ Proves Γ C :=
  fun proof => notW (cut proof usesBridge)

theorem productive_bridge_refuted_in_w_countermodel {Γ : Theory Atom} {C W : Formula Atom}
    (valuation : Option Atom → Prop) (model : Models valuation Γ) (deniesW : ¬ Eval valuation W)
    (usesBridge : Proves (Adjunction Γ C) W) : ¬ Eval valuation C :=
  fun present => deniesW (sound usesBridge valuation (extend_model model present))

theorem w_occurrence_compatible_with_derivability (Γ : Theory Atom) :
    Proves Γ (.implies revelation revelation) ∧ ¬ WFree (.implies (revelation : Formula Atom) revelation) :=
  ⟨.implies_intro (.premise (Or.inl rfl)), fun free => free.1⟩

def TheoryUnion (Γ additional : Theory Atom) : Theory Atom :=
  fun formula => Γ formula ∨ additional formula

-- اعتراض 3 36141490. Joint production justifies the collective claim, with
-- no requirement that a particular addition already suffice in isolation.
theorem jointly_productive_additions_not_all_derivable {Γ additional : Theory Atom} {W : Formula Atom}
    (valuation : Option Atom → Prop) (model : Models valuation Γ) (deniesW : ¬ Eval valuation W)
    (usesAdditions : Proves (TheoryUnion Γ additional) W) : ¬ (∀ C, additional C → Proves Γ C) := by
  intro allAvailable
  apply deniesW
  apply sound usesAdditions valuation
  intro formula member
  cases member with
  | inl original => exact model formula original
  | inr added => exact sound (allAvailable formula added) valuation model

-- المبرهنة 3 269EAD3C. The augmented context itself must admit the model.
theorem add_w_free_norm {Γ : Theory Atom} {N : Formula Atom} (original : Atom → Prop)
    (initial : Prop) (satisfies : Models (expansion original initial) (Adjunction Γ N))
    (freeΓ : ∀ formula, Γ formula → WFree formula) (freeN : WFree N) :
    ¬ Proves (Adjunction Γ N) revelation := by
  apply fresh_atom_not_derivable original initial satisfies
  intro formula member
  cases member with
  | inl equal => exact equal ▸ freeN
  | inr original => exact freeΓ formula original

-- 5E8D33AE. The existence of an instance differs from its fixed designation.
theorem existential_does_not_identify_designated_report :
    ∃ claim : Bool → Prop, (∃ report, claim report) ∧ ¬ claim false :=
  ⟨fun report => report = true, ⟨true, rfl⟩, fun impossible => nomatch impossible⟩

#print axioms eval_stable_on_w_free
#print axioms two_expansions
#print axioms sound
#print axioms countermodel_excludes_derivation
#print axioms fresh_atom_not_derivable
#print axioms cut
#print axioms productive_bridge_not_derivable
#print axioms productive_bridge_refuted_in_w_countermodel
#print axioms w_occurrence_compatible_with_derivability
#print axioms jointly_productive_additions_not_all_derivable
#print axioms add_w_free_norm
#print axioms existential_does_not_identify_designated_report

end WaslFasl.AnnexEleven
