namespace W11Audit
def noBound {F : Type} (accept : F → Prop) : Prop := ¬ ∃ f, ¬ accept f
theorem universal_noBound {F : Type} (accept : F → Prop) (h : ∀ f, accept f) :
    noBound accept := by
  rintro ⟨f, hf⟩
  exact hf (h f)
theorem noBound_doubleNeg {F : Type} (accept : F → Prop) (h : noBound accept) :
    ∀ f, ¬ ¬ accept f := by
  intro f hf
  exact h ⟨f,hf⟩
theorem noBound_of_decidable {F : Type} (accept : F → Prop) [DecidablePred accept]
    (h : noBound accept) : ∀ f, accept f := by
  intro f
  by_cases hf : accept f
  · exact hf
  · exact False.elim (h ⟨f,hf⟩)
def possibleAct (world form : Nat) : Prop := world = form
def capacity (form : Nat) : Prop := ∃ world, possibleAct world form
theorem allCapacity : ∀ form, capacity form := by
  intro f
  exact ⟨f,rfl⟩
theorem oneActualPerWorld : ∀ w f g, possibleAct w f → possibleAct w g → f = g := by
  intro w f g a b
  exact a.symm.trans b
theorem unboundedCapacity_not_allActual : (∀ f, capacity f) ∧ noBound capacity ∧
  (∀ w, ¬ ∀ f, possibleAct w f) := by
  refine ⟨allCapacity, universal_noBound capacity allCapacity, ?_⟩
  intro w hall
  have a : w = w+1 := hall (w+1)
  exact (Nat.ne_of_lt (Nat.lt_succ_self w)) a
-- One root per form, distinct roots across forms.
def rootFor (f bearer : Nat) : Prop := f = bearer
theorem allHaveFirst : ∀ f, ∃ b, rootFor f b ∧ ∀ c, rootFor f c → c = b := by
  intro f
  exact ⟨f, rfl, fun c hc => hc.symm⟩
theorem firstPerForm_noUniversal : (∀ f, ∃ b, rootFor f b) ∧
    ¬ ∃ b, ∀ f, rootFor f b := by
  refine ⟨fun f => ⟨f,rfl⟩, ?_⟩
  rintro ⟨b,h⟩
  have a : 0 = b := h 0
  have c : 1 = b := h 1
  exact Nat.zero_ne_one (a.trans c.symm)
end W11Audit
#print axioms W11Audit.universal_noBound
#print axioms W11Audit.noBound_doubleNeg
#print axioms W11Audit.noBound_of_decidable
#print axioms W11Audit.allCapacity
#print axioms W11Audit.oneActualPerWorld
#print axioms W11Audit.unboundedCapacity_not_allActual
#print axioms W11Audit.allHaveFirst
#print axioms W11Audit.firstPerForm_noUniversal
