import Lean
namespace W12Individuation
def accepts (_ : Bool) (_ : Fin 3) : Bool := true
def first (_ : Bool) : Bool := true
def qual (_ : Bool) (_ : Fin 4) : Bool := true
theorem twoCandidates : first false = true ∧ first true = true ∧ false ≠ true ∧ (∀ f, accepts false f = accepts true f) ∧ (∀ q, qual false q = qual true q) := by
  refine ⟨rfl,rfl,by decide,?_,?_⟩
  · intro f; rfl
  · intro q; rfl
theorem identityGround (x y : Bool) : (x ≠ y) → ∃ P : Bool → Prop, P x ∧ ¬ P y := by
  intro h
  refine ⟨fun z => z=x,rfl,?_⟩
  intro e
  exact h e.symm
theorem noQualitativeGround : ¬ (∃ q, qual false q ≠ qual true q) := by
  intro h
  obtain ⟨q,hq⟩ := h
  exact hq rfl
theorem roleIndividuationMissing : ¬ ((∀ f, accepts false f = accepts true f) → false = true) := by
  intro h
  have e := h (by intro f; rfl)
  cases e
theorem subjectExtensionalityWouldClose (U : Type) (First : U → Prop) (A : U → Fin 3 → Prop)
  (hUniversal : ∀ x, First x → ∀ f, A x f)
  (hExh : ∀ x y, First x → First y → (∀ f, A x f ↔ A y f) → x=y) :
  ∀ x y, First x → First y → x=y := by
  intro x y hx hy
  apply hExh x y hx hy
  intro f
  exact ⟨fun _ => hUniversal y hy f, fun _ => hUniversal x hx f⟩
def perStage (s x : Bool) : Prop := s=x
theorem existencePerStage : ∀ s, ∃ x, perStage s x := by intro s; exact ⟨s,rfl⟩
theorem uniquePerStage : ∀ s x y, perStage s x → perStage s y → x=y := by
  intro s x y hx hy
  exact hx.symm.trans hy
theorem noPersistentBearer : ¬ ∃ x, ∀ s, perStage s x := by
  intro h; obtain ⟨x,hx⟩ := h
  have a : false=x := hx false
  have b : true=x := hx true
  have c := a.trans b.symm
  cases c
end W12Individuation
#print axioms W12Individuation.twoCandidates
#print axioms W12Individuation.identityGround
#print axioms W12Individuation.noQualitativeGround
#print axioms W12Individuation.roleIndividuationMissing
#print axioms W12Individuation.subjectExtensionalityWouldClose
#print axioms W12Individuation.existencePerStage
#print axioms W12Individuation.uniquePerStage
#print axioms W12Individuation.noPersistentBearer
