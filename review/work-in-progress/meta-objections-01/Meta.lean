-- Formal checks only for the inference patterns, not a proof of all metaphysics.
-- No axioms, no classical choice, no proof about authorship of Arabic text.
namespace Meta
theorem syntaxLocal (F D : Prop) (criterion : F ↔ D) (good : ¬ F) : ¬ D :=
  fun d => good (criterion.mpr d)
theorem universalExcludedByWitness {A : Type} (S : A → Prop) (a : A) (h : S a) :
    ¬ (∀ x, ¬ S x) := fun n => n a h
theorem scopeOfConvention :
    ∃ (acceptA acceptB : Bool → Prop) (p : Bool), ¬ acceptA p ∧ acceptB p := by
  exact ⟨fun p => p = false, fun _ => True, true, by decide, True.intro⟩
theorem noInferenceFromLocalToUniversal :
    ¬ (∀ (acceptA acceptB : Bool → Prop) (p : Bool), ¬ acceptA p → ¬ acceptB p) := by
  intro h
  exact h (fun _ => False) (fun _ => True) true (fun x => x) True.intro
theorem noConceptInstanceEnforcement {A : Type} (concept inst : A → Prop)
    (x : A) (hc : concept x) (hi : ¬ inst x) : ¬ (∀ x, concept x → inst x) :=
  fun h => hi (h x hc)
theorem negativeNoPositiveInstance {A : Type} (p : A → Prop) (x : A)
    (hn : ∀ y, ¬ p y) : ¬ p x ∧ ¬ (∃ y, p y) :=
  ⟨hn x, fun ⟨y, hp⟩ => hn y hp⟩
theorem sameReportDifferentTruth :
    ∃ (report : Bool → Bool) (truth : Bool → Bool) (a b : Bool),
      report a = report b ∧ truth a ≠ truth b :=
  ⟨fun _ => true, id, true, false, rfl, by decide⟩
theorem noReportEntailment :
    ¬ (∀ (r t : Bool → Bool) (a b : Bool), r a = r b → t a = t b) := by
  intro h
  have e := h (fun _ => true) id true false rfl
  contradiction
theorem suspensionNotAssent (suspend assent : Prop) (definition : suspend → ¬ assent) :
    suspend → ¬ assent := definition
-- Non-explosion is witnessed in a consequence system; this alone makes no
-- assertion about conjunctions in the domain the object language describes.
inductive V where | yes | no | both deriving DecidableEq
def des : V → Bool | .yes => true | .both => true | .no => false
def neg : V → V | .yes => .no | .no => .yes | .both => .both
theorem LPnonExplosion :
    ∃ p q : V, des p = true ∧ des (neg p) = true ∧ des q = false :=
  ⟨.both,.no,rfl,rfl,rfl⟩
theorem independenceNonExplosion : 
    (∃ p q : V, des p = true ∧ des (neg p) = true ∧ des q = false)
    ∧ (∀ p : Bool, ¬ (p = true ∧ p = false)) := by
  constructor
  · exact LPnonExplosion
  · intro p h; exact Bool.noConfusion (h.1.symm.trans h.2)
#print axioms syntaxLocal
#print axioms universalExcludedByWitness
#print axioms scopeOfConvention
#print axioms noInferenceFromLocalToUniversal
#print axioms noConceptInstanceEnforcement
#print axioms negativeNoPositiveInstance
#print axioms noReportEntailment
#print axioms suspensionNotAssent
#print axioms LPnonExplosion
#print axioms independenceNonExplosion
-- Independent observation propositions a,b and sentence s.
def J (s a b : Bool) := (s && a) || ((!s) && b)
theorem directWitness (s a b : Bool) (h : J s a b = true) (hn : a = false) : b = true := by
  cases s <;> cases a <;> cases b <;> first | rfl | contradiction
theorem directNonEntailment :
    ∃ (a b : Bool), a = false ∧ b = false := ⟨false,false,rfl,rfl⟩
theorem indirectWitness (s a b : Bool) (h : J s a b = true) (hs : s = true) : a = true := by
  cases s <;> cases a <;> cases b <;> first | rfl | contradiction
theorem indirectNonEntailment :
    ∃ s a b : Bool, J s a b = true ∧ a = false := ⟨false,false,true,rfl,rfl⟩
#print axioms directWitness
#print axioms directNonEntailment
#print axioms indirectWitness
#print axioms indirectNonEntailment
end Meta
