namespace W19
universe u v
variable {Q : Type u} {F : Type v}
def HasAppearance (S : Q → F → Prop) (A : F → Prop) (q : Q) : Prop :=
 ∃ f, S q f ∧ A f
theorem appearance_from_terms (C : Q → Prop) (S : Q → F → Prop) (A : F → Prop)
 (hS : ∀ q, C q → ∃ f, S q f) (hA : ∀ q f, S q f → A f) :
 ∀ q, C q → HasAppearance S A q := by
 intro q hq
 obtain ⟨f, hf⟩ := hS q hq
 exact ⟨f, hf, hA q f hf⟩
theorem durable_root (C : Nat → Q → Prop) (S : Nat → Q → F → Prop)
 (A : F → Prop) (hS : ∀ r q, C r q → ∃ f, S r q f)
 (hA : ∀ r q f, S r q f → A f) :
 ∀ r q, C r q → HasAppearance (S r) A q := by
 intro r q hq
 obtain ⟨f, hf⟩ := hS r q hq
 exact ⟨f,hf,hA r q f hf⟩
theorem distinct_terms (S : Nat → Q → F → Prop) (q : Q) (f : F)
 (h0 : S 0 q f) (h1 : ¬ S 1 q f)
 (hroot : ∃ g, S 1 q g) :
 ∃ g, S 1 q g ∧ g ≠ f := by
 obtain ⟨g,hg⟩ := hroot
 refine ⟨g,hg,?_⟩
 intro he
 subst g
 exact h1 hg
theorem bridge_is_required : ∃ (S : Unit → Unit → Prop) (A : Unit → Prop),
 (∀ q, ∃ f, S q f) ∧ ¬ (∀ q, HasAppearance S A q) := by
 refine ⟨fun _ _ => True,fun _ => False,?_,?_⟩
 · intro q
   exact ⟨(), True.intro⟩
 · intro h
   obtain ⟨f,hs,ha⟩ := h ()
   exact ha
theorem existential_durability_not_actual_performance :
 ∃ (S : Nat → Unit → Unit → Prop) (Actual : Nat → Unit → Prop),
 (∀ r q, ∃ f, S r q f) ∧ (∀ r f, ¬ Actual r f) := by
 refine ⟨fun _ _ _ => True, fun _ _ => False, ?_, ?_⟩
 · intro r q; exact ⟨(), True.intro⟩
 · intro r f h; exact h
#print axioms appearance_from_terms
#print axioms durable_root
#print axioms distinct_terms
#print axioms bridge_is_required
#print axioms existential_durability_not_actual_performance
end W19

/- Actual Lean 4.19 --stdin --trust=0 exit 0. All five kernels have no axioms. The countermodels are abstract structures, not claims of metaphysical admissibility. The semantic attribution of A to every term remains a text-specific proof obligation, not a result of Lean. -/
