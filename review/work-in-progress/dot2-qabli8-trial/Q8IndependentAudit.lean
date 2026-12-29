import Init
set_option linter.unusedVariables false
namespace Q8IndependentAudit

-- The distinction is about the specific matter of the predication, not about
-- its spelling, nor the whole language's synonymy relation.
def Analytic {W : Type} (m q : W → Prop) : Prop := ∀ w, m w → q w

def SyntheticWitness {W : Type} (m s q : W → Prop) : Prop :=
  (∃ w, m w ∧ ¬ q w) ∧ (∀ w, m w → s w → q w) ∧
  (∃ w, m w ∧ s w)

theorem analyticExcludesSynthesis {W : Type} {m s q : W → Prop}
    (a : Analytic m q) (b : SyntheticWitness m s q) : False := by
  obtain ⟨⟨w, hm, hn⟩, _, _⟩ := b
  exact hn (a w hm)

theorem synthesisHasActualWarrant {W : Type} {m s q : W → Prop}
    (b : SyntheticWitness m s q) : ∃ w, m w ∧ s w ∧ q w := by
  obtain ⟨_, h, ⟨w, hm, hs⟩⟩ := b
  exact ⟨w, hm, hs, h w hm hs⟩

-- A posteriori/ a priori classify actual active warrant sources. Exclusive
-- for ANY type of source; exhaustive constructively for an explicitly enumerated
-- finite trace with settled source classification. Do not infer universal
-- exhaustiveness from the finite diagnostic alone.
def Apriori {S : Type} (active empirical : S → Prop) : Prop :=
  ∀ s, active s → ¬ empirical s

def Aposteriori {S : Type} (active empirical : S → Prop) : Prop :=
  ∃ s, active s ∧ empirical s

theorem warrantExclusivity {S : Type} {active empirical : S → Prop}
    (a : Apriori active empirical) (b : Aposteriori active empirical) : False := by
  obtain ⟨s, ha, he⟩ := b
  exact a s ha he

theorem sourceTracePartition (sources : List Bool) :
    (∀ b, b ∈ sources → b = false) ∨ (true ∈ sources) := by
  induction sources with
  | nil => exact Or.inl (by intro b h; cases h)
  | cons b tail ih =>
    cases b with
    | true => exact Or.inr (List.Mem.head _)
    | false =>
      cases ih with
      | inl h =>
        exact Or.inl (by intro a ha; cases ha with
          | head => rfl
          | tail _ ht => exact h a ht)
      | inr h => exact Or.inr (List.Mem.tail _ h)

-- Mere difference of two axes does NOT entail realization of all four
-- intersections. Both classifications can be meaningful and nonempty even
-- when they are perfectly correlated on the domain selected.
theorem differentAxesDoNotGuaranteeCrossCells :
    (∃ w : Bool, w = true) ∧ (∃ w : Bool, w = false) ∧
    ¬ (∃ w : Bool, w = true ∧ w = false) := by
  exact ⟨⟨true,rfl⟩, ⟨false,rfl⟩, by
    intro h; obtain ⟨w, ht, hf⟩ := h; rw [ht] at hf; cases hf⟩

-- Actual bindingness versus intent to bind: the antecedent of the book's
-- Qabli5 M8 source result concerns an actual right, not mere intent.
theorem intentDoesNotEstablishActualRight :
    ∃ (intent actual : Bool), intent = true ∧ actual = false :=
  ⟨true,false,rfl,rfl⟩

theorem bindingReviewGround (Right Ground : Prop) (source : Right → Ground)
    (r : Right) : Ground := source r

#print axioms analyticExcludesSynthesis
#print axioms synthesisHasActualWarrant
#print axioms warrantExclusivity
#print axioms sourceTracePartition
#print axioms differentAxesDoNotGuaranteeCrossCells
#print axioms intentDoesNotEstablishActualRight
#print axioms bindingReviewGround
end Q8IndependentAudit
