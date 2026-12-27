-- Relation of an appearance-law versus the efficient production of an occurrence.
-- No premise says that its recipient has causal sufficiency by itself.
namespace LawBearerScope
structure AppearanceLaw (R A V : Type) where
  recipient : R
  condition : A → Prop
  manner : A → V
  appears : R → A → V → Prop
  entailsManner : ∀ a, condition a → appears recipient a (manner a)

def bears {R A V : Type} (r : R) (k : AppearanceLaw R A V) : Prop :=
  ∀ a, k.condition a → k.appears r a (k.manner a)

theorem allLawsHaveBearer {R A V : Type} (k : AppearanceLaw R A V) :
    bears k.recipient k := by exact k.entailsManner

theorem noLawWithoutRelation {R A V : Type} (k : AppearanceLaw R A V) (a : A)
    (h : k.condition a) : ∃ r, k.appears r a (k.manner a) := by
  exact ⟨k.recipient, k.entailsManner a h⟩

-- Q31/17: an actual observation and a necessary condition do not prove the converse.
def Cond (_ : Bool) : Prop := True
def Appears (a : Bool) : Prop := a = true
theorem oneOccurrenceAndNecessaryCondition : Appears true ∧ ∀ a, Appears a → Cond a := by
  exact ⟨rfl, fun _ _ => trivial⟩
theorem notSufficient : ¬ (∀ a, Cond a → Appears a) := by
  intro h
  have c := h false trivial
  cases c
-- Law can constrain result while its antecedent includes an efficient factor.
def actorLaw : AppearanceLaw Unit Bool Unit :=
  ⟨(), (fun a => a = true), (fun _ => ()), (fun _ a _ => a = true), (fun _ h => h)⟩
theorem bearerWithActorDependence :
    bears () actorLaw ∧ ¬ actorLaw.appears () false () := by
  constructor
  · exact allLawsHaveBearer actorLaw
  · intro h; cases h
#print axioms allLawsHaveBearer
#print axioms noLawWithoutRelation
#print axioms oneOccurrenceAndNecessaryCondition
#print axioms notSufficient
#print axioms bearerWithActorDependence
end LawBearerScope
