import Lean
namespace Q8Def1DomainIndependence
universe u v
variable {R : Type u} {I : Type v}
def Full (D M Q : R → Prop) : Prop :=
 ∀ r, D r → M r → Q r
def Restricted (D M Q : R → Prop) (K : I → R → Prop) : Prop :=
 ∀ r, D r → M r → (∀ i, K i r) → Q r
def MeaningSuppliesRestrictions (D M : R → Prop) (K : I → R → Prop) : Prop :=
 ∀ r, D r → M r → ∀ i, K i r
-- Q4 M1/5–6: compose actual material witnesses, including any joint-use
-- position as one of K, with the final certified rule. No inference from
-- separate eligibility to joint use enters this theorem.
theorem stripDerivedRestrictions (D M Q : R → Prop) (K : I → R → Prop)
 (hk : MeaningSuppliesRestrictions D M K)
 (hr : Restricted D M Q K) : Full D M Q :=
 fun r hd hm => hr r hd hm (hk r hd hm)

theorem restrictAnyFullProof (D M Q : R → Prop) (K : I → R → Prop)
 (hf : Full D M Q) : Restricted D M Q K :=
 fun r hd hm _ => hf r hd hm

theorem sameEntailmentWhenRestrictionsDerived (D M Q : R → Prop)
 (K : I → R → Prop)
 (hk : MeaningSuppliesRestrictions D M K) :
 Restricted D M Q K ↔ Full D M Q :=
 ⟨stripDerivedRestrictions D M Q K hk,restrictAnyFullProof D M Q K⟩

-- An actual counterresource in the original meaning-preserving domain,
-- rather than merely a gap in the selected route, refutes full entailment.
theorem counterresourceNegatesFull (D M Q : R → Prop) (r : R)
 (hd : D r) (hm : M r) (nq : ¬ Q r) : ¬ Full D M Q :=
 fun h => nq (h r hd hm)

-- Two distinct fixed predicates. Empirical agreement on restricted
-- resources is not a semantic entailment in the retained original domain.
def D (_ : Bool) : Prop := True
def M (_ : Bool) : Prop := True
def Q (r : Bool) : Prop := r = true
def K (_ : Unit) (r : Bool) : Prop := r = true
theorem empiricalRestrictionExample :
 Restricted D M Q K ∧ ¬ Full D M Q ∧
 ¬ MeaningSuppliesRestrictions D M K := by
 refine ⟨fun r _ _ h => h (), ?_, ?_⟩
 · exact counterresourceNegatesFull D M Q false True.intro True.intro
     (fun h => Bool.noConfusion h)
 · intro h
   exact Bool.noConfusion (h false True.intro True.intro ())
-- Failure of the selected restrictions is not proof of syntheticity:
-- a different, pure derivation may still supply Q.
def QPure (_ : Bool) : Prop := True
theorem unprovedRestrictionDoesNotNegateIndependentPure :
 Full D M QPure ∧ ¬ MeaningSuppliesRestrictions D M K := by
 refine ⟨fun _ _ _ => True.intro, ?_⟩
 intro h
 exact Bool.noConfusion (h false True.intro True.intro ())
#print axioms stripDerivedRestrictions
#print axioms restrictAnyFullProof
#print axioms sameEntailmentWhenRestrictionsDerived
#print axioms counterresourceNegatesFull
#print axioms empiricalRestrictionExample
#print axioms unprovedRestrictionDoesNotNegateIndependentPure
end Q8Def1DomainIndependence
