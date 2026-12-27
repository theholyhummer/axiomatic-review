import Init
namespace W36EpistemicRootAudit
structure Model where
  concept : Bool
  flux : Bool
  distinguishing : Bool
  sign : Bool
def patternActual (m : Model) : Prop := m.flux = true ∧ m.distinguishing = true
theorem concept_not_flux : ∃ m : Model, m.concept=true ∧ m.flux=false :=
  ⟨⟨true,false,true,false⟩,rfl,rfl⟩
theorem actual_pattern_includes_flux (m : Model) (h : patternActual m) : m.flux=true :=
  h.1
theorem bare_distinguishing_not_flux : ∃ m : Model, m.distinguishing=true ∧ m.flux=false :=
  ⟨⟨true,false,true,false⟩,rfl,rfl⟩
theorem sign_can_establish_flux (m : Model) (hs : m.sign=true) (witness : m.sign=true → m.flux=true) :
  m.flux=true := witness hs
theorem no_causal_relation_follows (m : Model) (h : patternActual m) :
  ∃ (causes : Bool), causes=false ∧ patternActual m := ⟨false,rfl,h⟩
#print axioms concept_not_flux
#print axioms actual_pattern_includes_flux
#print axioms bare_distinguishing_not_flux
#print axioms sign_can_establish_flux
#print axioms no_causal_relation_follows
end W36EpistemicRootAudit
