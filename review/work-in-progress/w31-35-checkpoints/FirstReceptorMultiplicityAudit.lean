namespace FirstReceptorMultiplicityAudit
inductive H where | a | b
inductive Form where | f | g
def First (_ : H) : Prop := True
def CanReceive (_ : H) (_ : Form) : Prop := True
def ActualForm (_ : H) (_ : Form) : Prop := False
def Prior (_ _ : H) : Prop := False
inductive IdentityFeature where | x | y
def feature : H → IdentityFeature
  | .a => .x
  | .b => .y
def IndividuatingGround (h k : H) : Prop := feature h ≠ feature k
theorem twoDistinctFirstReceivers :
    ∃ h k, First h ∧ First k ∧ h ≠ k :=
  ⟨H.a,H.b,True.intro,True.intro,fun he => H.noConfusion he⟩
theorem allPotentialAllForms : ∀ h f, CanReceive h f ∧ ¬ ActualForm h f :=
  fun _ _ => ⟨True.intro, fun h => h⟩
theorem equalCapacityExtension :
    ∀ h k f, CanReceive h f ↔ CanReceive k f :=
  fun _ _ _ => Iff.rfl
theorem distinctWithNoCapacityDifference :
    ∃ h k, First h ∧ First k ∧ IndividuatingGround h k ∧
    (∀ f, CanReceive h f ↔ CanReceive k f) :=
  ⟨H.a,H.b,True.intro,True.intro,fun he => IdentityFeature.noConfusion he,
    equalCapacityExtension H.a H.b⟩
theorem noEarlierReceiver :
    ∀ h, ¬ ∃ k, Prior k h :=
  fun _ h => let ⟨_,hp⟩ := h; hp
theorem extensionalityWouldGiveUniqueness {N F : Type}
    (first : N → Prop) (can : N → F → Prop)
    (unrestricted : ∀ n, first n → ∀ f, can n f)
    (ext : ∀ n m, first n → first m → (∀ f, can n f ↔ can m f) → n = m) :
    ∀ n m, first n → first m → n = m := by
  intro n m hn hm
  apply ext n m hn hm
  intro f
  exact ⟨fun _ => unrestricted m hm f, fun _ => unrestricted n hn f⟩
end FirstReceptorMultiplicityAudit
#print axioms FirstReceptorMultiplicityAudit.twoDistinctFirstReceivers
#print axioms FirstReceptorMultiplicityAudit.allPotentialAllForms
#print axioms FirstReceptorMultiplicityAudit.equalCapacityExtension
#print axioms FirstReceptorMultiplicityAudit.distinctWithNoCapacityDifference
#print axioms FirstReceptorMultiplicityAudit.noEarlierReceiver
#print axioms FirstReceptorMultiplicityAudit.extensionalityWouldGiveUniqueness
