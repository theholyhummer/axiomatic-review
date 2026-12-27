namespace W31ActualMultiplicityAudit
-- Witness preserving the two different claims: an actual numerical domain
-- and the uniquely determinate target of each of its members.
def Actual (_ : Nat) : Prop := True
def SameRespect (_ : Nat) : Prop := True
def Target (act target : Nat) : Prop := act = target
theorem eachActualSameRespect : ∀ n, Actual n ∧ SameRespect n := by
  intro n
  exact ⟨True.intro, True.intro⟩
theorem eachActHasDistinctTarget :
    ∀ n, Target n n ∧ ∀ m, Target n m → m = n := by
  intro n
  exact ⟨rfl, fun m h => h.symm⟩
theorem allTargetsActualAndNoNumericalEnd :
    (∀ n, Actual n ∧ SameRespect n ∧ Target n n) ∧
    (∀ bound, ∃ n, Actual n ∧ SameRespect n ∧ bound < n) := by
  constructor
  · intro n
    exact ⟨True.intro, True.intro, rfl⟩
  · intro bound
    exact ⟨bound+1, True.intro, True.intro, Nat.lt_succ_self bound⟩
-- Distinct targets coexist in the same named respect. Therefore a type of
-- common respect does not imply that a numerical count has an ultimate bound.
theorem distinctInSharedRespect :
    ∃ a b, a ≠ b ∧ SameRespect a ∧ SameRespect b ∧ Actual a ∧ Actual b := by
  exact ⟨0, 1, (fun h => Nat.noConfusion h), True.intro, True.intro, True.intro, True.intro⟩
end W31ActualMultiplicityAudit
#print axioms W31ActualMultiplicityAudit.eachActualSameRespect
#print axioms W31ActualMultiplicityAudit.eachActHasDistinctTarget
#print axioms W31ActualMultiplicityAudit.allTargetsActualAndNoNumericalEnd
#print axioms W31ActualMultiplicityAudit.distinctInSharedRespect
