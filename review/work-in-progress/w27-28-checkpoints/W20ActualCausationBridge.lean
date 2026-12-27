namespace W20ActualCausationBridge
inductive Entity where | cause | effect deriving DecidableEq
inductive Stage where | before | after deriving DecidableEq
open Entity Stage
def actual : Entity → Stage → Prop
  | cause, _ => True
  | effect, before => False
  | effect, after => True
-- At the actual relation of production both relata are actual.
-- The cause's own actuality is not the effect's actuality.
def generates : Entity → Entity → Stage → Prop
  | cause, effect, after => True
  | _, _, _ => False
def priorRank : Entity → Nat | cause => 0 | effect => 1
theorem relationRequiresBothActual :
    ∀ x y s, generates x y s → actual x s ∧ actual y s := by
  intro x y s h
  cases x <;> cases y <;> cases s <;> first | exact False.elim h | exact ⟨trivial,trivial⟩
theorem causalOrderStrict :
    ∀ x y s, generates x y s → priorRank x < priorRank y := by
  intro x y s h
  cases x <;> cases y <;> cases s <;> first | exact False.elim h | exact Nat.zero_lt_succ 0
theorem noSelfGrounding :
    ∀ x s, ¬ generates x x s := by
  intro x s h
  have bad := causalOrderStrict x x s h
  exact Nat.lt_irrefl _ bad
theorem causalRootIsActual :
    actual cause before ∧ actual cause after ∧
    (∀ x s, ¬ generates x cause s) := by
  refine ⟨trivial,trivial,?_⟩
  intro x s h
  cases x <;> cases s <;> exact h
theorem newEffectActualityWithoutEarlierEffect :
    ¬ actual effect before ∧ actual effect after ∧ generates cause effect after := by
  exact ⟨id,trivial,trivial⟩
-- Existence itself is not a subject that becomes potential: actuality/sublation
-- are distinguished per same bearer and same resource.
theorem noSublationOfActuality :
    ∀ e s, ¬ (actual e s ∧ ¬ actual e s) := by
  intro e s h; exact h.2 h.1
-- Valid narrower consequence: no cause of every actual entity including itself,
-- given the strict priority relation. This does not imply no cause of a different entity.
theorem noUniversalCauseIncludingSelf :
    ¬ ∃ x s, actual x s ∧ ∀ y, actual y s → generates x y s := by
  intro ⟨x,s,h,g⟩
  exact noSelfGrounding x s (g x h)
#print axioms relationRequiresBothActual
#print axioms causalOrderStrict
#print axioms noSelfGrounding
#print axioms causalRootIsActual
#print axioms newEffectActualityWithoutEarlierEffect
#print axioms noSublationOfActuality
#print axioms noUniversalCauseIncludingSelf
end W20ActualCausationBridge