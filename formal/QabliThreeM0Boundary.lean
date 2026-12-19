import Init

namespace M0Boundary

inductive Claim where
  | material | auxiliary

inductive Old : Claim → Prop where
  | material : Old .material

inductive Extended : Claim → Prop where
  | old : Old c → Extended c
  | nameLinkedRule : Extended .auxiliary
  | laterMaterial : Extended .auxiliary → Extended .material

theorem no_old_auxiliary : ¬ Old .auxiliary := by
  intro h
  nomatch h

/-- Replacing the endpoint is possible, but replaying the actual outgoing
    inference through its unchanged auxiliary input is not. -/
theorem endpoint_replacement_is_not_local_replay :
    Old .material ∧ Extended .material ∧
      Extended .auxiliary ∧ ¬ Old .auxiliary :=
  ⟨.material, .laterMaterial .nameLinkedRule, .nameLinkedRule, no_old_auxiliary⟩

inductive Node where
  | earlierProof | admission | operativeUse | laterProof

def rank : Node → Nat
  | .earlierProof => 0
  | .admission => 1
  | .operativeUse => 2
  | .laterProof => 3

inductive Edge : Node → Node → Prop where
  | authorizes : Edge .earlierProof .admission
  | acts : Edge .admission .operativeUse
  | supplies : Edge .operativeUse .laterProof

inductive Path (rel : Node → Node → Prop) : Node → Node → Prop where
  | single : rel a b → Path rel a b
  | extend : Path rel a b → rel b c → Path rel a c

theorem path_strict_of_edge_strict {rel : Node → Node → Prop}
    (h : ∀ {a b}, rel a b → rank a < rank b) {a b} (p : Path rel a b) :
    rank a < rank b := by
  induction p with
  | single e => exact h e
  | extend _ e ih => exact Nat.lt_trans ih (h e)

theorem later_ranked_dependence_without_cycle :
    Path Edge .earlierProof .laterProof ∧
      ¬ Path Edge .laterProof .admission ∧
      ∀ n, ¬ Path Edge n n := by
  have strict : ∀ {a b}, Edge a b → rank a < rank b := by
    intro a b e
    cases e <;> decide
  refine ⟨.extend (.extend (.single .authorizes) .acts) .supplies, ?_, ?_⟩
  · intro p
    have impossible := path_strict_of_edge_strict (fun e => strict e) p
    exact (show ¬ rank .laterProof < rank .admission by decide) impossible
  · intro n p
    exact Nat.lt_irrefl _ (path_strict_of_edge_strict (fun e => strict e) p)

theorem same_result_node_cannot_supply_its_own_license {rel : Node → Node → Prop}
    (strict : ∀ {a b}, rel a b → rank a < rank b)
    {proofNode useNode : Node}
    (license : Path rel proofNode useNode)
    (usedInProof : Path rel useNode proofNode) : False :=
  Nat.lt_irrefl _ (Nat.lt_trans (path_strict_of_edge_strict strict license)
    (path_strict_of_edge_strict strict usedInProof))

#print axioms endpoint_replacement_is_not_local_replay
#print axioms later_ranked_dependence_without_cycle
#print axioms same_result_node_cannot_supply_its_own_license
end M0Boundary
