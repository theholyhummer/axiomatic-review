import Std

set_option warningAsError true

namespace WaslFasl.PriorTwo

-- ن 0B4C26E2 and المبرهنة 4 07933935. Directed edges go from a source to a recipient.
def TransferRequiresSource {Node : Type} (right : Node → Prop)
    (transfer : Node → Node → Prop) : Prop :=
  ∀ source target, transfer source target → right target → right source

def TransferPropagates {Node : Type} (right : Node → Prop)
    (transfer : Node → Node → Prop) : Prop :=
  ∀ source target, transfer source target → right source → right target

-- أ 2BC8E66F. An actual right whose right is not attributed to a transfer edge.
def NonTransferred {Node : Type} (right : Node → Prop)
    (transfer : Node → Node → Prop) (target : Node) : Prop :=
  right target ∧ (∀ source, ¬ transfer source target)

def everyRight {Node : Type} (_ : Node) : Prop := True

def regressEdge (source target : Nat) : Prop := source = target + 1

theorem regress_strictly_earlier (source target : Nat) (transfer : regressEdge source target) :
    target < source := by
  change source = target + 1 at transfer
  rw [transfer]
  exact Nat.lt_succ_self target

inductive TransferPath {Node : Type} (transfer : Node → Node → Prop) : Node → Node → Prop where
  | edge {source target} : transfer source target → TransferPath transfer source target
  | extend {source middle target} : TransferPath transfer source middle → transfer middle target →
      TransferPath transfer source target

theorem regress_path_strict (source target : Nat) (path : TransferPath regressEdge source target) :
    target < source := by
  induction path with
  | edge edge => exact regress_strictly_earlier _ _ edge
  | extend _ edge earlier => exact Nat.lt_trans (regress_strictly_earlier _ _ edge) earlier

theorem regress_acyclic (node : Nat) : ¬ TransferPath regressEdge node node :=
  fun path => Nat.lt_irrefl node (regress_path_strict node node path)

-- الوصل 15 steps 82, 86 and 112 1D3DA5D7 19C20792 1BBCA156. This path
-- coexists with acyclicity. An independently proved no-regress premise is separate.
theorem regress_has_infinite_predecessor_path :
    ∃ path : Nat → Nat, (∀ index, regressEdge (path (index + 1)) (path index)) ∧
      (∀ a b, path a = path b → a = b) :=
  ⟨id, fun _ => rfl, fun _ _ same => same⟩

-- المبرهنة 6 15894243 and المبرهنة 8 7CA6D1D7. Local sourcing and propagation
-- together are compatible with an actually instantiated, strictly ordered regress.
theorem regress_countermodel :
    everyRight 0 ∧ TransferRequiresSource everyRight regressEdge ∧
      TransferPropagates everyRight regressEdge ∧
      (∀ target, ∃ source, regressEdge source target) ∧
      ¬ ∃ target, NonTransferred everyRight regressEdge target := by
  refine ⟨True.intro, fun _ _ _ _ => True.intro, fun _ _ _ _ => True.intro, ?_, ?_⟩
  · intro target
    exact ⟨target + 1, rfl⟩
  · rintro ⟨target, _, independent⟩
    exact independent (target + 1) rfl

namespace Q5

-- القضية 5, first part steps 4–6. Transitivity and irreflexivity are the
-- two named premises of this deduction, with no claim to establish them here.
theorem strict_dependence_excludes_mutuality {Node : Type} (prior : Node → Node → Prop)
    (transitive : ∀ a b c, prior a b → prior b c → prior a c)
    (irreflexive : ∀ a, ¬ prior a a) (a b : Node) : ¬ (prior a b ∧ prior b a) := by
  rintro ⟨ab, ba⟩
  exact irreflexive a (transitive a b a ab ba)

-- القضية 5 ت5 45618F22. A parameter specifies an alternative assignment of
-- possession, with state zero as the actual one in this local model.
def possessesAt (state carrier : Nat) : Prop := state ≤ carrier

theorem source_removal_entails_target_removal (state target : Nat)
    (sourceRemoved : ¬ possessesAt state (target + 1)) : ¬ possessesAt state target :=
  fun targetPresent => sourceRemoved (Nat.le_succ_of_le targetPresent)

-- ت9 67F067FF and steps 14–17 3957353D 29F2C22E 61102A3D. Actual possession
-- can be mediated. An asymmetric withdrawal test keeps that case distinct from
-- independent possession and from outright lack of possession.
theorem intermediary_possession_is_a_third_case (carrier : Nat) :
    possessesAt 0 carrier ∧
      ¬ NonTransferred (possessesAt 0) regressEdge carrier ∧
      ∃ state, possessesAt state (carrier + 1) ∧ ¬ possessesAt state carrier := by
  refine ⟨Nat.zero_le carrier, ?_, carrier + 1, Nat.le_refl _, Nat.not_succ_le_self carrier⟩
  intro independent
  exact independent.2 (carrier + 1) rfl

end Q5

def cycleEdge (source target : Bool) : Prop := source = !target

theorem cycle_path_at_false : TransferPath cycleEdge false false :=
  .extend (.edge (show cycleEdge false true from rfl)) rfl

-- المبرهنة 5 14CA81E0. A graph can support a mutually dependent valuation.
-- This never yields a derivation of an actual right from edges alone.
theorem cycle_valuation_countermodel :
    everyRight false ∧ TransferRequiresSource everyRight cycleEdge ∧
      TransferPropagates everyRight cycleEdge ∧
      (∀ target, ∃ source, cycleEdge source target) ∧
      ¬ ∃ target, NonTransferred everyRight cycleEdge target := by
  refine ⟨True.intro, fun _ _ _ _ => True.intro, fun _ _ _ _ => True.intro, ?_, ?_⟩
  · intro target
    exact ⟨!target, rfl⟩
  · rintro ⟨target, _, independent⟩
    exact independent (!target) rfl

-- المبرهنة 6 steps 11–12 5B3F6E22 and 2B70E74B. Edges viewed only as local
-- constraints do not entail that any particular right holds. The empty valuation is closed.
theorem edges_alone_do_not_entail_right {Node : Type} (transfer : Node → Node → Prop)
    (target : Node) :
    ¬ (∀ right, TransferRequiresSource right transfer → TransferPropagates right transfer →
      right target) := by
  intro claimsAll
  exact claimsAll (fun _ => False) (fun _ _ _ impossible => impossible)
    (fun _ _ _ impossible => impossible)

-- A separate reading of generated warrant uses finite proof objects explicitly.
-- The manuscript's local transfer conditions do not assert this reading of actual warrant.
inductive Generated {Node : Type} (basis : Node → Prop) (transfer : Node → Node → Prop) :
    Node → Prop where
  | base {node} : basis node → Generated basis transfer node
  | transfer {source target} : Generated basis transfer source → transfer source target →
      Generated basis transfer target

theorem generated_has_basis {Node : Type} {basis : Node → Prop} {transfer : Node → Node → Prop}
    {target : Node} (generated : Generated basis transfer target) :
    ∃ source, basis source := by
  induction generated with
  | base right => exact ⟨_, right⟩
  | transfer _ _ antecedent => exact antecedent

#print axioms regress_acyclic
#print axioms regress_has_infinite_predecessor_path
#print axioms regress_countermodel
#print axioms Q5.strict_dependence_excludes_mutuality
#print axioms Q5.source_removal_entails_target_removal
#print axioms Q5.intermediary_possession_is_a_third_case
#print axioms cycle_path_at_false
#print axioms cycle_valuation_countermodel
#print axioms edges_alone_do_not_entail_right
#print axioms generated_has_basis

end WaslFasl.PriorTwo
