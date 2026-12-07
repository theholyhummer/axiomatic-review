set_option warningAsError true

namespace WaslFasl.ObligationSixClosure

def Prior (a b : Nat) : Prop := b < a

def CompleteLocalCause (cause effect : Nat) : Prop := cause = effect + 1

theorem prior_transitive :
    ∀ {a b c : Nat}, Prior a b → Prior b c → Prior a c := by
  intro a b c hab hbc
  exact Nat.lt_trans hbc hab

theorem prior_irreflexive : ∀ a : Nat, ¬ Prior a a := by
  intro a h
  exact Nat.lt_irrefl a h

theorem every_effect_has_complete_local_cause (e : Nat) :
    ∃ c, CompleteLocalCause c e := by
  exact ⟨e + 1, rfl⟩

theorem every_local_cause_has_a_prior (c e : Nat)
    (_ : CompleteLocalCause c e) :
    ∃ p, Prior p c := by
  exact ⟨c + 1, Nat.lt_succ_self c⟩

theorem no_first_member :
    ¬ ∃ r : Nat, ∀ p : Nat, ¬ Prior p r := by
  rintro ⟨r,h⟩
  exact h (r + 1) (Nat.lt_succ_self r)

theorem complete_local_chain_without_first :
    (∀ e : Nat, ∃ c, CompleteLocalCause c e) ∧
    (∀ c e : Nat, CompleteLocalCause c e → ∃ p, Prior p c) ∧
    (∀ {a b c : Nat}, Prior a b → Prior b c → Prior a c) ∧
    (∀ a : Nat, ¬ Prior a a) ∧
    ¬ ∃ r : Nat, ∀ p : Nat, ¬ Prior p r := by
  exact ⟨every_effect_has_complete_local_cause,
    every_local_cause_has_a_prior, prior_transitive, prior_irreflexive,
    no_first_member⟩

theorem middle_edge_rules_do_not_entail_first
    (LocalRules FirstMember : Prop)
    (model : LocalRules ∧ ¬ FirstMember) :
    ¬ (LocalRules → FirstMember) := by
  intro h
  exact model.2 (h model.1)

end WaslFasl.ObligationSixClosure
