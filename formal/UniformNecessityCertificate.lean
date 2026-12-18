import BookProofs

namespace WaslFasl.PriorMinusOne.UniformNecessityCertificate

universe u v w
variable {Resource : Type u} {Derivation : Type v}
variable {J Q : Resource → Prop}
variable {Coverage : Derivation → (s : Resource) → J s → Type w}

-- Keep one token and each checked specialization as data, not equality of proofs
-- in Prop. Merely knowing Q at s does not give a receipt for a particular token.
structure Receipt (J : Resource → Prop)
    (Coverage : Derivation → (s : Resource) → J s → Type w) where
  token : Derivation
  uniform : (s : Resource) → (member : J s) → Coverage token s member

def specialize (d : Receipt J Coverage) (s : Resource) (member : J s) :
    Coverage d.token s member :=
  d.uniform s member

theorem coverage_refuter_applies (d : Receipt J Coverage) (s : Resource) (member : J s)
    (challenge : Coverage d.token s member → False) : False :=
  challenge (specialize d s member)

def retain_after_hypothetical_coverage_challenge (d : Receipt J Coverage)
    (s : Resource) (member : J s)
    (_branch : (Coverage d.token s member → False) → False) : Coverage d.token s member :=
  specialize d s member

theorem retained_specialization_is_original (d : Receipt J Coverage)
    (s : Resource) (member : J s) :
    retain_after_hypothetical_coverage_challenge d s member
      (coverage_refuter_applies d s member) = specialize d s member :=
  rfl

theorem read_all_members (d : Receipt J Coverage)
    (read : (e : Derivation) → (s : Resource) → (h : J s) → Coverage e s h → Q s) :
    ∀ s, J s → Q s :=
  fun s h => read d.token s h
    (retain_after_hypothetical_coverage_challenge d s h (coverage_refuter_applies d s h))

def twoTokenCheck (d s : Bool) (_ : True) : Type :=
  PLift (d = s)

theorem pointwise_tokens_do_not_supply_a_uniform_token :
    (∀ s : Bool, Nonempty (Σ d : Bool, twoTokenCheck d s True.intro)) ∧
    (Receipt (fun _ : Bool => True) twoTokenCheck → False) := by
  refine ⟨fun s => ⟨⟨s, ⟨rfl⟩⟩⟩, ?_⟩
  intro d
  have h : false = true :=
    (d.uniform false True.intro).down.symm.trans (d.uniform true True.intro).down
  cases h

theorem failed_specialization_can_coexist_with_truth :
    (∀ _ : Bool, True) ∧ (twoTokenCheck false true True.intro → False) :=
  ⟨fun _ => True.intro, fun denied => Bool.noConfusion denied.down⟩

theorem empty_scope_admits_a_certificate_without_any_member :
    Nonempty (Receipt (Derivation := Unit) (fun _ : Unit => False)
      (fun _ _ _ => Unit)) ∧ ¬ (∃ _ : Unit, False) :=
  ⟨⟨⟨(), fun _ h => False.elim h⟩⟩, fun h => h.elim fun _ f => f⟩

def FailureMaterial (J Q : Resource → Prop) (s : Resource) : Prop :=
  J s ∧ (Q s → False)

theorem local_pair_survives_its_hypothetical_refuter {s : Resource}
    (member : J s) (refutes : Q s → False) :
    FailureMaterial J Q s ∧ ((FailureMaterial J Q s → False) → False) :=
  let pair : FailureMaterial J Q s := ⟨member, refutes⟩
  ⟨pair, fun deny => deny pair⟩

theorem build_decisive_failure {R : Type} {J Q : R → Prop} {s : R} (member : J s) (refutes : Q s → False) :
    WaslFasl.PriorMinusOne.DecisiveFailure J Q :=
  ⟨s, (local_pair_survives_its_hypothetical_refuter member refutes).1⟩

theorem read_failure_material {R : Type} {J Q : R → Prop} (witness : WaslFasl.PriorMinusOne.DecisiveFailure J Q) :
    ∃ s, FailureMaterial J Q s :=
  witness.elim fun s p => ⟨s, ⟨p.1, p.2⟩⟩

#print axioms coverage_refuter_applies
#print axioms retained_specialization_is_original
#print axioms read_all_members
#print axioms pointwise_tokens_do_not_supply_a_uniform_token
#print axioms failed_specialization_can_coexist_with_truth
#print axioms empty_scope_admits_a_certificate_without_any_member
#print axioms local_pair_survives_its_hypothetical_refuter
#print axioms build_decisive_failure
#print axioms read_failure_material

end WaslFasl.PriorMinusOne.UniformNecessityCertificate
