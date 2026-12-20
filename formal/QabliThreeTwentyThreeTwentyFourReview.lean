import BookProofs

namespace WaslFasl.QabliThreeTwentyThreeTwentyFourReview
open WaslFasl.ArityAndErasureAudit WaslFasl.PreliminariesOneRankedSource

-- The earlier witness distinguishes the written token from what it denotes.
-- Possibility of the token is independent of the impossibility of a joint
-- witness and cutting refutation of that very judgement in the same respect.
def HasExemplar : Prop := ∃ judgment : Prop, judgment ∧ (judgment → False)

theorem no_exemplar_for_joint_description : ¬ HasExemplar := by
  rintro ⟨_, witness, cuttingRefutation⟩
  exact cuttingRefutation witness

def Written (resource : Bool) : Prop := resource = true

inductive Formula where | written | noExemplar | objective
inductive Alias where | fresh

def Holds (resource : Bool) : Formula → Prop
  | .written => Written resource
  | .noExemplar => ¬ HasExemplar
  | .objective => Written resource ∧ ¬ HasExemplar

def descriptors (_ : Bool) : List Formula := [.written, .noExemplar, .objective]
def inputs (_ : Unit) (c : Formula) : Prop := c = .written ∨ c = .noExemplar
def output (_ : Unit) : Formula := .objective
def admitted (resource : Bool) (c : Formula) : Prop := inputs () c ∧ Holds resource c
def priorNames (_ : Alias) : Prop := False
def aliasMaterial (_ : Alias) : Formula := .objective

theorem unchanged_descriptor_with_and_without_written_token :
    descriptors true = descriptors false ∧
      Holds true .noExemplar ∧ Holds false .noExemplar ∧
      Holds true .objective ∧ ¬ Holds false .objective := by
  exact ⟨rfl, no_exemplar_for_joint_description, no_exemplar_for_joint_description,
    ⟨rfl, no_exemplar_for_joint_description⟩, fun both => Bool.noConfusion both.1⟩

theorem lexical_data_do_not_force_the_objective_conjunction :
    ¬ ∃ fixed : List Formula → Prop,
      ∀ resource, Holds resource .objective ↔ fixed (descriptors resource) := by
  rintro ⟨fixed, explains⟩
  have witness := unchanged_descriptor_with_and_without_written_token
  have namedFact : fixed (descriptors true) := (explains true).mp witness.2.2.2.1
  exact witness.2.2.2.2 ((explains false).mpr namedFact)

theorem authorized_prior_conjunction :
    PriorProof (admitted true) inputs output .objective := by
  refine .inferred () ?_
  intro c h
  refine .given ⟨h, ?_⟩
  cases h with
  | inl eq =>
    subst c
    exact rfl
  | inr eq =>
    subst c
    exact no_exemplar_for_joint_description

theorem old_rules_sound_in_resource {resource : Bool} {c : Formula}
    (proof : PriorProof (admitted resource) inputs output c) : Holds resource c := by
  induction proof with
  | given h => exact h.2
  | inferred _ _ ih => exact ⟨ih .written (.inl rfl), ih .noExemplar (.inr rfl)⟩

theorem absence_of_token_blocks_that_conjunction :
    ¬ PriorProof (admitted false) inputs output .objective :=
  fun proof => unchanged_descriptor_with_and_without_written_token.2.2.2.2
    (old_rules_sound_in_resource proof)

theorem alias_preserves_same_old_context (Γ : Formula → Prop) (c : Formula) :
    NamedProof (fun x => admitted true x ∨ Γ x) inputs output aliasMaterial c ↔
    PriorProof (fun x => admitted true x ∨ Γ x) inputs output c :=
  established_names_are_conservative (base := fun x => admitted true x ∨ Γ x)
    (premise := inputs) (result := output) (material := aliasMaterial)
    (fun _ => substitute_prior_base (fun _ h => .given (.inl h)) authorized_prior_conjunction) c

theorem fresh_alias_after_proof_of_objective_conjunction :
    ¬ priorNames .fresh ∧ PriorProof (admitted true) inputs output .objective ∧
      (∀ (Γ : Formula → Prop) c,
        NamedProof (fun x => admitted true x ∨ Γ x) inputs output aliasMaterial c ↔
        PriorProof (fun x => admitted true x ∨ Γ x) inputs output c) :=
  ⟨id, authorized_prior_conjunction, alias_preserves_same_old_context⟩

#print axioms no_exemplar_for_joint_description
#print axioms unchanged_descriptor_with_and_without_written_token
#print axioms lexical_data_do_not_force_the_objective_conjunction
#print axioms authorized_prior_conjunction
#print axioms absence_of_token_blocks_that_conjunction
#print axioms alias_preserves_same_old_context
#print axioms fresh_alias_after_proof_of_objective_conjunction
end WaslFasl.QabliThreeTwentyThreeTwentyFourReview
