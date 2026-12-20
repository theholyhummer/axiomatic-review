import BookProofs

namespace NunRouteBridge

open WaslFasl.PreliminariesZeroRevision

universe s c f g
variable {State : Type s} {Context : Type c} {Content : Type f} {Grade : Type g}
variable (laws : Laws State Context Content Grade)
variable (target : State) (first : ProposedDerivation State)
variable (remaining : List (ProposedDerivation State))

/-- Retain the exact family and target, and keep the two authorizations
separate. This predicate does not assert any entitlement. -/
def Retained (k : Context) : Prop :=
  (∃ a : laws.admissionScope k (sourceClaims first remaining),
    laws.admission k (sourceClaims first remaining) a = true) ∧
  (∃ j : laws.sourceScope k (sourceClaims first remaining) target,
    laws.sourceVerdict k (sourceClaims first remaining) target j = .permits)

def Material (k : Context) : Prop :=
  Valid laws k first ∧ ∀ p ∈ remaining, Valid laws k p

theorem exact_route_iff (k : Context) :
    Valid laws k (.sourced target first remaining) ↔
      Retained laws target first remaining k ∧ Material laws first remaining k := by
  constructor
  · intro checked
    rcases actual_source_derivation_exposes_rule checked with ⟨h₁, h₂, h₃, h₄⟩
    exact ⟨⟨h₃, h₄⟩, ⟨h₁, h₂⟩⟩
  · rintro ⟨⟨⟨a, ha⟩, ⟨j, hj⟩⟩, hf, hr⟩
    exact Valid.sourced target first remaining hf hr a ha j hj

/-- An instance of preservation of *entitlement*, not truth of contents.
An actual grant uses the right-hand direction in the actual context. -/
theorem preservation_in_retained_contexts :
    ∀ k, Retained laws target first remaining k →
      Material laws first remaining k → Entitled laws k target := by
  intro k hret hmat
  exact ⟨.sourced target first remaining, rfl,
    (exact_route_iff laws target first remaining k).2 ⟨hret, hmat⟩⟩

theorem exact_route_cannot_survive_loss_of_its_first_certificate (k : Context)
    (absent : ¬ Valid laws k first) :
    ¬ Valid laws k (.sourced target first remaining) := by
  intro result
  exact absent ((exact_route_iff laws target first remaining k).1 result).2.1

theorem independent_target_does_not_restore_this_route (k : Context)
    (direct : laws.originalGround k target) (lost : ¬ Valid laws k first) :
    Entitled laws k target ∧ ¬ Valid laws k (.sourced target first remaining) :=
  ⟨⟨.original target, rfl, Valid.original target direct⟩,
    exact_route_cannot_survive_loss_of_its_first_certificate laws target first remaining k lost⟩

theorem any_used_certificate_is_necessary_for_this_route (k : Context)
    (part : ProposedDerivation State) (used : part = first ∨ part ∈ remaining)
    (absent : ¬ Valid laws k part) :
    ¬ Valid laws k (.sourced target first remaining) := by
  intro result
  have materials := ((exact_route_iff laws target first remaining k).1 result).2
  rcases used with same | extra
  · subst part
    exact absent materials.1
  · exact absent (materials.2 part extra)

theorem loss_of_used_right_breaks_exact_route (k : Context)
    (part : ProposedDerivation State) (used : part = first ∨ part ∈ remaining)
    (absentRight : ¬ Entitled laws k part.target) :
    ¬ Valid laws k (.sourced target first remaining) :=
  any_used_certificate_is_necessary_for_this_route laws target first remaining k part used
    (fun valid => absentRight ⟨part, rfl, valid⟩)

theorem target_can_be_independently_entitled_after_loss_of_used_right (k : Context)
    (part : ProposedDerivation State) (used : part = first ∨ part ∈ remaining)
    (direct : laws.originalGround k target) (absentRight : ¬ Entitled laws k part.target) :
    Entitled laws k target ∧ ¬ Valid laws k (.sourced target first remaining) :=
  ⟨⟨.original target, rfl, Valid.original target direct⟩,
   loss_of_used_right_breaks_exact_route laws target first remaining k part used absentRight⟩

#print axioms loss_of_used_right_breaks_exact_route
#print axioms target_can_be_independently_entitled_after_loss_of_used_right
#print axioms any_used_certificate_is_necessary_for_this_route
#print axioms exact_route_iff
#print axioms preservation_in_retained_contexts
#print axioms exact_route_cannot_survive_loss_of_its_first_certificate
#print axioms independent_target_does_not_restore_this_route
end NunRouteBridge
