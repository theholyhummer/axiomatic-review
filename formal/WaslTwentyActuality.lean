import Q5CompleteGroundRepair

namespace WaslFasl.WaslTwentyActuality
open WaslFasl.PreliminariesTwoAudit WaslFasl.Q5CompleteGroundRepair

variable {Node Rule : Type} (actual : Node → Prop)
  (source : Rule → Node → Prop) (target : Rule → Node)

/-- In an arbitrary complete account of x, every proposed antecedent of x
    has a counterinstance to its necessity on the basis of actuality alone.
    No assumption about a single common cause or the length of the account. -/
theorem local_contrast
    (nonempty : ∀ rule, ∃ input, source rule input)
    {x : Node} (complete : CompleteConstitutiveGround actual source target x)
    {b : Node} (edge : JointLink source target b x) :
    ∃ r, actual r ∧ Reaches (JointLink source target) r x ∧
      r ≠ x ∧ ¬ ∃ y, JointLink source target y r := by
  obtain ⟨r, hr, path⟩ :=
    complete_constitutive_ground_reaches_unconditioned_root
      actual source target nonempty complete
  refine ⟨r, hr.1, path, ?_, ?_⟩
  · intro eq
    subst x
    exact hr.2 b edge
  · rintro ⟨y, hy⟩
    exact hr.2 y hy

/-- Wasl 20, 85, 180 and 270. A proposed sufficient ground for need
    must distinguish the actual subject from some actual antecedent.
    The ground and the type of agent are arbitrary. -/
theorem need_requires_a_distinguishing_ground
    (nonempty : ∀ rule, ∃ input, source rule input)
    {x : Node} (complete : CompleteConstitutiveGround actual source target x)
    (ground : Node → Prop) (hx : ground x)
    (sufficient : ∀ z, actual z → ground z → ∃ y, JointLink source target y z) :
    ∃ r, actual r ∧ Reaches (JointLink source target) r x ∧
      r ≠ x ∧ ground x ∧ ¬ ground r := by
  obtain ⟨b, edge⟩ := sufficient x complete.1 hx
  obtain ⟨r, ar, path, ne, free⟩ := local_contrast actual source target nonempty complete edge
  exact ⟨r, ar, path, ne, hx, fun h => free (sufficient r ar h)⟩

/-- A consequence of predication by a common aspect must survive
    substitution of the bearer without changing the aspect. The witness
    for the agent may depend on the bearer. This is not a theorem that
    arbitrary edges between distinct actual things are impossible. -/
theorem no_need_by_actuality_at_any_bearer
    (nonempty : ∀ rule, ∃ input, source rule input)
    {x : Node} (complete : CompleteConstitutiveGround actual source target x)
    (kind : Node → Node → Prop) :
    ¬ ∃ (ground : Node → Prop), ground x ∧
      (∀ r, actual r → Reaches (JointLink source target) r x → ground r) ∧
      (∀ z, actual z → ground z → ∃ y, kind y z ∧ JointLink source target y z) := by
  rintro ⟨ground, hx, preserved, sufficient⟩
  have link : ∀ z, actual z → ground z → ∃ y, JointLink source target y z := by
    intro z az hz
    obtain ⟨y, _, h⟩ := sufficient z az hz
    exact ⟨y, h⟩
  obtain ⟨r, ar, path, _, _, denied⟩ :=
    need_requires_a_distinguishing_ground actual source target nonempty complete ground hx link
  exact denied (preserved r ar path)

#print axioms local_contrast
#print axioms need_requires_a_distinguishing_ground
#print axioms no_need_by_actuality_at_any_bearer
end WaslFasl.WaslTwentyActuality
