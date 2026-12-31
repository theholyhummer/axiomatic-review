/- Reconstructed after loss of workspace. Not byte-identical to the
   previously executed 45-theorem source (SHA 4ee46984660064bb47bacfbbbb0f1c8bbbae70b3ba1bf97f8cb03db8d66d6799).
   This is an independent new proof attempt; run with Lean 4.19.0 --trust=0.
   The relative semantic counterexample must be compared to the exact native text.
   No manuscript edit is implied.
-/
import Lean

namespace D2Q5M8

inductive Point where
  | chain : Nat → Point
  | guard : Point
  deriving DecidableEq

inductive Direction where
  | accept
  | reject
  | suspend
  deriving DecidableEq

abbrev Profile := Point → Bool
open Point Direction

-- Coherence describes context membership, not an independently granting law.
def criterion (s : Profile) : Point → Bool
  | chain 0 => s (chain 1) && s guard
  | chain (n+1) => s (chain (n+2))
  | Point.guard => s (chain 1)

def Coherent (s : Profile) : Prop := ∀ p, s p = criterion s p

-- The actual rule is conditioned on the right-bearing predecessor slots.
def Licensed (s : Profile) (p : Point) : Direction → Prop
  | accept => criterion s p = true
  | reject => False
  | suspend => criterion s p = false

def GE (s : Profile) (p : Point) (a b : Direction) : Prop :=
  Licensed s p b → Licensed s p a

-- Strict acceptance/rejection superiority is derived from the license criterion.
def H (s : Profile) (p : Point) : Prop :=
  GE s p accept reject ∧ ¬ GE s p reject accept

theorem right_iff_license (s : Profile) (p : Point) :
    H s p ↔ Licensed s p accept := by
  unfold H GE Licensed
  constructor
  · intro h
    cases hc : criterion s p with
    | false =>
      exfalso
      apply h.2
      intro hfalse
      rw [hc] at hfalse
      contradiction
    | true => rfl
  · intro h
    exact ⟨False.elim, fun hcontra => hcontra h⟩

theorem right_iff_flag (s : Profile) (c : Coherent s) (p : Point) :
    H s p ↔ s p = true := by
  constructor
  · intro hp
    exact (c p).trans ((right_iff_license s p).mp hp)
  · intro hp
    exact (right_iff_license s p).mpr ((c p).symm.trans hp)

theorem license_excludes_reject (s : Profile) (p : Point) :
    ¬ Licensed s p reject := by
  intro v
  exact v

theorem accept_excludes_suspend (s : Profile) (p : Point)
    (a : Licensed s p accept) : ¬ Licensed s p suspend := by
  intro b
  change criterion s p = true at a
  change criterion s p = false at b
  rw [a] at b
  contradiction

theorem flag_tail (s : Profile) (c : Coherent s) (n : Nat) :
    s (chain (n+1)) = s (chain 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hs : s (chain (n+1)) = s (chain (n+2)) := c (chain (n+1))
    exact hs.symm.trans ih

theorem flag_guard (s : Profile) (c : Coherent s) :
    s guard = s (chain 1) := c guard

theorem flag_zero (s : Profile) (c : Coherent s) :
    s (chain 0) = s (chain 1) := by
  have hc := c (chain 0)
  change s (chain 0) = (s (chain 1) && s guard) at hc
  have idem : (s (chain 1) && s (chain 1)) = s (chain 1) := by
    cases s (chain 1) <;> rfl
  exact hc.trans ((congrArg (fun b => s (chain 1) && b) (flag_guard s c)).trans idem)

theorem all_flags_agree (s : Profile) (c : Coherent s) (p : Point) :
    s p = s (chain 1) := by
  cases p with
  | guard => exact flag_guard s c
  | chain n =>
    cases n with
    | zero => exact flag_zero s c
    | succ n => exact flag_tail s c n

def Admitted (s : Profile) : Prop := ∃ n, H s (chain n)

theorem all_rights_of_admitted (s : Profile) (c : Coherent s)
    (a : Admitted s) (p : Point) : H s p := by
  obtain ⟨n, hn⟩ := a
  have hf := (right_iff_flag s c (chain n)).mp hn
  apply (right_iff_flag s c p).mpr
  exact (all_flags_agree s c p).trans ((all_flags_agree s c (chain n)).symm.trans hf)

theorem admitted_of_right (s : Profile) (c : Coherent s) (p : Point) :
    H s p → Admitted s := by
  intro hp
  have h := (right_iff_flag s c p).mp hp
  exact ⟨1, (right_iff_flag s c (chain 1)).mpr
    ((all_flags_agree s c p).symm.trans h)⟩

-- Actual operative source occurrences; guard consumes H(1) only.
-- H(0) consumes H(1) and H(guard); higher points do not depend on guard.
inductive Prior : Point → Point → Prop where
  | chainEdge (n : Nat) : Prior (chain (n+1)) (chain n)
  | guardToZero : Prior guard (chain 0)
  | oneToGuard : Prior (chain 1) guard

def rank : Point → Nat
  | chain n => n+n
  | Point.guard => 1

theorem strict_prior {p q : Point} (h : Prior p q) :
    rank q < rank p := by
  cases h with
  | chainEdge n =>
    change n+n < (n+1)+(n+1)
    exact Nat.lt_trans (Nat.add_lt_add_right (Nat.lt_succ_self n) n) (Nat.add_lt_add_left (Nat.lt_succ_self n) (n+1))
  | guardToZero => decide
  | oneToGuard => decide

inductive Path : Point → Point → Prop where
  | edge {p q} : Prior p q → Path p q
  | comp {p q r} : Path p q → Path q r → Path p r

theorem strict_path {p q : Point} (h : Path p q) :
    rank q < rank p := by
  induction h with
  | edge h => exact strict_prior h
  | comp h₁ h₂ ih₁ ih₂ => exact Nat.lt_trans ih₂ ih₁

theorem acyclic (p : Point) : ¬ Path p p := by
  intro h
  have bad := strict_path h
  exact Nat.lt_irrefl _ bad

theorem every_point_has_source (p : Point) :
    ∃ q, Prior q p := by
  cases p with
  | chain n => exact ⟨chain (n+1), Prior.chainEdge n⟩
  | guard => exact ⟨chain 1, Prior.oneToGuard⟩

theorem bool_and_true (a b : Bool) : (a && b) = true ↔ a = true ∧ b = true := by
  cases a with
  | false =>
    cases b <;> constructor
    all_goals intro h
    all_goals first | contradiction | cases h.1
  | true =>
    cases b with
    | false =>
      constructor
      · intro h
        contradiction
      · intro h
        exact h.2
    | true =>
      exact ⟨fun _ => ⟨rfl,rfl⟩, fun _ => rfl⟩

-- Each local law is checked directly from its own source occurrences.
theorem zero_criterion (s : Profile) (c : Coherent s) :
    Licensed s (chain 0) accept ↔ H s (chain 1) ∧ H s Point.guard := by
  constructor
  · intro hp
    change (s (chain 1) && s Point.guard) = true at hp
    have hp' := (bool_and_true _ _).mp hp
    exact ⟨(right_iff_flag s c (chain 1)).mpr hp'.1,
           (right_iff_flag s c Point.guard).mpr hp'.2⟩
  · intro hp
    have h₁ := (right_iff_flag s c (chain 1)).mp hp.1
    have hg := (right_iff_flag s c Point.guard).mp hp.2
    change (s (chain 1) && s Point.guard) = true
    exact (bool_and_true _ _).mpr ⟨h₁,hg⟩

theorem tail_criterion (s : Profile) (c : Coherent s) (n : Nat) :
    Licensed s (chain (n+1)) accept ↔ H s (chain (n+2)) := by
  change s (chain (n+2)) = true ↔ H s (chain (n+2))
  exact (right_iff_flag s c (chain (n+2))).symm

theorem guard_criterion (s : Profile) (c : Coherent s) :
    Licensed s Point.guard accept ↔ H s (chain 1) := by
  change s (chain 1) = true ↔ H s (chain 1)
  exact (right_iff_flag s c (chain 1)).symm

theorem source_rights_equiv (s : Profile) (c : Coherent s) (p : Point) :
    Licensed s p accept ↔ ∀ q, Prior q p → H s q := by
  cases p with
  | chain n =>
    cases n with
    | zero =>
      constructor
      · intro hp q hq
        have h := (zero_criterion s c).mp hp
        cases hq with
        | chainEdge _ => exact h.1
        | guardToZero => exact h.2
      · intro h
        exact (zero_criterion s c).mpr ⟨h _ (Prior.chainEdge 0),h _ Prior.guardToZero⟩
    | succ n =>
      constructor
      · intro hp q hq
        cases hq with
        | chainEdge _ => exact (tail_criterion s c n).mp hp
      · intro h
        exact (tail_criterion s c n).mpr (h _ (Prior.chainEdge (n+1)))
  | guard =>
    constructor
    · intro hp q hq
      cases hq with
      | oneToGuard => exact (guard_criterion s c).mp hp
    · intro h
      exact (guard_criterion s c).mpr (h _ Prior.oneToGuard)

-- The required field-admission witness is a local operated source right,
-- and does not introduce an additional independent source.
theorem local_admission_from_sources (s : Profile) (p : Point)
    (h : ∀ q, Prior q p → H s q) : Admitted s := by
  cases p with
  | chain n => exact ⟨n+1,h _ (Prior.chainEdge n)⟩
  | guard => exact ⟨1,h _ Prior.oneToGuard⟩

theorem local_law_preserves_right (s : Profile) (c : Coherent s) (p : Point)
    (h : ∀ q, Prior q p → H s q) : H s p :=
  (right_iff_license s p).mpr ((source_rights_equiv s c p).mpr h)

-- The same content at different chain occurrences has an independent proof.
-- Merely having that proof does not assign a right at a source position.
def TruthContent : Prop := ∃ n : Nat, n = 0

def Content (s : Profile) : Point → Prop
  | chain _ => TruthContent
  | Point.guard => ∃ n, H s (chain n)

theorem content_available : TruthContent := ⟨0, rfl⟩

theorem chain_content_identity (s : Profile) (m n : Nat) :
    Content s (chain m) ↔ Content s (chain n) := Iff.rfl

-- An actual grant has both the normative source criterion and the operative
-- proof-bearing input contents; the guard witness is produced from H(1).
theorem content_from_sources (s : Profile) (p : Point)
    (hr : ∀ q, Prior q p → H s q)
    (hc : ∀ q, Prior q p → Content s q) : Content s p := by
  cases p with
  | chain n =>
    exact hc (chain (n+1)) (Prior.chainEdge n)
  | guard =>
    exact ⟨1, hr (chain 1) Prior.oneToGuard⟩

def ActualGrant (s : Profile) (p : Point) : Prop :=
  Admitted s ∧
  (∀ q, Prior q p → H s q) ∧
  (∀ q, Prior q p → Content s q) ∧
  Licensed s p accept ∧ Content s p

theorem grant_from_actual_sources (s : Profile) (c : Coherent s)
    (p : Point) (ad : Admitted s)
    (hr : ∀ q, Prior q p → H s q)
    (hc : ∀ q, Prior q p → Content s q) : ActualGrant s p := by
  exact ⟨ad, hr, hc, (source_rights_equiv s c p).mpr hr,
    content_from_sources s p hr hc⟩

theorem grant_with_local_admission (s : Profile) (c : Coherent s) (p : Point)
    (hr : ∀ q, Prior q p → H s q)
    (hc : ∀ q, Prior q p → Content s q) : ActualGrant s p :=
  grant_from_actual_sources s c p (local_admission_from_sources s p hr) hr hc

-- Its existence in the metalanguage is not a separate grant law in the model.
-- Constructively, chain content is copied at the designated prior occurrence.
theorem local_identity_uses_prior (s : Profile) (n : Nat)
    (x : Content s (chain (n+1))) : Content s (chain n) := x

theorem guard_content_uses_prior (s : Profile) (h : H s (chain 1)) :
    Content s Point.guard := ⟨1,h⟩

theorem operative_source_required (s : Profile) (p q : Point)
    (prior : Prior q p) (missing : ¬ H s q) :
    ¬ ActualGrant s p := by
  intro grant
  exact missing (grant.2.1 q prior)

theorem actual_grant_gives_right_and_content (s : Profile) (p : Point)
    (g : ActualGrant s p) : H s p ∧ Content s p :=
  ⟨(right_iff_license s p).mpr g.2.2.2.1, g.2.2.2.2⟩

def positive : Profile := fun _ => true
def zero : Profile := fun _ => false

theorem positive_coherent : Coherent positive := by
  intro p
  cases p with
  | guard => rfl
  | chain n => cases n <;> rfl

theorem zero_coherent : Coherent zero := by
  intro p
  cases p with
  | guard => rfl
  | chain n => cases n <;> rfl

theorem positive_right (p : Point) : H positive p :=
  (right_iff_flag positive positive_coherent p).mpr rfl

theorem positive_admitted : Admitted positive := ⟨1, positive_right (chain 1)⟩

theorem positive_content (p : Point) : Content positive p := by
  cases p with
  | chain n => exact content_available
  | guard => exact positive_admitted

theorem positive_all_grants (p : Point) : ActualGrant positive p :=
  grant_with_local_admission positive positive_coherent p
    (fun q _ => positive_right q) (fun q _ => positive_content q)

theorem positive_actual_guard_witness : Content positive guard :=
  content_from_sources positive guard
    (fun q _ => positive_right q) (fun q _ => positive_content q)

def Root (s : Profile) (p : Point) : Prop :=
  H s p ∧ ∀ q, Prior q p → ¬ H s q

theorem positive_has_no_root (p : Point) : ¬ Root positive p := by
  intro h
  obtain ⟨q, prior⟩ := every_point_has_source p
  exact (h.2 q prior) (positive_right q)

theorem zero_no_right (p : Point) : ¬ H zero p := by
  intro hp
  have h := (right_iff_flag zero zero_coherent p).mp hp
  contradiction

theorem zero_not_admitted : ¬ Admitted zero := by
  rintro ⟨n, hn⟩
  exact zero_no_right (chain n) hn

theorem zero_truth_without_right (n : Nat) :
    Content zero (chain n) ∧ ¬ H zero (chain n) :=
  ⟨content_available, zero_no_right (chain n)⟩

theorem zero_local_law_valid (p : Point) :
    Licensed zero p accept ↔ ∀ q, Prior q p → H zero q :=
  source_rights_equiv zero zero_coherent p

theorem all_admitted_have_target (s : Profile) (c : Coherent s)
    (a : Admitted s) : H s (chain 0) :=
  all_rights_of_admitted s c a (chain 0)

theorem robust_target_with_rootless_actual_grants :
    (∀ s, Coherent s → Admitted s → H s (chain 0)) ∧
    Coherent positive ∧ Admitted positive ∧
    (∀ p, ActualGrant positive p) ∧
    (∀ p, ¬ Root positive p) ∧
    (∀ p, ¬ Path p p) :=
  ⟨all_admitted_have_target, positive_coherent, positive_admitted,
    positive_all_grants, positive_has_no_root, acyclic⟩

theorem context_selection_not_uniform_zero :
    Coherent zero ∧ ¬ Admitted zero ∧
    (∀ p, ¬ H zero p) :=
  ⟨zero_coherent, zero_not_admitted, zero_no_right⟩

end D2Q5M8

#print axioms D2Q5M8.right_iff_license
#print axioms D2Q5M8.right_iff_flag
#print axioms D2Q5M8.license_excludes_reject
#print axioms D2Q5M8.accept_excludes_suspend
#print axioms D2Q5M8.flag_tail
#print axioms D2Q5M8.flag_guard
#print axioms D2Q5M8.flag_zero
#print axioms D2Q5M8.all_flags_agree
#print axioms D2Q5M8.all_rights_of_admitted
#print axioms D2Q5M8.admitted_of_right
#print axioms D2Q5M8.strict_prior
#print axioms D2Q5M8.strict_path
#print axioms D2Q5M8.acyclic
#print axioms D2Q5M8.every_point_has_source
#print axioms D2Q5M8.bool_and_true
#print axioms D2Q5M8.zero_criterion
#print axioms D2Q5M8.tail_criterion
#print axioms D2Q5M8.guard_criterion
#print axioms D2Q5M8.local_admission_from_sources
#print axioms D2Q5M8.local_law_preserves_right
#print axioms D2Q5M8.grant_with_local_admission
#print axioms D2Q5M8.local_identity_uses_prior
#print axioms D2Q5M8.guard_content_uses_prior
#print axioms D2Q5M8.source_rights_equiv
#print axioms D2Q5M8.content_available
#print axioms D2Q5M8.chain_content_identity
#print axioms D2Q5M8.content_from_sources
#print axioms D2Q5M8.grant_from_actual_sources
#print axioms D2Q5M8.operative_source_required
#print axioms D2Q5M8.actual_grant_gives_right_and_content
#print axioms D2Q5M8.positive_coherent
#print axioms D2Q5M8.zero_coherent
#print axioms D2Q5M8.positive_right
#print axioms D2Q5M8.positive_admitted
#print axioms D2Q5M8.positive_content
#print axioms D2Q5M8.positive_all_grants
#print axioms D2Q5M8.positive_actual_guard_witness
#print axioms D2Q5M8.positive_has_no_root
#print axioms D2Q5M8.zero_no_right
#print axioms D2Q5M8.zero_not_admitted
#print axioms D2Q5M8.zero_truth_without_right
#print axioms D2Q5M8.zero_local_law_valid
#print axioms D2Q5M8.all_admitted_have_target
#print axioms D2Q5M8.robust_target_with_rootless_actual_grants
#print axioms D2Q5M8.context_selection_not_uniform_zero
