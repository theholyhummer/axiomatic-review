import Lean
namespace D2M8Acquaintance

-- A factive law is a concrete relation, distinct from a judgement of it.
def ClaimContent (n : Nat) (w : Option Nat) : Prop :=
  match w with
  | none => True
  | some m => n+1 ≤ m
def LawContent (n : Nat) : Prop :=
  ∀ w, ClaimContent (n+1) w → ClaimContent n w

theorem law_fact (n : Nat) : LawContent n := by
  intro w hw
  cases w with
  | none => trivial
  | some m => exact Nat.le_trans (Nat.le_succ (n+1)) hw

theorem nonreverse (n : Nat) :
    ¬ (∀ w, ClaimContent n w → ClaimContent (n+1) w) := by
  intro h
  exact Nat.not_succ_le_self (n+1) (h (some (n+1)) (Nat.le_refl (n+1)))

-- Direct apprehension is a proof-relevant local witness. It is not a
-- propositional entitlement simply by being a direct factive witness.
structure FactToken (n : Nat) where
  witness : LawContent n
  identity : Nat
  exactId : identity = n

def AcqFact (n : Nat) : FactToken n := ⟨law_fact n,n,rfl⟩

structure ThoughtToken (n : Nat) where
  content : Prop
  exactContent : content = LawContent n

def AcqThought (n : Nat) : ThoughtToken n := ⟨LawContent n,rfl⟩

structure Triple (n : Nat) where
  fact : FactToken n
  thought : ThoughtToken n
  correspondence : thought.content = LawContent n

def triple (n : Nat) : Triple n := ⟨AcqFact n,AcqThought n,rfl⟩

theorem acquaintance_factive {n : Nat} (a : Triple n) : a.thought.content :=
  Eq.mpr a.correspondence a.fact.witness

theorem direct_law_operation {n : Nat} (a : Triple n) (w : Option Nat)
    (h : ClaimContent (n+1) w) : ClaimContent n w :=
  a.fact.witness w h

-- Abstract genuine normative criterion. In a fixed same-direction domain,
-- actual acceptance license and exclusion of rejection yield strict H.
structure Verdict where
  accept : Prop
  reject : Prop
def Strict (v : Verdict) : Prop := v.accept ∧ ¬ v.reject

theorem direct_positive_H (v : Verdict) (pa : v.accept) (nr : ¬ v.reject) :
    Strict v := ⟨pa,nr⟩

-- The three acts can be present even when a putative criterion has not
-- conferred strict normativity; this is not an argument against a theory
-- that independently establishes the joint positive normative criterion.
def RelationalOnly (_n : Nat) : Verdict := ⟨False,False⟩
theorem triple_not_self_licensing (n : Nat) :
    Nonempty (Triple n) ∧ ¬ Strict (RelationalOnly n) :=
  ⟨⟨triple n⟩,fun h => h.1⟩

-- Grant the strongest positive theory: each law's proposition has a
-- separately direct, strict positive H from its factual witness.
inductive Occ where
  | claim : Nat → Occ
  | law : Nat → Occ

def Admitted (w : Option Nat) : Prop := w = none

def Fit (p : Option Nat → Prop) : Prop := ∀ w, Admitted w → p w

def V : Occ → Verdict
 | .claim n => ⟨Fit (ClaimContent n), Fit (fun w => ¬ ClaimContent n w)⟩
 | .law n => ⟨LawContent n, ¬LawContent n⟩

def H (v : Occ) : Prop := Strict (V v)

theorem actual_claim_H (n : Nat) : H (.claim n) :=
by
  constructor
  · intro w hw
    change w = none at hw
    subst w
    trivial
  · intro hr
    exact hr none rfl True.intro

theorem actual_law_H (n : Nat) (a : Triple n) : H (.law n) :=
  ⟨a.fact.witness,fun h => h a.fact.witness⟩

theorem H_all (o : Occ) : H o := by
  cases o with
  | claim n => exact actual_claim_H n
  | law n => exact actual_law_H n (triple n)

-- A concrete objective law preserves the strict comparison under the
-- institutional semantic criterion. Source H is genuinely consumed.
theorem strict_law_transfer (n : Nat) (a : Triple n) :
    H (.claim (n+1)) → H (.claim n) := by
  intro h
  constructor
  · intro w hw
    exact direct_law_operation a w (h.1 w hw)
  · intro hr
    exact hr none rfl True.intro

-- Explicit mixed normative application spends the direct operation in the
-- acceptance output and the law right's normative exclusion in rejection.
theorem mixed_law_transfer (n : Nat) (a : Triple n) :
    H (.claim (n+1)) → H (.law n) → H (.claim n) := by
  intro hs hl
  constructor
  · intro w hw
    exact direct_law_operation a w (hs.1 w hw)
  · intro hr
    exact hl.2 (fun law => hr none rfl (law none (hs.1 none rfl)))

-- Two exact original receipts for same conclusion. The law witness itself
-- is used in both. Only mixed receives the meta-law's H as an extra
-- normative operand. Merely possessing that H is consistent with both.
inductive Form where
  | operationOnly
  | mixed

def Grant (m : Form) (rights : Occ → Prop) (n : Nat) : Prop :=
  match m with
  | .operationOnly => rights (.claim (n+1))
  | .mixed => rights (.claim (n+1)) ∧ rights (.law n)

def Edge (m : Form) (s t : Occ) : Prop :=
  ∃ n, t = .claim n ∧
    (s = .claim (n+1) ∨ (m = .mixed ∧ s = .law n))

def Root (m : Form) (t : Occ) : Prop :=
  H t ∧ ¬ ∃ s, Edge m s t ∧ H s

theorem actual_grant_operation (n : Nat) :
    Grant .operationOnly H n ∧ H (.claim n) := by
  exact ⟨actual_claim_H (n+1),strict_law_transfer n (triple n) (actual_claim_H (n+1))⟩

theorem actual_grant_mixed (n : Nat) :
    Grant .mixed H n ∧ H (.claim n) := by
  exact ⟨⟨actual_claim_H (n+1),actual_law_H n (triple n)⟩,
    mixed_law_transfer n (triple n) (actual_claim_H (n+1)) (actual_law_H n (triple n))⟩

theorem root_law (m : Form) (n : Nat) : Root m (.law n) := by
  refine ⟨actual_law_H n (triple n),?_⟩
  intro hh
  obtain ⟨s,⟨k,hk,_⟩,_⟩ := hh
  cases hk

theorem claim_has_prior (m : Form) (n : Nat) :
    ∃ s, Edge m s (.claim n) ∧ H s :=
  ⟨.claim (n+1),⟨n,rfl,Or.inl rfl⟩,actual_claim_H (n+1)⟩

theorem no_root_claim (m : Form) (n : Nat) : ¬ Root m (.claim n) :=
  fun h => h.2 (claim_has_prior m n)

theorem actual_law_H_not_edge (n : Nat) :
    H (.law n) ∧ ¬ Edge .operationOnly (.law n) (.claim n) := by
  refine ⟨actual_law_H n (triple n),?_⟩
  intro h
  obtain ⟨k,_,hh⟩ := h
  cases hh with
  | inl h => cases h
  | inr h => cases h.1

theorem law_H_is_edge_when_mixed (n : Nat) :
    Edge .mixed (.law n) (.claim n) :=
  ⟨n,rfl,Or.inr ⟨rfl,rfl⟩⟩

-- This distinction is source-attribution, not global semantic recertification.
theorem operation_attribution_independent (r : Occ → Prop) (n : Nat)
    (h : r (.claim (n+1))) : Grant .operationOnly r n := h

theorem mixed_attribution_loses_law (r : Occ → Prop) (n : Nat)
    (h : ¬ r (.law n)) : ¬ Grant .mixed r n := fun hg => h hg.2

theorem mixed_attribution_loses_premise (r : Occ → Prop) (n : Nat)
    (h : ¬ r (.claim (n+1))) : ¬ Grant .mixed r n := fun hg => h hg.1

inductive Path {I : Type} (e : I → I → Prop) : I → I → Prop where
  | self (x) : Path e x x
  | step {a b c} : Path e a b → e b c → Path e a c

theorem operation_edge_claim_source {s t : Occ} (h : Edge .operationOnly s t) :
    ∃ n, s = .claim n := by
  obtain ⟨k,_,hs⟩ := h
  cases hs with
  | inl h => exact ⟨k+1,h⟩
  | inr h => cases h.1

theorem operation_path_to_claim {s t : Occ}
    (hp : Path (Edge .operationOnly) s t) (ht : ∃ n, t = .claim n) :
    ∃ n, s = .claim n := by
  induction hp with
  | self => exact ht
  | step p h ih => exact ih (operation_edge_claim_source h)

theorem operation_no_connected_root (n : Nat) :
    ¬ ∃ a, Root .operationOnly a ∧ Path (Edge .operationOnly) a (.claim n) := by
  intro hh
  obtain ⟨a,ha,hp⟩ := hh
  obtain ⟨k,hk⟩ := operation_path_to_claim hp ⟨n,rfl⟩
  subst a
  exact no_root_claim .operationOnly k ha

theorem mixed_connected_root (n : Nat) :
    ∃ a, Root .mixed a ∧ Path (Edge .mixed) a (.claim n) :=
  ⟨.law n,root_law .mixed n,Path.step (Path.self _) (law_H_is_edge_when_mixed n)⟩

-- General sufficient constructive route. The branch is the actual grant
-- classification, not excluded middle over roots. A law may be identified
-- by any verified source-free direct positive proof; universality requires
-- the actual source role of that law's right in each non-direct grant.
def IsRoot {I : Type} (r : I → Prop) (e : I → I → Prop) (x : I) : Prop :=
  r x ∧ ¬ ∃ y, e y x ∧ r y

inductive Receipt {I : Type} (r : I → Prop) (e : I → I → Prop) (t : I) : Type where
  | direct : IsRoot r e t → Receipt r e t
  | lawRight (l : I) : IsRoot r e l → e l t → Receipt r e t

theorem root_from_exact_receipt {I : Type} (r : I → Prop) (e : I → I → Prop)
    (t : I) (g : Receipt r e t) :
    ∃ a, IsRoot r e a ∧ Path e a t := by
  cases g with
  | direct h => exact ⟨t,h,Path.self t⟩
  | lawRight l h he => exact ⟨l,h,Path.step (Path.self l) he⟩

theorem whole_from_actual_receipts {I : Type} (r : I → Prop) (e : I → I → Prop)
    (used : I → Prop)
    (real : ∀ t, used t → r t)
    (receipts : ∀ t, used t → r t → Nonempty (Receipt r e t)) :
    ∀ t, used t → ∃ a, IsRoot r e a ∧ Path e a t := by
  intro t ht
  obtain ⟨g⟩ := receipts t ht (real t ht)
  exact root_from_exact_receipt r e t g

-- Q4/M6 condition route: a normative source condition is a right actually
-- working in establishing the law's condition, not merely a fact on which
-- the operation depends. The operative edge rule is the exact N classification.
theorem root_from_normative_condition {I : Type} (r : I → Prop)
    (e condition : I → I → Prop) (l t : I)
    (hl : r l) (independent : ¬ ∃ j, e j l ∧ r j)
    (usedRightInCondition : condition l t)
    (conditionEdge : ∀ s u, condition s u → r s → e s u) :
    ∃ a, IsRoot r e a ∧ Path e a t :=
  root_from_exact_receipt r e t
    (Receipt.lawRight l ⟨hl,independent⟩
      (conditionEdge l t usedRightInCondition hl))

theorem whole_from_actual_norm_conditions {I : Type} (r : I → Prop)
    (e condition : I → I → Prop) (used : I → Prop)
    (conditionEdge : ∀ s u, condition s u → r s → e s u)
    (casesActual : ∀ t, used t →
      IsRoot r e t ∨ (∃ l, r l ∧ (¬ ∃ j, e j l ∧ r j) ∧ condition l t)) :
    ∀ t, used t → ∃ a, IsRoot r e a ∧ Path e a t := by
  intro t ht
  cases casesActual t ht with
  | inl h => exact root_from_exact_receipt r e t (Receipt.direct h)
  | inr h =>
    obtain ⟨l,hl,hi,hc⟩ := h
    exact root_from_normative_condition r e condition l t hl hi hc conditionEdge

#print axioms law_fact
#print axioms nonreverse
#print axioms acquaintance_factive
#print axioms direct_law_operation
#print axioms direct_positive_H
#print axioms triple_not_self_licensing
#print axioms actual_claim_H
#print axioms actual_law_H
#print axioms H_all
#print axioms strict_law_transfer
#print axioms mixed_law_transfer
#print axioms actual_grant_operation
#print axioms actual_grant_mixed
#print axioms root_law
#print axioms claim_has_prior
#print axioms no_root_claim
#print axioms actual_law_H_not_edge
#print axioms law_H_is_edge_when_mixed
#print axioms operation_attribution_independent
#print axioms mixed_attribution_loses_law
#print axioms mixed_attribution_loses_premise
#print axioms operation_edge_claim_source
#print axioms operation_path_to_claim
#print axioms operation_no_connected_root
#print axioms mixed_connected_root
#print axioms root_from_exact_receipt
#print axioms whole_from_actual_receipts
#print axioms root_from_normative_condition
#print axioms whole_from_actual_norm_conditions
end D2M8Acquaintance
