import Lean
namespace D2M8Evidence

abbrev W := Option Nat × Bool
abbrev P := W → Prop
abbrev Body := P → Prop

def actual : W := (none, true)
def K (p : P) : Prop := ∀ b : Bool, p (none, b)
def E : Body := K
def Models (e : Body) (w : W) : Prop := ∀ p, e p → p w
def Fit (e : Body) (p : P) : Prop := ∀ w, Models e w → p w
def Neg (p : P) : P := fun w => ¬p w
def J (p : P) : Prop := Fit E p
def Strict (e : Body) (p : P) : Prop := Fit e p ∧ ¬ Fit e (Neg p)
def H (p : P) : Prop := Strict E p
def Sat (e : Body) : Prop := ∃ w, Models e w
def Entails (p q : P) : Prop := ∀ w, p w → q w
def Sub (e f : Body) : Prop := ∀ p, e p → f p

theorem factive (p : P) (h : K p) : p actual := h true
theorem evidence_knowledge (p : P) : E p ↔ K p := Iff.rfl
theorem evidence_satisfiable : Sat E := ⟨actual, fun p hp => factive p hp⟩
theorem fit_equiv_K (p : P) : J p ↔ K p := by
  constructor
  · intro hj b
    exact hj (none,b) (fun r hr => hr b)
  · intro hk w hm
    exact hm p hk

theorem fit_mono {e f : Body} {p : P} (hs : Sub e f) (hf : Fit e p) :
    Fit f p := by
  intro w hw
  exact hf w (fun r hr => hw r (hs r hr))

theorem strict_from_fit {e : Body} {p : P} (hs : Sat e) (hf : Fit e p) :
    Strict e p := by
  refine ⟨hf, ?_⟩
  intro hn
  obtain ⟨w,hw⟩ := hs
  exact hn w hw (hf w hw)

theorem strict_equiv_K (p : P) : H p ↔ K p := by
  constructor
  · intro hh
    exact (fit_equiv_K p).mp hh.1
  · intro hk
    exact strict_from_fit evidence_satisfiable ((fit_equiv_K p).mpr hk)

theorem strict_transfer {e : Body} {p q : P} (hs : Sat e)
    (hp : Strict e p) (law : Entails p q) : Strict e q :=
  strict_from_fit hs (fun w hw => law w (hp.1 w hw))

def threshold (n : Nat) : P := fun w =>
  match w.1 with
  | none => True
  | some m => n+1 ≤ m

theorem known_threshold (n : Nat) : K (threshold n) := by intro b; trivial
theorem right_threshold (n : Nat) : H (threshold n) :=
  (strict_equiv_K _).mpr (known_threshold n)

theorem strict_entailment (n : Nat) : Entails (threshold (n+1)) (threshold n) := by
  intro w hw
  rcases w with ⟨m,b⟩
  cases m with
  | none => trivial
  | some m => exact Nat.le_trans (Nat.le_succ (n+1)) hw

theorem no_reverse (n : Nat) : ¬ Entails (threshold n) (threshold (n+1)) := by
  intro h
  have hbad : n+1+1 ≤ n+1 := h (some (n+1),true) (Nat.le_refl (n+1))
  exact Nat.not_succ_le_self (n+1) hbad

theorem next_distinct (n : Nat) : threshold n ≠ threshold (n+1) := by
  intro h
  apply no_reverse n
  intro w hw
  simpa only [←h] using hw

theorem next_next_distinct (n : Nat) : threshold (n+2) ≠ threshold (n+1) :=
  fun h => next_distinct (n+1) h.symm

def hidden : P := fun w => w.2 = true
theorem truth_not_K : hidden actual ∧ ¬ K hidden := by
  refine ⟨rfl, ?_⟩
  intro hk
  have h : false = true := hk false
  cases h

def Singleton (p : P) : Body := fun r => r = p
def Used (n : Nat) : Body := Singleton (threshold (n+1))
def Alt (n : Nat) : Body := Singleton (threshold (n+2))
def Basing (n : Nat) (e : Body) : Prop := ∀ r, e r ↔ Used n r
def Bel (n : Nat) : Prop := K (threshold n)
def WF (n : Nat) : Prop :=
  Bel n ∧ J (threshold n) ∧
    ∃ e : Body, Basing n e ∧ Sub e E ∧ Fit e (threshold n) ∧
      ∀ f : Body, Sub e f → Sub f E → Fit f (threshold n)

theorem used_known (n : Nat) : Sub (Used n) E := by
  intro p hp
  change p = threshold (n+1) at hp
  cases hp
  exact known_threshold (n+1)

theorem used_fits (n : Nat) : Fit (Used n) (threshold n) := by
  intro w hw
  exact strict_entailment n w (hw (threshold (n+1)) rfl)

theorem actual_WF (n : Nat) : WF n := by
  refine ⟨known_threshold n, (fit_equiv_K _).mpr (known_threshold n),
    Used n, (fun _ => Iff.rfl), used_known n, used_fits n, ?_⟩
  intro f hsub _
  exact fit_mono hsub (used_fits n)

theorem actual_source_excludes_target (n : Nat) : ¬ Used n (threshold n) :=
  next_distinct n

theorem empty_does_not_fit (n : Nat) : ¬ Fit (fun _ => False) (threshold n) := by
  intro h
  have hh : n+1 ≤ 0 := h (some 0,true) (fun r hr => False.elim hr)
  exact Nat.not_succ_le_zero n hh

theorem alternative_known (n : Nat) : Sub (Alt n) E := by
  intro r hr
  change r = threshold (n+2) at hr
  cases hr
  exact known_threshold (n+2)

theorem alternative_fits (n : Nat) : Fit (Alt n) (threshold n) := by
  intro w hw
  exact strict_entailment n w
    (strict_entailment (n+1) w (hw (threshold (n+2)) rfl))

theorem alternative_not_used (n : Nat) : ¬ Basing n (Alt n) := by
  intro h
  have hh := (h (threshold (n+2))).mp rfl
  exact next_next_distinct n hh

def RightAt (n : Nat) : Prop := H (threshold n)
def N (src tgt : Nat) : Prop := src = tgt+1
def A (n : Nat) : Prop := RightAt n ∧ ¬ ∃ s, N s n ∧ RightAt s

theorem actual_N_transfer (s t : Nat) (hn : N s t) :
    RightAt s → RightAt t := by
  intro hs
  change s = t+1 at hn
  subst s
  exact strict_transfer evidence_satisfiable hs (strict_entailment t)

theorem actual_source_right (t : Nat) : ∃ s, N s t ∧ RightAt s :=
  ⟨t+1,rfl,right_threshold (t+1)⟩

theorem actual_every_target (n : Nat) :
    RightAt n ∧ WF n ∧ ∃ s, N s n ∧ RightAt s :=
  ⟨right_threshold n, actual_WF n, actual_source_right n⟩

theorem strictly_prior (s t : Nat) (hN : N s t) : t < s := by
  change s = t+1 at hN
  subst s
  exact Nat.lt_succ_self t

theorem no_A (n : Nat) : ¬ A n := fun h => h.2 (actual_source_right n)

inductive Path (edge : Nat → Nat → Prop) : Nat → Nat → Prop where
  | self (n) : Path edge n n
  | step {a b c} : Path edge a b → edge b c → Path edge a c

theorem no_connected_A (t : Nat) : ¬ ∃ a, A a ∧ Path N a t :=
  fun h => let ⟨a,ha,_⟩ := h; no_A a ha

theorem no_cycle_in_path (s t : Nat) (h : Path N s t) : t ≤ s := by
  induction h with
  | self => exact Nat.le_refl _
  | step hp hn ih =>
    exact Nat.le_trans (Nat.le_of_lt (strictly_prior _ _ hn)) ih

theorem strict_cycle_impossible (s t : Nat) (h1 : N s t) (h2 : Path N t s) : False :=
  Nat.not_lt_of_ge (no_cycle_in_path t s h2) (strictly_prior s t h1)

-- Source-role test: an alternative justified evidence item is not receipt of
-- the actual basis. A grant from the latter carries the prior positive right.
def GrantFrom (rights : Nat → Prop) (t : Nat) : Prop := rights (t+1)
theorem receipt_exact (rights : Nat → Prop) (t : Nat) :
    GrantFrom rights t ↔ rights (t+1) := Iff.rfl
theorem actual_receipt (t : Nat) : GrantFrom RightAt t := right_threshold (t+1)
theorem withholding_receipt (rights : Nat → Prop) (t : Nat)
    (h : ¬ rights (t+1)) : ¬ GrantFrom rights t := h

-- A strong knowledge-as-right bridge is a value-preserving condition, rather
-- than a neutral fact to retain across rights comparisons.
theorem K_lock_is_H_lock {I : Type} (k0 k1 h0 h1 : I → Prop)
    (b0 : ∀ i, k0 i ↔ h0 i) (b1 : ∀ i, k1 i ↔ h1 i)
    (lock : ∀ i, k0 i ↔ k1 i) : ∀ i, h0 i ↔ h1 i := by
  intro i
  exact (b0 i).symm.trans ((lock i).trans (b1 i))

-- Positive sufficient gate at an actual occurrence, with a positive objective
-- permission and prohibition of competing rejection, and source exclusion.
def DirectRoot {I : Type} (right : I → Prop) (edge : I → I → Prop)
    (i : I) : Prop := right i ∧ ¬ ∃ j, edge j i ∧ right j

theorem positive_direct_fit_gate {I : Type} (right : I → Prop)
    (edge : I → I → Prop) (p : I → P) (i : I) (e : Body)
    (actualBasis : Sat e) (objectiveFit : Fit e (p i))
    (realGrant : Strict e (p i) → right i)
    (sourceFree : ¬ ∃ j, edge j i ∧ right j) :
    DirectRoot right edge i :=
  ⟨realGrant (strict_from_fit actualBasis objectiveFit),sourceFree⟩

-- Exact weakest role bridge when evidence produces a positive strict right at
-- a source-free occurrence actually connected to target.
inductive Reach {I : Type} (edge : I → I → Prop) : I → I → Prop where
  | self (i) : Reach edge i i
  | step {a b c} : Reach edge a b → edge b c → Reach edge a c

theorem positive_network_fit_gate {I : Type} (right : I → Prop)
    (edge : I → I → Prop) (p : I → P) (t : I)
    (w : ∃ i, ∃ e : Body, Sat e ∧ Fit e (p i) ∧
      (Strict e (p i) → right i) ∧
      (¬ ∃ j, edge j i ∧ right j) ∧ Reach edge i t) :
    ∃ i, DirectRoot right edge i ∧ Reach edge i t := by
  obtain ⟨i,e,hs,hfit,hgrant,hfree,hreach⟩ := w
  exact ⟨i,positive_direct_fit_gate right edge p i e hs hfit hgrant hfree,hreach⟩

#print axioms factive
#print axioms evidence_knowledge
#print axioms evidence_satisfiable
#print axioms fit_equiv_K
#print axioms fit_mono
#print axioms strict_from_fit
#print axioms strict_equiv_K
#print axioms strict_transfer
#print axioms known_threshold
#print axioms right_threshold
#print axioms strict_entailment
#print axioms no_reverse
#print axioms next_distinct
#print axioms next_next_distinct
#print axioms truth_not_K
#print axioms used_known
#print axioms used_fits
#print axioms actual_WF
#print axioms actual_source_excludes_target
#print axioms empty_does_not_fit
#print axioms alternative_known
#print axioms alternative_fits
#print axioms alternative_not_used
#print axioms actual_N_transfer
#print axioms actual_source_right
#print axioms actual_every_target
#print axioms strictly_prior
#print axioms no_A
#print axioms no_connected_A
#print axioms no_cycle_in_path
#print axioms strict_cycle_impossible
#print axioms receipt_exact
#print axioms actual_receipt
#print axioms withholding_receipt
#print axioms K_lock_is_H_lock
#print axioms positive_direct_fit_gate
#print axioms positive_network_fit_gate
end D2M8Evidence
