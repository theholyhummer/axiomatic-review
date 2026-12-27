namespace W31SimultaneousAudit
inductive Receiver where | h
inductive Instant where | now
def FirstReceiver (x : Receiver) : Prop := x = Receiver.h
def Actual (_r : Receiver) (_t : Instant) (_n : Nat) : Prop := True
def Target (act target : Nat) : Prop := act = target
def Determinate (n : Nat) : Prop :=
  Target n n ∧ ∀ m, Target n m → m = n
def SameInstant (_n _m : Nat) : Prop := True
def SameField (_n _m : Nat) : Prop := True
def ActualAtSameReceiver (n : Nat) : Prop :=
  Actual Receiver.h Instant.now n

theorem singleFirstReceiver : ∀ r : Receiver, FirstReceiver r := by
  intro r
  cases r
  rfl
theorem allJointlyActualDeterminate :
    ∀ n, ActualAtSameReceiver n ∧ Determinate n := by
  intro n
  exact ⟨True.intro, rfl, fun m h => h.symm⟩
theorem allInOneInstantOneField :
    ∀ n m, SameInstant n m ∧ SameField n m := fun _ _ => ⟨True.intro, True.intro⟩
theorem jointActualDomainWithoutFiniteNumericalBound :
    (∀ n, ActualAtSameReceiver n ∧ Determinate n) ∧
    (∀ bound, ∃ n, ActualAtSameReceiver n ∧ bound < n) :=
  ⟨allJointlyActualDeterminate,
    fun bound => ⟨bound+1, True.intro, Nat.lt_succ_self bound⟩⟩
-- All acts have first local source, not a recursive regress of acts.
inductive Source where | root | act (n : Nat)
def StrictGround (x y : Source) : Prop :=
  x = Source.root ∧ ∃ n, y = Source.act n
theorem everyActRooted :
    ∀ n, StrictGround Source.root (Source.act n) :=
  fun n => ⟨rfl, n,rfl⟩
theorem noStrictSelfGround : ∀ x, ¬ StrictGround x x := by
  intro x h
  cases x with
  | root =>
    obtain ⟨n, eq⟩ := h.2
    exact Source.noConfusion eq
  | act n => exact Source.noConfusion h.1

-- Precise additional proposition would suffice, if actually derived:
-- actual joint domain has an injection into a finite initial segment.
-- Here actual domain has unbounded assigned natural labels; an explicit
-- numerical bound on every label contradicts its presence.
theorem explicitFiniteBoundRefutesJointDomain
    (bound : Nat) (bounded : ∀ n, ActualAtSameReceiver n → n ≤ bound) : False :=
  Nat.not_succ_le_self bound (bounded (bound+1) True.intro)
def listBound : List Nat → Nat
  | [] => 0
  | x :: xs => x + listBound xs
theorem memberLeBound (n : Nat) (xs : List Nat) (h : n ∈ xs) :
    n ≤ listBound xs := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    cases h with
    | head => exact Nat.le_add_right _ _
    | tail _ ht => exact Nat.le_trans (ih ht) (Nat.le_add_left _ _)
theorem noFiniteListContainsActualDomain (xs : List Nat) :
    ∃ n, ActualAtSameReceiver n ∧ n ∉ xs := by
  refine ⟨listBound xs + 1, True.intro, ?_⟩
  intro h
  exact Nat.not_succ_le_self _ (memberLeBound _ xs h)
end W31SimultaneousAudit
#print axioms W31SimultaneousAudit.singleFirstReceiver
#print axioms W31SimultaneousAudit.allJointlyActualDeterminate
#print axioms W31SimultaneousAudit.allInOneInstantOneField
#print axioms W31SimultaneousAudit.jointActualDomainWithoutFiniteNumericalBound
#print axioms W31SimultaneousAudit.everyActRooted
#print axioms W31SimultaneousAudit.noStrictSelfGround
#print axioms W31SimultaneousAudit.explicitFiniteBoundRefutesJointDomain
#print axioms W31SimultaneousAudit.memberLeBound
#print axioms W31SimultaneousAudit.noFiniteListContainsActualDomain
