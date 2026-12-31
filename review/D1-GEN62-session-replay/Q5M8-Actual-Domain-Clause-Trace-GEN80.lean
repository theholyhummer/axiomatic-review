import Lean

universe u
namespace DomainClauseTrace

inductive Path {N : Type u} (E : N → N → Prop) : N → N → Prop
| nil (a : N) : Path E a a
| snoc {a b c : N} : Path E a b → E b c → Path E a c

def Reach {N : Type u} (A : N → Prop) (E : N → N → Prop) (x : N) : Prop :=
  ∃ a, A a ∧ Path E a x

theorem rootReach {N : Type u} {A : N → Prop} {E : N → N → Prop}
    {x : N} (hx : A x) : Reach A E x :=
  ⟨x, hx, Path.nil x⟩

theorem reachClosed {N : Type u} {A : N → Prop} {E : N → N → Prop}
    {x y : N} (hx : Reach A E x) (e : E x y) : Reach A E y :=
  match hx with
  | ⟨a, ha, p⟩ => ⟨a, ha, Path.snoc p e⟩

theorem reachActual {N : Type u} {A H : N → Prop} {E : N → N → Prop}
    (rootActual : ∀ x, A x → H x)
    (selectedActual : ∀ x y, E x y → H y)
    {x : N} (hx : Reach A E x) : H x := by
  rcases hx with ⟨a,ha,p⟩
  cases p with
  | nil => exact rootActual _ ha
  | snoc _ e => exact selectedActual _ _ e

-- Background is evaluated on unchanged non-right matter only.
-- Source sets can have arbitrary cardinality, not necessarily finite.
-- A negative head forbids a simultaneous configuration.
structure Clause (N : Type u) where
  background : Prop
  inputs : N → Prop
  head : Option N

def Preserves {N : Type u} (v : N → Prop) (c : Clause N) : Prop :=
  c.background → (∀ x, c.inputs x → v x) →
  match c.head with
  | some y => v y
  | none => False

-- This is the exact additional bridge, NOT a fact of bare syntax or
-- of domain membership. A positive domain requirement has a warrant
-- source already in the ACTUAL selected grant graph.
def Traced {N : Type u} (A : N → Prop) (E : N → N → Prop) (c : Clause N) : Prop :=
  ∀ y, c.head = some y → c.background →
    A y ∨ ∃ x, c.inputs x ∧ E x y

theorem preserveTracedClause {N : Type u} {A H : N → Prop} {E : N → N → Prop}
    (rootActual : ∀ x, A x → H x) (selectedActual : ∀ x y, E x y → H y)
    (c : Clause N) (actual : Preserves H c) (trace : Traced A E c) :
    Preserves (Reach A E) c := by
  intro bg inReach
  cases eqn : c.head with
  | none =>
      have af : match c.head with | some y => H y | none => False :=
        actual bg (fun x h => reachActual rootActual selectedActual (inReach x h))
      rw [eqn] at af
      exact af
  | some y =>
      rcases trace y eqn bg with ar | ⟨x, xi, xy⟩
      · exact rootReach ar
      · exact reachClosed (inReach x xi) xy

-- Positive domain clauses plus forbidden configurations preserve Reach
-- when their positive consequences are actually traced.
theorem preserveTracedFamily {N : Type u} {I : Type} {A H : N → Prop} {E : N → N → Prop}
    (rootActual : ∀ x, A x → H x) (selectedActual : ∀ x y, E x y → H y)
    (cs : I → Clause N)
    (actual : ∀ i, Preserves H (cs i))
    (trace : ∀ i, Traced A E (cs i)) :
    ∀ i, Preserves (Reach A E) (cs i) :=
  fun i => preserveTracedClause rootActual selectedActual (cs i) (actual i) (trace i)

-- Put ALL actual domain and law conditions into the family. The goal
-- may have arbitrary actual source graph, including infinite chains.
-- If its completed warrant material is entailing on that field, the
-- root witness is extracted constructively; no DNE or graph finiteness.
theorem connectedRoot {N : Type u} {I : Type} {A H : N → Prop} {E : N → N → Prop}
    (rootActual : ∀ x, A x → H x) (selectedActual : ∀ x y, E x y → H y)
    (cs : I → Clause N) (actual : ∀ i, Preserves H (cs i))
    (trace : ∀ i, Traced A E (cs i))
    (goal : N) (entails : ∀ v : N → Prop, (∀ i, Preserves v (cs i)) → v goal) :
    ∃ a, A a ∧ Path E a goal :=
  entails (Reach A E) (preserveTracedFamily rootActual selectedActual cs actual trace)

-- Even a positive implication in the fixed domain need not be a
-- selected granting transfer. There is an unrelated actual root 0,
-- and actual selected transfer from n+2 to n+1, for all n.
def Ar (n : Nat) : Prop := n = 0
def Er (x y : Nat) : Prop := ∃ n, x = n+2 ∧ y = n+1
def Hr (_ : Nat) : Prop := True
def externalCondition : Clause Nat :=
  ⟨True, fun x => x = 0, some 1⟩

theorem fixedPositiveConditionActual : Preserves Hr externalCondition := by
  intro _ _
  exact True.intro

theorem noExitZero {x : Nat} (p : Path Er 0 x) : x = 0 := by
  induction p with
  | nil => rfl
  | @snoc b c prior edge ih =>
      rcases edge with ⟨n,hn,_⟩
      subst b
      exact False.elim (Nat.noConfusion hn)

theorem rootUnrelated : ¬ Reach Ar Er 1 := by
  intro r
  rcases r with ⟨a,ha,p⟩
  change a = 0 at ha
  subst a
  have h := noExitZero p
  exact Nat.noConfusion h

theorem fixedPositiveConditionRejectsReach : ¬ Preserves (Reach Ar Er) externalCondition := by
  intro ok
  apply rootUnrelated
  apply ok True.intro
  intro x hx
  change x = 0 at hx
  subst x
  exact rootReach rfl

theorem fixedPositiveConditionNotTraced : ¬ Traced Ar Er externalCondition := by
  intro t
  rcases t 1 rfl True.intro with h | ⟨x,hx,e⟩
  · change (1 : Nat) = 0 at h
    exact Nat.noConfusion h
  · change x = 0 at hx
    subst x
    rcases e with ⟨n,hn,_⟩
    exact Nat.noConfusion hn

theorem everyLocalConditionalPreservedByReach :
    ∀ n : Nat, Reach Ar Er (n+2) → Reach Ar Er (n+1) :=
  fun n h => reachClosed h ⟨n,rfl,rfl⟩

theorem fixedPositiveDomainPlusRootEntailsTarget (v : Nat → Prop)
    (keepRoot : v 0) (condition : Preserves v externalCondition) : v 1 :=
  condition True.intro (by intro x h; change x = 0 at h; subst x; exact keepRoot)

#print axioms rootReach
#print axioms reachClosed
#print axioms reachActual
#print axioms preserveTracedClause
#print axioms preserveTracedFamily
#print axioms connectedRoot
#print axioms fixedPositiveConditionActual
#print axioms noExitZero
#print axioms rootUnrelated
#print axioms fixedPositiveConditionRejectsReach
#print axioms fixedPositiveConditionNotTraced
#print axioms everyLocalConditionalPreservedByReach
#print axioms fixedPositiveDomainPlusRootEntailsTarget

end DomainClauseTrace