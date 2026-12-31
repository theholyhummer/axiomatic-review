import Lean
namespace Q5M8DownwardRestrictions
universe u v w
variable {P : Type u} {K : Type v} {J : Type w}
abbrev Val (P : Type u) := P → Prop
def Subset (X Y : Val P) : Prop := ∀ p, X p → Y p

-- Positive transfer graph is actual active grant occurrences. Source
-- positions are nonempty for a transfer. Direct grants are separate.
inductive Connected (root : P → Prop) (edge : P → P → Prop) : P → Prop where
 | direct (p : P) : root p → Connected root edge p
 | follow {p q : P} : Connected root edge p → edge p q → Connected root edge q

inductive Path (edge : P → P → Prop) : P → P → Prop where
 | refl (p : P) : Path edge p p
 | append {p q r : P} : Path edge p q → edge q r → Path edge p r

theorem connectedWitness (root : P → Prop) (edge : P → P → Prop)
 {q : P} (b : Connected root edge q) :
 ∃ p, root p ∧ Path edge p q := by
 induction b with
 | direct p hr => exact ⟨p,hr,Path.refl p⟩
 | follow b e ih =>
   obtain ⟨a,hr,path⟩ := ih
   exact ⟨a,hr,Path.append path e⟩

def AllDirect (root : P → Prop) (V : Val P) : Prop := ∀ p, root p → V p
def AllTransfers (src : K → P → Prop) (dst : K → P) (V : Val P) : Prop :=
 ∀ k, (∀ p, src k p → V p) → V (dst k)
def Downward (D : Val P → Prop) : Prop :=
 ∀ X Y, Subset X Y → D Y → D X

theorem connectedSubsetActual
 (root : P → Prop) (edge : P → P → Prop) (A : Val P)
 (hroot : AllDirect root A)
 (actualEdgeTarget : ∀ p q, edge p q → A q) :
 Subset (Connected root edge) A := by
 intro p h
 cases h with
 | direct p hr => exact hroot p hr
 | follow _ e => exact actualEdgeTarget _ _ e

theorem BPreservesDirectAndTransfers
 (root : P → Prop) (src : K → P → Prop) (dst : K → P)
 (edge : P → P → Prop)
 (nonempty : ∀ k, ∃ p, src k p)
 (edges : ∀ k p, src k p → edge p (dst k)) :
 AllDirect root (Connected root edge) ∧
 AllTransfers src dst (Connected root edge) := by
 constructor
 · intro p hr; exact Connected.direct p hr
 · intro k hall
   obtain ⟨p,hp⟩ := nonempty k
   exact Connected.follow (hall p hp) (edges k p hp)

-- This theorem does not require all further admissibility conditions to
-- be Horn. Arbitrary downward-closed restrictions on actual right profiles
-- are preserved by B even if their form is not a transfer implication.
theorem M8UnderDownwardAdmissibility
 (root : P → Prop) (src : K → P → Prop) (dst : K → P)
 (edge : P → P → Prop) (A : Val P) (q : P)
 (D : Val P → Prop)
 (nonempty : ∀ k, ∃ p, src k p)
 (edges : ∀ k p, src k p → edge p (dst k))
 (hroot : AllDirect root A)
 (actualEdgeTarget : ∀ p q, edge p q → A q)
 (hadm : D A) (down : Downward D)
 (hbind : ∀ V, AllDirect root V → AllTransfers src dst V → D V → V q) :
 ∃ p, root p ∧ Path edge p q := by
 have hpres := BPreservesDirectAndTransfers root src dst edge nonempty edges
 have sub := connectedSubsetActual root edge A hroot actualEdgeTarget
 have db : D (Connected root edge) := down _ _ sub hadm
 exact connectedWitness root edge (hbind _ hpres.1 hpres.2 db)

-- Representative resource restriction: arbitrarily many groups of slots
-- are forbidden to be simultaneously active (not an input to a direct
-- grant). Removing rights cannot create a forbidden conjunction.
def ForbidJoint (F : J → P → Prop) (V : Val P) : Prop :=
 ∀ j, ¬ (∀ p, F j p → V p)

theorem forbidJointDownward (F : J → P → Prop) :
 Downward (ForbidJoint F) := by
 intro X Y sub hD j hx
 exact hD j (fun p hp => sub p (hx p hp))

theorem manyRestrictionsDownward (D : J → Val P → Prop)
 (h : ∀ j, Downward (D j)) :
 Downward (fun X => ∀ j, D j X) := by
 intro X Y sub hy j
 exact h j X Y sub (hy j)

-- A positive disjunctive membership condition cannot be treated as
-- downward-closed just because the local transfer rules are preserved.
def anyRight (V : Val Bool) : Prop := ∃ p, V p
theorem positiveDomainNotDownward : ¬ Downward anyRight := by
 intro h
 have sub : Subset (fun _ : Bool => False) (fun _ => True) :=
   fun _ _ => True.intro
 have y : anyRight (fun _ => True) := ⟨false,True.intro⟩
 obtain ⟨_,c⟩ := h _ _ sub y
 exact c
#print axioms connectedWitness
#print axioms connectedSubsetActual
#print axioms BPreservesDirectAndTransfers
#print axioms M8UnderDownwardAdmissibility
#print axioms forbidJointDownward
#print axioms manyRestrictionsDownward
#print axioms positiveDomainNotDownward
end Q5M8DownwardRestrictions
