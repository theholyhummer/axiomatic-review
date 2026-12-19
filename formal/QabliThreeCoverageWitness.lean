import Init
namespace T3FixedRefutations

inductive Resource where | full | lacking
inductive Item where | left | right
inductive Label where | unseen | inadmissible
inductive Seen : Item → Prop where | left : Seen .left | right : Seen .right
inductive Admitted : Item → Prop where | left : Admitted .left | right : Admitted .right

def checked : Resource → Item → Prop
  | .full, _ => True
  | .lacking, .left => True
  | .lacking, .right => False

def material (r : Resource) (x : Item) : Prop := Seen x ∧ Admitted x ∧ checked r x

def failure (_r : Resource) (b : Label) (x : Item) : Prop :=
  match b with
  | .unseen => ¬ Seen x
  | .inadmissible => ¬ Admitted x

def Refutations (r : Resource) : Prop := ∀ b x, ¬ failure r b x
def Coverage (r : Resource) : Prop := ∀ x, material r x ∨ ∃ b, failure r b x
def MaterialEverywhere (r : Resource) : Prop := ∀ x, material r x

theorem seen_every (x : Item) : Seen x := by
  cases x with
  | left => exact .left
  | right => exact .right

theorem admitted_every (x : Item) : Admitted x := by
  cases x with
  | left => exact .left
  | right => exact .right

theorem same_failure_formula (r r' : Resource) (b : Label) (x : Item) :
    failure r b x ↔ failure r' b x := Iff.rfl

theorem same_refutations (r : Resource) : Refutations r := by
  intro b x alleged
  cases b with
  | unseen => exact alleged (seen_every x)
  | inadmissible => exact alleged (admitted_every x)

theorem proper_failure (r : Resource) (b : Label) (x : Item) :
    failure r b x → ¬ material r x := by
  intro f m
  cases b with
  | unseen => exact f m.1
  | inadmissible => exact f m.2.1

theorem coverage_iff_material (r : Resource) (ref : Refutations r) :
    Coverage r ↔ MaterialEverywhere r := by
  constructor
  · intro covers x
    obtain good | ⟨b, failed⟩ := covers x
    · exact good
    · exact False.elim (ref b x failed)
  · intro holds x
    exact .inl (holds x)

theorem two_resources :
    Refutations .full ∧ Refutations .lacking ∧ Coverage .full ∧ MaterialEverywhere .full ∧
      ¬ Coverage .lacking ∧ ¬ MaterialEverywhere .lacking := by
  have yes : MaterialEverywhere .full := fun x => ⟨seen_every x, admitted_every x, True.intro⟩
  have no : ¬ MaterialEverywhere .lacking := fun h => (h .right).2.2
  refine ⟨same_refutations .full, same_refutations .lacking, ?_, yes, ?_, no⟩
  · exact (coverage_iff_material .full (same_refutations .full)).mpr yes
  · exact fun c => no ((coverage_iff_material .lacking (same_refutations .lacking)).mp c)

theorem fixed_refutations_not_enough : ¬ (∀ r, Refutations r → MaterialEverywhere r) :=
  fun rule => two_resources.2.2.2.2.2 (rule .lacking (same_refutations .lacking))

#print axioms same_failure_formula
#print axioms proper_failure
#print axioms coverage_iff_material
#print axioms two_resources
#print axioms fixed_refutations_not_enough

end T3FixedRefutations

namespace T3CoverageRank

variable {Node : Type}

/-- An actual edge is directed from a prerequisite to the step licensed by it. -/
inductive Path (edge : Node → Node → Prop) : Node → Node → Prop where
  | one : edge a b → Path edge a b
  | next : Path edge a b → edge b c → Path edge a c

theorem path_precedes {edge : Node → Node → Prop} {rank : Node → Nat}
    (earlier : ∀ {a b}, edge a b → rank a < rank b) {a b}
    (p : Path edge a b) : rank a < rank b := by
  induction p with
  | one e => exact earlier e
  | next _ e ih => exact Nat.lt_trans ih (earlier e)

/-- Only an actual witness in this very pre-introduction proof gives the
    prior-language conclusion; agreement in the proposition is no path. -/
theorem coverage_and_support_precede_name {edge : Node → Node → Prop} {rank : Node → Nat}
    (earlier : ∀ {a b}, edge a b → rank a < rank b)
    {coverage remainder materialProof name : Node}
    (coverageUsed : edge coverage remainder)
    (towardsMaterial : Path edge remainder materialProof)
    (licensesName : edge materialProof name) :
    rank coverage < rank name ∧
      ∀ premise, Path edge premise coverage → rank premise < rank name := by
  have h := Nat.lt_trans (earlier coverageUsed)
    (Nat.lt_trans (path_precedes (edge := edge) (rank := rank) (fun e => earlier e) towardsMaterial) (earlier licensesName))
  exact ⟨h, fun _ p => Nat.lt_trans (path_precedes (edge := edge) (rank := rank) (fun e => earlier e) p) h⟩

#print axioms coverage_and_support_precede_name
end T3CoverageRank
