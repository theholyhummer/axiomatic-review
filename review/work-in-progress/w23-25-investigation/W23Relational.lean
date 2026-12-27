import Init
set_option linter.constructorNameAsVariable false
namespace W23
inductive Case where | first | second deriving DecidableEq
inductive Bearer where | a | b deriving DecidableEq
inductive End where | f | g deriving DecidableEq
def actual (_ : Case) (_ : Bearer) : Prop := True
def directed : Case → Bearer → End → Prop
  | .first,.a,_ => True
  | _,_,_ => False
def hyle (w : Case) (x : Bearer) := ∃ f, directed w x f
def narrow (w : Case) (x : Bearer) := ∃ f, directed w x f ∧ actual w x
def broadLocal (w : Case) (x : Bearer) := actual w x ∧ ∃ f, directed w x f
def relative (P Q : Prop) := (P → Q) ∧ (Q → P)
theorem hyle_narrow (w : Case) (x : Bearer) : relative (hyle w x) (narrow w x) := by
 constructor
 · intro h; obtain ⟨f,hf⟩ := h; exact ⟨f,hf,True.intro⟩
 · intro h; obtain ⟨f,hf,_⟩ := h; exact ⟨f,hf⟩
theorem narrow_broad (w : Case) (x : Bearer) : relative (narrow w x) (broadLocal w x) := by
 constructor
 · intro h; obtain ⟨f,hf,ha⟩ := h; exact ⟨ha,f,hf⟩
 · intro h; obtain ⟨ha,f,hf⟩ := h; exact ⟨f,hf,ha⟩
theorem broad_hyle (w : Case) (x : Bearer) : relative (broadLocal w x) (hyle w x) := by
 constructor
 · intro h; exact h.2
 · intro h; exact ⟨True.intro,h⟩
-- W23 author step89: a real actuality can be entertained independently of a determinate capacity.
theorem actuality_not_imply_hyle : ¬ (∀ w x, actual w x → hyle w x) := by
 intro h; obtain ⟨f,hf⟩ := h .first .b True.intro; cases f <;> exact hf
-- The fixed co-implication is not an invariant witness.
theorem all_local_roles_can_be_absent : ¬ hyle .second .a ∧ ¬ narrow .second .a ∧ ¬ broadLocal .second .a := by
 have hn : ¬ hyle .second .a := by intro h; obtain ⟨f,hf⟩ := h; cases f <;> exact hf
 exact ⟨hn,fun h => hn ((hyle_narrow .second .a).2 h),fun h => hn ((broad_hyle .second .a).1 h)⟩
theorem coimplication_not_necessity : (∀ w, relative (hyle w .a) (broadLocal w .a)) ∧ ¬ (∀ w, hyle w .a) := by
 exact ⟨fun w => ⟨(broad_hyle w .a).2,(broad_hyle w .a).1⟩,fun h => all_local_roles_can_be_absent.1 (h .second)⟩
-- Existential determination is not a unique selected end.
theorem capacity_has_multiple_objective_ends : hyle .first .a ∧ ¬ (∃ f, directed .first .a f ∧ ∀ g, directed .first .a g → g = f) := by
 constructor
 · exact ⟨.f,True.intro⟩
 · intro h; obtain ⟨f,_,hu⟩ := h; cases f
   · exact (by decide : End.g ≠ End.f) (hu .g True.intro)
   · exact (by decide : End.f ≠ End.g) (hu .f True.intro)
-- A separate renewal predicate is not forced by the actuality of a persisting disposition alone.
def renewal (_ : Case) (_ : Bearer) : Prop := False
theorem local_actuality_not_imply_renewal : ¬ (∀ w x, broadLocal w x → renewal w x) := by
 intro h; exact h .first .a ⟨True.intro,.f,True.intro⟩
#print axioms hyle_narrow
#print axioms narrow_broad
#print axioms broad_hyle
#print axioms actuality_not_imply_hyle
#print axioms all_local_roles_can_be_absent
#print axioms coimplication_not_necessity
#print axioms capacity_has_multiple_objective_ends
#print axioms local_actuality_not_imply_renewal
end W23
