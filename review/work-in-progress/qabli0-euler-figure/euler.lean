import Lean
def InclE (X Y : Bool → Prop) := ∀ x, X x → Y x
def Some (X Y : Bool → Prop) := ∃ x, X x ∧ Y x
def S0 (_ : Bool) := False
def M1 (x : Bool) := x=true
def K1 (x : Bool) := x=true
theorem Barbara {α : Type} (S M K : α → Prop) (h1 : ∀ x, M x → K x) (h2 : ∀ x, S x → M x) : ∀ x, S x → K x := by
 intro x hs
 exact h1 x (h2 x hs)
theorem Barbari {α : Type} (S M K : α → Prop) (h1 : ∀ x, M x → K x) (h2 : ∀ x, S x → M x) (he : ∃ x, S x) : ∃ x, S x ∧ K x := by
 obtain ⟨x,hx⟩ := he
 exact ⟨x,hx, h1 x (h2 x hx)⟩
theorem countermodel : InclE M1 K1 ∧ InclE S0 M1 ∧ ¬ Some S0 K1 ∧ (∃ x, M1 x) := by
 refine ⟨?_,?_,?_,?_⟩
 · intro x h; exact h
 · intro x h; exact False.elim h
 · intro h; obtain ⟨x,hx,_⟩ := h; exact hx
 · exact ⟨true,rfl⟩
#print axioms Barbara
#print axioms Barbari
#print axioms countermodel
