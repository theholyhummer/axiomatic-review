import Lean
set_option autoImplicit false
def form : Bool := true
def flow : Bool := true
def dep (x y : Bool) : Bool := x && !y
example : form = true ∧ flow = true := by decide
example : dep true true = false := by decide
example : dep true false = true ∧ dep false true = false := by decide
def combine (f m : Bool) : Bool := f && m
example : combine true true = true := by decide
example : combine true false = false ∧ combine false true = false := by decide
def actual (w : Bool) : Bool := w
def needs (x : Bool) : Bool := x
example : (¬ ∀ x, needs x = true) ∧ ¬ (∀ x, needs x = false) := by
  constructor
  · intro h; have h' := h false; simp [needs] at h'
  · intro h; have h' := h true; simp [needs] at h'
example : (∀ w, needs false = false ∨ actual w = true) ∧ ¬ (∀ w, actual w = true) := by
  constructor
  · intro w; exact Or.inl rfl
  · intro h; have hf := h false; simp [actual] at hf
example (N I : Prop) : ¬(N ∧ I) ↔ ¬N ∨ ¬I := by
  classical
  constructor
  · intro h; by_cases hn : N
    · exact Or.inr (fun hi => h ⟨hn,hi⟩)
    · exact Or.inl hn
  · intro h hn; rcases h with h|h
    · exact h hn.1
    · exact h hn.2
