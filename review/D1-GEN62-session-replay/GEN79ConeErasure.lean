import Lean
namespace GEN79ConeErasure
universe u
variable {N : Type u}
structure Grant (N : Type u) where
  source : N → Prop
  out : N
variable (R : Grant N → Prop)
def Edge (a b : N) : Prop := ∃ g, R g ∧ g.source a ∧ g.out=b
inductive Path : N → N → Prop
| refl (x : N) : Path x x
| prepend {a b c : N} : Edge R a b → Path b c → Path a c
variable (actual : N → Prop)
def Origin (x : N) : Prop := actual x ∧ ¬∃ s, Edge R s x
def ConnectedOrigin (t : N) : Prop := ∃ x, Origin R actual x ∧ Path R x t
def LocalLaws (v : N → Prop) : Prop :=
 ∀ g, R g → (∀ s, g.source s → v s) → v g.out
def Nonempty : Prop := ∀ g, R g → ∃ s,g.source s
def KeepsOrigins (v : N → Prop) : Prop :=
 ∀ x, Origin R actual x → v x
-- Faithful targeted erasure: no outside actual value is changed.
def ConeErased (t x : N) : Prop := actual x ∧ ¬Path R x t
theorem coneErasedOutside {t x : N} (h : ¬Path R x t) :
 ConeErased R actual t x ↔ actual x :=
 ⟨And.left,fun ha => ⟨ha,h⟩⟩
theorem coneErasedInside {t x : N} (h : Path R x t) :
 ¬ConeErased R actual t x := fun hv => hv.2 h
theorem coneErasedTarget (t : N) : ¬ConeErased R actual t t :=
 coneErasedInside R actual (Path.refl t)
theorem coneErasedOrigins {t : N} (nr : ¬ConnectedOrigin R actual t) :
 KeepsOrigins R actual (ConeErased R actual t) := by
 intro x hx
 exact ⟨hx.1,fun p => nr ⟨x,hx,p⟩⟩
-- Handles arbitrary, infinite, mutually connected, polyadic sources.
-- No finite dependency graph and no induction on its well-foundedness.
theorem coneErasedLaws (h : LocalLaws R actual) (ne : Nonempty R) (t : N) :
 LocalLaws R (ConeErased R actual t) := by
 intro g gr inputs
 constructor
 · exact h g gr (fun s hs => (inputs s hs).1)
 · intro pt
   obtain ⟨s,hs⟩ := ne g gr
   have e : Edge R s g.out := ⟨g,gr,hs,rfl⟩
   exact (inputs s hs).2 (Path.prepend e pt)
-- The countervaluation MUST have the actual direction's domain/other
-- material conditions, not merely the local laws and roots.
variable (Admissible : (N → Prop) → Prop)
def ActualObligation (t : N) : Prop :=
 ∀ v, Admissible v → KeepsOrigins R actual v → LocalLaws R v → v t
theorem obstruction {t : N} (h : LocalLaws R actual) (ne : Nonempty R)
 (obl : ActualObligation R actual Admissible t)
 (nr : ¬ConnectedOrigin R actual t) :
 ¬Admissible (ConeErased R actual t) :=
 fun ad => coneErasedTarget R actual t
  (obl _ ad (coneErasedOrigins R actual nr) (coneErasedLaws R actual h ne t))
-- Alternative exact B from current manuscript 08F1C74E:
-- the positive existential witness inside each value matters.
def B (x : N) : Prop := ConnectedOrigin R actual x
theorem BOrigins : KeepsOrigins R actual (B R actual) := by
 intro x hx
 exact ⟨x,hx,Path.refl x⟩
theorem pathAppend {a b c : N} (p : Path R a b) (q : Path R b c) :
 Path R a c := by
 induction p with
 | refl => exact q
 | prepend e _ ih => exact Path.prepend e (ih q)
theorem BLaws (ne : Nonempty R) : LocalLaws R (B R actual) := by
 intro g gr inputs
 obtain ⟨s,hs⟩ := ne g gr
 obtain ⟨r,hr,p⟩ := inputs s hs
 exact ⟨r,hr,pathAppend R p (Path.prepend ⟨g,gr,hs,rfl⟩ (Path.refl g.out))⟩
theorem positiveB (ne : Nonempty R) (t : N)
 (obl : ActualObligation R actual Admissible t) (adB : Admissible (B R actual)) :
 ConnectedOrigin R actual t :=
 obl _ adB (BOrigins R actual) (BLaws R actual ne)
-- Merely proving nonadmissibility of the erasure does not furnish
-- evidence of an actual ancestral origin. It says exactly which
-- further inference must be established on the actual grant material.
#print axioms coneErasedOutside
#print axioms coneErasedInside
#print axioms coneErasedTarget
#print axioms coneErasedOrigins
#print axioms coneErasedLaws
#print axioms obstruction
#print axioms BOrigins
#print axioms pathAppend
#print axioms BLaws
#print axioms positiveB
end GEN79ConeErasure
