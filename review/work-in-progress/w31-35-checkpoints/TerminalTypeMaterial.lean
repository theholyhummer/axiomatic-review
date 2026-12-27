namespace TerminalTypeMaterial
variable {N : Type}
variable (Substance Ready : N → Prop)
variable (TerminatesAt : N → N → Prop)
-- Original Q14: the subject of the specific readiness can be direct;
-- a substance can bear it via the terminal path. This definition records
-- the mediated carrying role, not the unsupported assertion Ready s.
def TerminalMaterial (s : N) : Prop :=
  Substance s ∧ ∃ a, Ready a ∧ TerminatesAt a s

theorem terminalTypeMaterialFromEstablishedTypedReadiness
    (a : N) (ha : Ready a)
    (completeTerminal : ∃ s, Substance s ∧ TerminatesAt a s) :
    ∃ s, TerminalMaterial Substance Ready TerminatesAt s := by
  obtain ⟨s, hs, hpath⟩ := completeTerminal
  exact ⟨s, hs, a, ha, hpath⟩

theorem directOrMediated
    (a : N) (ha : Ready a)
    (refl : TerminatesAt a a)
    (cases : Substance a ∨ ∃ s, Substance s ∧ TerminatesAt a s) :
    ∃ s, TerminalMaterial Substance Ready TerminatesAt s := by
  cases cases with
  | inl hs => exact ⟨a, hs, a,ha,refl⟩
  | inr hs =>
    exact terminalTypeMaterialFromEstablishedTypedReadiness Substance Ready TerminatesAt a ha hs

inductive E where | s | a
def Sub : E → Prop | .s => True | .a => False
def DirectReady : E → Prop | .a => True | .s => False
def Terminal : E → E → Prop | .a,.s => True | _,_ => False
theorem actualMediatedButNoDirectReady :
    TerminalMaterial Sub DirectReady Terminal E.s ∧ ¬ DirectReady E.s :=
  ⟨⟨True.intro,E.a,True.intro,True.intro⟩, fun h => h⟩
end TerminalTypeMaterial
#print axioms TerminalTypeMaterial.terminalTypeMaterialFromEstablishedTypedReadiness
#print axioms TerminalTypeMaterial.directOrMediated
#print axioms TerminalTypeMaterial.actualMediatedButNoDirectReady
