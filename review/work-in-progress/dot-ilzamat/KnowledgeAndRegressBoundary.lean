namespace E7
inductive Subject where | one deriving DecidableEq
inductive Content where | a | b deriving DecidableEq
def knows (_ : Subject) (_ : Content) : Prop := True
def numericalSimple : Prop := ∀ s t : Subject, s = t
def contentSimple : Prop := ∀ x y : Content, knows .one x → knows .one y → x = y
theorem oneSubject : numericalSimple := by intro s t; cases s; cases t; rfl
theorem twoContents : knows .one .a ∧ knows .one .b ∧ Content.a ≠ Content.b :=
  ⟨True.intro,True.intro,by decide⟩
theorem contentNotSimple : ¬ contentSimple := by
  intro h
  exact twoContents.2.2 (h .a .b twoContents.1 twoContents.2.1)
theorem noBridge : ¬ (numericalSimple → contentSimple) :=
  fun h => contentNotSimple (h oneSubject)
theorem simpleContentExcludesTwo (h : contentSimple) :
    ¬ (knows .one .a ∧ knows .one .b ∧ Content.a ≠ Content.b) := by
  intro k
  exact k.2.2 (h .a .b k.1 k.2.1)
#print axioms oneSubject
#print axioms twoContents
#print axioms contentNotSimple
#print axioms noBridge
#print axioms simpleContentExcludesTwo
end E7
namespace E5
def depends (a b : Nat) : Prop := a < b
theorem everyDependent (a : Nat) : ∃ b, depends a b := ⟨a+1, Nat.lt_succ_self a⟩
theorem noCycle (a b : Nat) (h : depends a b) : ¬ depends b a :=
  Nat.lt_asymm h
theorem transit (a b c : Nat) (h : depends a b) (k : depends b c) :
    depends a c := Nat.lt_trans h k
theorem noIndependent : ¬ ∃ a, ∀ b, ¬ depends a b := by
  intro h
  obtain ⟨a,h⟩ := h
  obtain ⟨b,k⟩ := everyDependent a
  exact h b k
#print axioms everyDependent
#print axioms noCycle
#print axioms transit
#print axioms noIndependent
end E5
