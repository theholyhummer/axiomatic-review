namespace DirectionlessImpossibility
-- "specified" denotes a ground of the very negation in question, not an arbitrary modal resource.
structure Theory (E D : Type) where
  actual : E → Prop
  impossibleAt : E → D → Prop
def impossible {E D : Type} (T : Theory E D) (x : E) : Prop :=
  ∃ d, T.impossibleAt x d
def withoutSpecifiedDirection {E D : Type} (T : Theory E D) (x : E) : Prop :=
  ¬ ∃ d, T.impossibleAt x d
-- Literal W27/t20: an actual subject whose negation is impossible without a specified
-- direction, together with Q34/t1 that an impossible negation has its studied direction.
def directionlessImpossibility {E D : Type} (T : Theory E D) (x : E) : Prop :=
  T.actual x ∧ impossible T x ∧ withoutSpecifiedDirection T x
theorem noDirectionlessImpossibleSubject {E D : Type} (T : Theory E D) :
    ¬ ∃ x, directionlessImpossibility T x := by
  intro ⟨x,_,h,n⟩
  exact n h
theorem allActualImpossibleSubjectsHaveSpecifiedDirection {E D : Type} (T : Theory E D) :
    ∀ x, T.actual x → impossible T x → ¬ withoutSpecifiedDirection T x := by
  intro x _ h n
  exact n h
-- Universal predication across resources is distinct from predication lacking any
-- specified ground. It can hold while a direction is specified.
def allResources : Theory Unit Bool := ⟨(fun _ => True), (fun _ _ => True)⟩
theorem universalHasSpecifiedDirection :
    (∀ d : Bool, allResources.impossibleAt () d) ∧
    impossible allResources () ∧ ¬ withoutSpecifiedDirection allResources () := by
  exact ⟨fun _ => trivial,⟨true,trivial⟩,fun n => n ⟨true,trivial⟩⟩
#print axioms noDirectionlessImpossibleSubject
#print axioms allActualImpossibleSubjectsHaveSpecifiedDirection
#print axioms universalHasSpecifiedDirection
end DirectionlessImpossibility