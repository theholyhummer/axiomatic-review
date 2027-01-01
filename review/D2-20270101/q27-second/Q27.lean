namespace Q27
universe u v
structure Frame (A : Type u) where
  occurrence : A → A → Prop
  onRole : A → A → Prop
  toRole : A → A → Prop
  extractOn : ∀ a m, occurrence a m → onRole a m
  extractTo : ∀ a m, occurrence a m → toRole a m
def Kin {A : Type u} ( F : Frame A) (a m : A) := F.onRole a m ∧ F.toRole a m
theorem steps1_14 {A : Type u} (F : Frame A) (a m : A) (h : F.occurrence a m) : Kin F a m := ⟨F.extractOn a m h,F.extractTo a m h⟩
theorem objA {A : Type u} (F : Frame A) (present : A → Prop) (a m : A)
 (h : present a ∧ F.occurrence a m) : Kin F a m := steps1_14 F a m h.2
inductive Subject | a | m
inductive Part | s | p
def Ess : Subject → Part → Prop
 | .a,q => q = .s
 | .m,q => q = .p
def F : Frame Subject := ⟨fun a m => a = .a ∧ m = .m,fun a m => a = .a,fun a m => m = .m,fun _ _ h => h.1,fun _ _ h => h.2⟩
theorem objB : Kin F .a .m ∧ ¬ ∃ q, Ess .a q ∧ Ess .m q := by
 constructor
 · exact steps1_14 F .a .m ⟨rfl,rfl⟩
 · rintro ⟨q,h₁,h₂⟩
   change q = Part.s at h₁
   change q = Part.p at h₂
   cases h₁
   cases h₂
theorem objC {A : Type u} (F : Frame A) (a m : A)
 (h : F.occurrence a m) (b : ¬F.onRole a m ∧ ¬F.toRole a m) : False :=
 b.1 (F.extractOn a m h)
theorem objD {A : Type u} (F : Frame A) (a m : A)
 (h : F.occurrence a m) (b : ¬Kin F a m) : False := b (steps1_14 F a m h)
theorem objE : F.occurrence .a .m ∧ Kin F .a .m ∧ ¬∃q,Ess .a q ∧ Ess .m q :=
 ⟨⟨rfl,rfl⟩,objB⟩
theorem objF {A : Type u} {B : Type v} (F : Frame A) (den : A → B → Prop)
 (a m : A) (h : F.occurrence a m) (na : ¬∃ x,den a x) (nm : ¬∃ x,den m x) :
 Kin F a m ∧ (¬∃ x,den a x) ∧ (¬∃ x,den m x) :=
 ⟨steps1_14 F a m h,na,nm⟩
theorem objG {A : Type u} (F : Frame A) (wills : A → A → Prop)
 (det : ∀ a m, wills a m → F.occurrence a m) (a m : A) (w : wills a m)
 (n : ¬ Kin F a m) : False := n (steps1_14 F a m (det a m w))
theorem objH {A : Type u} {B : Type v} (F : Frame A) (explains : B → A → A → Prop)
 (contrib : B → A → A → Prop) (h : ∀ c a m, explains c a m → contrib c a m ∧ F.occurrence a m)
 (c : B) (a m : A) (e : explains c a m) :
 Kin F a m ∧ contrib c a m := ⟨steps1_14 F a m (h c a m e).2,(h c a m e).1⟩
theorem objT {A : Type u} (F : Frame A) (knowsHow : Prop) (a m : A)
 (h : F.occurrence a m) (unknown : ¬knowsHow) : Kin F a m ∧ ¬knowsHow :=
 ⟨steps1_14 F a m h,unknown⟩
theorem objY {A : Type u} (F : Frame A) (rank : A → Nat) (a m : A)
 (h : F.occurrence a m) (g : rank m < rank a) : Kin F a m ∧ rank m < rank a :=
 ⟨steps1_14 F a m h,g⟩
theorem objK {A : Type u} (F : Frame A) (a m : A) (h : F.occurrence a m)
 (detached : ¬Kin F a m) : False := detached ⟨F.extractOn a m h,F.extractTo a m h⟩
structure External (A : Type u) where
  trueAscribed : A → A → Prop
  satisfies : A → A → Prop
  corre : ∀ a m, trueAscribed a m → satisfies a m
  toExternalFrame : Frame A
  actual : ∀ a m, satisfies a m → toExternalFrame.occurrence a m
theorem objL {A : Type u} (E : External A) (a m : A) (h : E.trueAscribed a m) :
 E.satisfies a m ∧ Kin E.toExternalFrame a m :=
 ⟨E.corre a m h,steps1_14 E.toExternalFrame a m (E.actual a m (E.corre a m h))⟩
#print axioms steps1_14
#print axioms objA
#print axioms objB
#print axioms objC
#print axioms objD
#print axioms objE
#print axioms objF
#print axioms objG
#print axioms objH
#print axioms objT
#print axioms objY
#print axioms objK
#print axioms objL
end Q27
