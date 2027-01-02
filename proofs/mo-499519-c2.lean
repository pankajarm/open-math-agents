import OMAStatements.S_mo_499519_c2
import Mathlib.CategoryTheory.Functor.Basic

open CategoryTheory OMA.S_mo_499519_c2
namespace Checks499
variable {J : Type} [SmallCategory J] (W : Weight J)

private def Spans : Prop := ∀ a b (x : W.C a) (y : W.C b),
  ∃ (c : J) (z : W.C c) (f : a ⟶ c) (g : b ⟶ c), act W f z = x ∧ act W g z = y

private def LiftIns : Prop := ∀ a b (f g : a ⟶ b) (q : Ins W f g),
  ∃ (c : J) (z : W.C c) (h : b ⟶ c) (e : f ≫ h = g ≫ h),
    node W f g (act W h z) (postEq W f g h e z) = q

private theorem disc499 (hs : Spans W) (hi : LiftIns W) : discreteFibres W := by
  intro a x y u
  obtain ⟨b, z, f, g, rfl, rfl⟩ := hs a a x y
  let P : Ins W f g → Prop := fun q =>
    ∃ e : act W f q.1 = act W g q.1, q.2 = identArrow e
  obtain ⟨c, t, h, e, eq⟩ := hi a b f g ⟨z, u⟩
  change P ⟨z, u⟩
  rw [← eq]
  exact ⟨postEq W f g h e t, rfl⟩

private theorem characterize499 :
    Tests W ↔ discreteFibres W ∧ filteredElements W := by
  constructor
  · rintro ⟨t,p,i⟩
    have hs : Spans W := by
      intro a b x y
      obtain ⟨q,hq⟩ := p a b (x,y)
      obtain ⟨⟨c,z,f,g⟩,rfl⟩ := Quot.exists_rep q
      exact ⟨c,z,f,g,congrArg Prod.fst hq,congrArg Prod.snd hq⟩
    have hi : LiftIns W := by
      intro a b f g q
      obtain ⟨r,hr⟩ := i a b f g q
      obtain ⟨⟨c,z,h,e⟩,rfl⟩ := Quot.exists_rep r
      exact ⟨c,z,h,e,hr⟩
    refine ⟨disc499 W hs hi, ?_, hs, ?_⟩
    · obtain ⟨q,_⟩ := t ()
      obtain ⟨⟨c,z,_⟩,_⟩ := Quot.exists_rep q
      exact ⟨c,⟨z⟩⟩
    · intro a b f g x eq
      obtain ⟨c,z,h,e,he⟩ := hi a b f g (node W f g x eq)
      exact ⟨c,z,h,congrArg Sigma.fst he,e⟩
  · rintro ⟨disc,⟨a,⟨x⟩⟩,span,eq⟩
    refine ⟨fun _ => ⟨Quot.mk _ ⟨a,x,()⟩, rfl⟩, ?_, ?_⟩
    · rintro b c ⟨y,z⟩
      obtain ⟨d,t,f,g,rfl,rfl⟩ := span b c y z
      exact ⟨Quot.mk _ ⟨d,t,f,g⟩,rfl⟩
    · rintro b c f g ⟨y,u⟩
      obtain ⟨e,rfl⟩ := disc b _ _ u
      obtain ⟨d,t,h,rfl,eh⟩ := eq b c f g y e
      exact ⟨Quot.mk _ ⟨d,t,h,eh⟩,rfl⟩

end Checks499

theorem OMA.solution : type_of% @OMA.S_mo_499519_c2.main := by
  intro J inst W
  exact Checks499.characterize499 W
