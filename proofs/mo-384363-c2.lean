import OMAStatements.S_mo_384363_c2
import Mathlib

namespace P384363
open CategoryTheory MonoidalCategory

variable {M : Type} [Monoid M]

theorem comm_of (S : MonoidalCategory (SingleObj M)) : ∀ a b : M, a * b = b * a := by
  let s := SingleObj.star M
  let l : M := (S.leftUnitor s).hom
  let l' : M := (S.leftUnitor s).inv
  let r : M := (S.rightUnitor s).hom
  let r' : M := (S.rightUnitor s).inv
  have l1 : l' * l = 1 := (S.leftUnitor s).hom_inv_id
  have l2 : l * l' = 1 := (S.leftUnitor s).inv_hom_id
  have r1 : r' * r = 1 := (S.rightUnitor s).hom_inv_id
  have r2 : r * r' = 1 := (S.rightUnitor s).inv_hom_id
  have hl : ∀ f : M, l * (S.whiskerLeft s (show s ⟶ s from f) : M) = f * l := fun f => S.leftUnitor_naturality (show s ⟶ s from f)
  have hr : ∀ f : M, r * (S.whiskerRight (show s ⟶ s from f) s : M) = f * r := fun f => S.rightUnitor_naturality (show s ⟶ s from f)
  have hx : ∀ f g : M, (S.whiskerRight (show s ⟶ s from f) s : M) * (S.whiskerLeft s (show s ⟶ s from g) : M) =
      (S.whiskerLeft s (show s ⟶ s from g) : M) * (S.whiskerRight (show s ⟶ s from f) s : M) := fun f g =>
    @whisker_exchange (SingleObj M) _ S s s s s (show s ⟶ s from f) (show s ⟶ s from g)
  have hl' : ∀ f : M, (S.whiskerLeft s (show s ⟶ s from (l * f * l')) : M) = f := fun f => by
    have h := congrArg (l' * ·) (hl (l * f * l'))
    simp only [← mul_assoc, l1, one_mul] at h
    rw [h, mul_assoc, l1, mul_one]
  have hr' : ∀ f : M, (S.whiskerRight (show s ⟶ s from (r * f * r')) s : M) = f := fun f => by
    have h := congrArg (r' * ·) (hr (r * f * r'))
    simp only [← mul_assoc, r1, one_mul] at h
    rw [h, mul_assoc, r1, mul_one]
  intro a b
  have h := hx (r * a * r') (l * b * l')
  rwa [hl', hr'] at h

/-- Everything about a structure in terms of the left unitor. -/
theorem data (S : MonoidalCategory (SingleObj M)) (X Y Z : SingleObj M) :
    (∀ {A B : SingleObj M} (f : A ⟶ B), (S.whiskerLeft X f : M) = f) ∧
    (∀ {A B : SingleObj M} (f : A ⟶ B), (S.whiskerRight f X : M) = f) ∧
    ((S.associator X Y Z).hom : M) = (1 : M) ∧
    ((S.rightUnitor X).hom : M) = ((S.leftUnitor X).hom : M) := by
  have hc := comm_of S
  have hl : ∀ {A B : SingleObj M} (f : A ⟶ B), (S.whiskerLeft X f : M) = f := by
    intro A B f
    have h1 : ((S.leftUnitor B).hom : M) * (S.whiskerLeft X f : M) = (f : M) * ((S.leftUnitor A).hom : M) :=
      S.leftUnitor_naturality f
    have h2 : ((S.leftUnitor B).inv : M) * ((S.leftUnitor B).hom : M) = 1 := (S.leftUnitor B).hom_inv_id
    calc (S.whiskerLeft X f : M) = ((S.leftUnitor B).inv : M) * ((S.leftUnitor B).hom : M) * (S.whiskerLeft X f : M) := by
          rw [h2, one_mul]
      _ = (f : M) * (((S.leftUnitor B).inv : M) * ((S.leftUnitor B).hom : M)) := by
          rw [mul_assoc, h1, hc (f : M) ((S.leftUnitor A).hom : M), ← mul_assoc, hc]
          rfl
      _ = f := by rw [h2, mul_one]
  have hr : ∀ {A B : SingleObj M} (f : A ⟶ B), (S.whiskerRight f X : M) = f := by
    intro A B f
    have h1 : ((S.rightUnitor B).hom : M) * (S.whiskerRight f X : M) = (f : M) * ((S.rightUnitor A).hom : M) :=
      S.rightUnitor_naturality f
    have h2 : ((S.rightUnitor B).inv : M) * ((S.rightUnitor B).hom : M) = 1 := (S.rightUnitor B).hom_inv_id
    calc (S.whiskerRight f X : M) = ((S.rightUnitor B).inv : M) * ((S.rightUnitor B).hom : M) * (S.whiskerRight f X : M) := by
          rw [h2, one_mul]
      _ = (f : M) * (((S.rightUnitor B).inv : M) * ((S.rightUnitor B).hom : M)) := by
          rw [mul_assoc, h1, hc (f : M) ((S.rightUnitor A).hom : M), ← mul_assoc, hc]
          rfl
      _ = f := by rw [h2, mul_one]
  have ha : ((S.associator X Y Z).hom : M) = (1 : M) := by
    let a : M := (S.associator X X X).hom
    let a' : M := (S.associator X X X).inv
    have h1 : a' * a = 1 := (S.associator X X X).hom_inv_id
    have h2 : (S.whiskerLeft X (S.associator X X X).hom : M) * a * (S.whiskerRight (S.associator X X X).hom X : M) = a * a := by
      have := S.pentagon X X X X
      exact this
    rw [hl, hr] at h2
    have h3 : a * a * a = a * a := h2
    have h4 : a = 1 := by
      have := congrArg (fun t => a' * (a' * t)) h3
      simp only [mul_assoc] at this
      rw [← mul_assoc a' a (a * a), h1, one_mul, ← mul_assoc a' a a, h1, one_mul, h1] at this
      exact this
    exact h4
  refine ⟨hl, hr, ha, ?_⟩
  have h := S.triangle X X
  have h' : (S.whiskerLeft X (S.leftUnitor X).hom : M) * ((S.associator X X X).hom : M) =
    (S.whiskerRight (S.rightUnitor X).hom X : M) := h
  rw [hl, hr] at h'
  have ha' : ((S.associator X X X).hom : M) = (1 : M) := ha
  rw [ha', mul_one] at h'
  exact h'.symm

/-- The structure with unitors `u`. -/
abbrev mk (hc : ∀ a b : M, a * b = b * a) (u : Mˣ) : MonoidalCategory (SingleObj M) where
  tensorObj _ _ := SingleObj.star M
  tensorUnit := SingleObj.star M
  whiskerLeft _ _ _ f := (f : M)
  whiskerRight f _ := (f : M)
  tensorHom f g := ((g : M) * (f : M) : M)
  associator _ _ _ := Iso.refl _
  leftUnitor _ := ⟨(u : M), ((u⁻¹ : Mˣ) : M), u.inv_mul, u.mul_inv⟩
  rightUnitor _ := ⟨(u : M), ((u⁻¹ : Mˣ) : M), u.inv_mul, u.mul_inv⟩
  tensorHom_def _ _ := rfl
  id_tensorHom_id _ _ := mul_one (1 : M)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by
    change ((g₂ : M) * (g₁ : M)) * ((f₂ : M) * (f₁ : M)) = ((g₂ : M) * (f₂ : M)) * ((g₁ : M) * (f₁ : M))
    rw [mul_assoc, mul_assoc, ← mul_assoc (g₁ : M), hc (g₁ : M) (f₂ : M), mul_assoc]
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality f₁ f₂ f₃ := by
    change (1 : M) * ((f₃ : M) * ((f₂ : M) * (f₁ : M))) = (((f₃ : M) * (f₂ : M)) * (f₁ : M)) * (1 : M)
    rw [one_mul, mul_one, mul_assoc]
  leftUnitor_naturality f := hc _ _
  rightUnitor_naturality f := hc _ _
  pentagon _ _ _ _ := by
    change ((1 : M) * (1 : M)) * (1 : M) = (1 : M) * (1 : M)
    simp
  triangle _ _ := mul_one _

theorem iso_ext {X Y : SingleObj M} {e e' : X ≅ Y} (h : (e.hom : M) = (e'.hom : M)) : e = e' := Iso.ext h

theorem eq_of (S S' : MonoidalCategory (SingleObj M))
    (h : ((S.leftUnitor (SingleObj.star M)).hom : M) = ((S'.leftUnitor (SingleObj.star M)).hom : M)) : S = S' := by
  have d := fun X Y Z => data S X Y Z
  have d' := fun X Y Z => data S' X Y Z
  have t : ∀ {A B C D : SingleObj M} (f : A ⟶ B) (g : C ⟶ D), (S.tensorHom f g : M) = (g : M) * (f : M) := by
    intro A B C D f g
    have := S.tensorHom_def f g
    rw [this]
    change (S.whiskerLeft B g : M) * (S.whiskerRight f C : M) = _
    rw [(d _ A A).1, (d _ A A).2.1]
  have t' : ∀ {A B C D : SingleObj M} (f : A ⟶ B) (g : C ⟶ D), (S'.tensorHom f g : M) = (g : M) * (f : M) := by
    intro A B C D f g
    have := S'.tensorHom_def f g
    rw [this]
    change (S'.whiskerLeft B g : M) * (S'.whiskerRight f C : M) = _
    rw [(d' _ A A).1, (d' _ A A).2.1]
  rcases S with @⟨⟨o, wl, wr, th, un, as, lu, ru⟩⟩
  rcases S' with @⟨⟨o', wl', wr', th', un', as', lu', ru'⟩⟩
  obtain rfl : o = o' := by funext x y; rfl
  obtain rfl : un = un' := rfl
  obtain rfl : @wl = @wl' := by
    funext X A B f; exact ((d X X X).1 f).trans ((d' X X X).1 f).symm
  obtain rfl : @wr = @wr' := by
    funext A B f X; exact ((d X X X).2.1 f).trans ((d' X X X).2.1 f).symm
  obtain rfl : @th = @th' := by
    funext A B C D f g; exact (t f g).trans (t' f g).symm
  obtain rfl : as = as' := by
    funext X Y Z; exact iso_ext ((d X Y Z).2.2.1.trans (d' X Y Z).2.2.1.symm)
  obtain rfl : lu = lu' := by
    funext X; exact iso_ext h
  obtain rfl : ru = ru' := by
    funext X; exact iso_ext ((d X X X).2.2.2.trans (d' X X X).2.2.2.symm)
  rfl

end P384363

open CategoryTheory P384363 in
theorem OMA.solution : type_of% @OMA.S_mo_384363_c2.main := by
  intro M _
  refine ⟨⟨fun ⟨S⟩ => comm_of S, fun h => ⟨mk h 1⟩⟩, fun h u => ⟨mk h u, rfl, fun S hS => eq_of _ _ hS⟩, ?_, ?_⟩
  · intro S S'
    have hc := comm_of S
    let s := SingleObj.star M
    refine ⟨𝟭 _, inferInstance, ⟨?_⟩⟩
    have d := fun X Y Z => data S X Y Z
    have d' := fun X Y Z => data S' X Y Z
    let C : @Functor.CoreMonoidal (SingleObj M) _ S (SingleObj M) _ S' (𝟭 _) :=
      @Functor.CoreMonoidal.mk (SingleObj M) _ S (SingleObj M) _ S' (𝟭 _)
        (S'.leftUnitor s ≪≫ (S.leftUnitor s).symm) (fun X Y => Iso.refl s)
        (by
          intro X Y f Z
          change (1 : M) * (S'.whiskerRight f Z : M) = (S.whiskerRight f Z : M) * (1 : M)
          rw [(d _ X X).2.1, (d' _ X X).2.1, mul_one, one_mul])
        (by
          intro X Y Z f
          change (1 : M) * (S'.whiskerLeft Z f : M) = (S.whiskerLeft Z f : M) * (1 : M)
          rw [(d _ X X).1, (d' _ X X).1, mul_one, one_mul])
        (by
          intro X Y Z
          change (((S.associator X Y Z).hom : M) * (1 : M)) * (S'.whiskerRight (𝟙 s) Z : M) =
            ((1 : M) * (S'.whiskerLeft X (𝟙 s) : M)) * ((S'.associator X Y Z).hom : M)
          rw [(d _ _ _).2.2.1, (d' _ _ _).2.2.1, (d' _ X X).1, (d' _ X X).2.1]
          change ((1 : M) * (1 : M)) * (1 : M) = ((1 : M) * (1 : M)) * (1 : M)
          simp)
        (by
          intro X
          change ((S'.leftUnitor s).hom : M) = (((S.leftUnitor s).hom : M) * (1 : M)) *
            (S'.whiskerRight (S'.leftUnitor s ≪≫ (S.leftUnitor s).symm).hom X : M)
          rw [(d' _ X X).2.1, mul_one]
          change ((S'.leftUnitor s).hom : M) = ((S.leftUnitor s).hom : M) *
            (((S.leftUnitor s).inv : M) * ((S'.leftUnitor s).hom : M))
          have h2 : ((S.leftUnitor s).hom : M) * ((S.leftUnitor s).inv : M) = 1 := (S.leftUnitor s).inv_hom_id
          rw [← mul_assoc, h2, one_mul])
        (by
          intro X
          change ((S'.rightUnitor X).hom : M) = (((S.rightUnitor X).hom : M) * (1 : M)) *
            (S'.whiskerLeft X (S'.leftUnitor s ≪≫ (S.leftUnitor s).symm).hom : M)
          rw [(d' _ X X).1, mul_one, (d X X X).2.2.2, (d' X X X).2.2.2]
          change ((S'.leftUnitor s).hom : M) = ((S.leftUnitor s).hom : M) *
            (((S.leftUnitor s).inv : M) * ((S'.leftUnitor s).hom : M))
          have h2 : ((S.leftUnitor s).hom : M) * ((S.leftUnitor s).inv : M) = 1 := (S.leftUnitor s).inv_hom_id
          rw [← mul_assoc, h2, one_mul])
    exact @Functor.CoreMonoidal.toMonoidal _ _ S _ _ S' _ C
  · intro S
    have hc := comm_of S
    have d := fun X Y Z => data S X Y Z
    have ai : ∀ X Y Z, ((S.associator X Y Z).inv : M) = (1 : M) := by
      intro X Y Z
      have h : ((S.associator X Y Z).inv : M) * ((S.associator X Y Z).hom : M) = 1 := (S.associator X Y Z).hom_inv_id
      rwa [(d _ _ _).2.2.1, mul_one] at h
    let s := SingleObj.star M
    let B : @BraidedCategory (SingleObj M) _ S :=
      @BraidedCategory.mk (SingleObj M) _ S (fun X Y => Iso.refl s)
        (by
          intro X Y Z f
          change (1 : M) * (S.whiskerLeft X f : M) = (S.whiskerRight f X : M) * (1 : M)
          rw [(d _ X X).1, (d _ X X).2.1, mul_one, one_mul])
        (by
          intro X Y f Z
          change (1 : M) * (S.whiskerRight f Z : M) = (S.whiskerLeft Z f : M) * (1 : M)
          rw [(d _ X X).1, (d _ X X).2.1, mul_one, one_mul])
        (by
          intro X Y Z
          change (((S.associator Y Z X).hom : M) * (1 : M)) * ((S.associator X Y Z).hom : M) =
            ((S.whiskerLeft Y (𝟙 s) : M) * ((S.associator Y X Z).hom : M)) * (S.whiskerRight (𝟙 s) Z : M)
          rw [(d _ _ _).2.2.1, (d _ _ _).2.2.1, (d _ _ _).2.2.1, (d _ X X).1, (d _ X X).2.1]
          rfl)
        (by
          intro X Y Z
          change (((S.associator Z X Y).inv : M) * (1 : M)) * ((S.associator X Y Z).inv : M) =
            ((S.whiskerRight (𝟙 s) Y : M) * ((S.associator X Z Y).inv : M)) * (S.whiskerLeft X (𝟙 s) : M)
          rw [ai, ai, ai, (d _ X X).1, (d _ X X).2.1]
          rfl)
    refine ⟨B, ?_, fun X Y => mul_one (1 : M)⟩
    intro B'
    have key : ∀ X Y, ((B'.braiding X Y).hom : M) = (1 : M) := by
      intro X Y
      let c : M := (B'.braiding X Y).hom
      have h : (((S.associator Y Y X).hom : M) * c) * ((S.associator X Y Y).hom : M) =
            ((S.whiskerLeft Y (B'.braiding X Y).hom : M) * ((S.associator Y X Y).hom : M)) *
              (S.whiskerRight (B'.braiding X Y).hom Y : M) := by
        exact B'.hexagon_forward X Y Y
      rw [(d _ _ _).2.2.1, (d _ _ _).2.2.1, (d _ _ _).2.2.1, (d _ X X).1, (d _ X X).2.1] at h
      simp only [mul_one, one_mul] at h
      have h1 : c = c * c := h
      have h2 : ((B'.braiding X Y).inv : M) * c = 1 := (B'.braiding X Y).hom_inv_id
      calc c = ((B'.braiding X Y).inv : M) * (c * c) := by rw [← mul_assoc, h2, one_mul]
        _ = 1 := by rw [← h1, h2]
    cases B' with
    | mk b _ _ _ _ =>
      have : b = fun X Y => Iso.refl s := by
        funext X Y; exact iso_ext (key X Y)
      subst this
      rfl
