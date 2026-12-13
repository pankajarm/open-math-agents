import OMAStatements.S_mo_403014
import Mathlib
-- Credit: @pankajarm

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory MonObj

namespace OMA.X195w1_403014

open OMA.S_mo_403014
lemma p1 (C : Type) [Category C] [Preadditive C] [HasBinaryBiproducts C] (X Y : C) (f g : Y ⟶ X) :
    biprod.lift f g ≫ biprod.desc (𝟙 X) (𝟙 X) = f + g := by
  simp

lemma tensor_add' {C : Type} [Category C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
    {X Y Z W : C} (f : X ⟶ Y) (g h : Z ⟶ W) : f ⊗ₘ (g + h) = (f ⊗ₘ g) + (f ⊗ₘ h) := by
  simp [MonoidalCategory.tensorHom_def, MonoidalPreadditive.whiskerLeft_add]

lemma add_tensor' {C : Type} [Category C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
    {X Y Z W : C} (f g : X ⟶ Y) (h : Z ⟶ W) : (f + g) ⊗ₘ h = (f ⊗ₘ h) + (g ⊗ₘ h) := by
  simp [MonoidalCategory.tensorHom_def, MonoidalPreadditive.add_whiskerRight]

lemma gm_one_left {C : Type} [Category C] [MonoidalCategory C] (R : C) [MonObj R] (f : 𝟙_ C ⟶ R) :
    globalMul R η[R] f = f := by
  unfold globalMul
  rw [MonoidalCategory.tensorHom_def', Category.assoc, MonObj.one_mul, ← Category.assoc,
    ← leftUnitor_inv_naturality, Category.assoc, Iso.inv_hom_id, Category.comp_id]

lemma gm_one_right {C : Type} [Category C] [MonoidalCategory C] (R : C) [MonObj R] (f : 𝟙_ C ⟶ R) :
    globalMul R f η[R] = f := by
  unfold globalMul
  rw [MonoidalCategory.tensorHom_def, Category.assoc, MonObj.mul_one, unitors_inv_equal, ← Category.assoc,
    ← rightUnitor_inv_naturality, Category.assoc, Iso.inv_hom_id, Category.comp_id]

lemma gm_assoc {C : Type} [Category C] [MonoidalCategory C] (R : C) [MonObj R] (f g h : 𝟙_ C ⟶ R) :
    globalMul R (globalMul R f g) h = globalMul R f (globalMul R g h) := by
  unfold globalMul
  have e1 : ((λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g) ≫ μ[R]) ⊗ₘ h =
      ((λ_ (𝟙_ C)).inv ▷ 𝟙_ C) ≫ ((f ⊗ₘ g) ⊗ₘ h) ≫ (μ[R] ▷ R) := by
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    simp only [Category.id_comp, Category.comp_id]
  have e2 : f ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (g ⊗ₘ h) ≫ μ[R]) =
      (𝟙_ C ◁ (λ_ (𝟙_ C)).inv) ≫ (f ⊗ₘ (g ⊗ₘ h)) ≫ (R ◁ μ[R]) := by
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    simp only [Category.id_comp, Category.comp_id]
  rw [e1, e2]
  simp only [Category.assoc, MonObj.mul_assoc]
  rw [← Category.assoc ((f ⊗ₘ g) ⊗ₘ h), associator_naturality]
  simp only [Category.assoc]
  congr 1
  simp only [← Category.assoc]
  congr 3
  monoidal

lemma p4 (C : Type) [Category C] [MonoidalCategory C] [BraidedCategory C] (X : C)
      (m₁ m₂ : MonObj X)
      (h1 : @MonObj.one _ _ _ X m₁ = @MonObj.one _ _ _ X m₂)
      (h2 : (@MonObj.mul _ _ _ X m₁ ⊗ₘ @MonObj.mul _ _ _ X m₁) ≫ @MonObj.mul _ _ _ X m₂ =
        tensorμ X X X X ≫ (@MonObj.mul _ _ _ X m₂ ⊗ₘ @MonObj.mul _ _ _ X m₂) ≫
          @MonObj.mul _ _ _ X m₁) :
      @MonObj.mul _ _ _ X m₁ = @MonObj.mul _ _ _ X m₂ ∧
      (β_ X X).hom ≫ @MonObj.mul _ _ _ X m₁ = @MonObj.mul _ _ _ X m₁ := by
  have L1 : ((ρ_ X).inv ⊗ₘ (λ_ X).inv) ≫ tensorμ X (𝟙_ C) (𝟙_ C) X ≫ ((ρ_ X).hom ⊗ₘ (λ_ X).hom)
      = 𝟙 _ := by
    unfold tensorμ
    rw [braiding_tensorUnit_left]
    monoidal
  have L2 : ((λ_ X).inv ⊗ₘ (ρ_ X).inv) ≫ tensorμ (𝟙_ C) X X (𝟙_ C) ≫ ((λ_ X).hom ⊗ₘ (ρ_ X).hom)
      = (β_ X X).hom := by
    unfold tensorμ
    monoidal
  have r1 : X ◁ (@MonObj.one _ _ _ X m₁) ≫ @MonObj.mul _ _ _ X m₁ = (ρ_ X).hom := @MonObj.mul_one _ _ _ X m₁
  have l1 : (@MonObj.one _ _ _ X m₁) ▷ X ≫ @MonObj.mul _ _ _ X m₁ = (λ_ X).hom := @MonObj.one_mul _ _ _ X m₁
  have r2 : X ◁ (@MonObj.one _ _ _ X m₁) ≫ @MonObj.mul _ _ _ X m₂ = (ρ_ X).hom := by
    rw [h1]; exact @MonObj.mul_one _ _ _ X m₂
  have l2 : (@MonObj.one _ _ _ X m₁) ▷ X ≫ @MonObj.mul _ _ _ X m₂ = (λ_ X).hom := by
    rw [h1]; exact @MonObj.one_mul _ _ _ X m₂
  set e := @MonObj.one _ _ _ X m₁
  set a := @MonObj.mul _ _ _ X m₁
  set b := @MonObj.mul _ _ _ X m₂
  have A := congrArg (fun k => ((ρ_ X).inv ⊗ₘ (λ_ X).inv) ≫ ((𝟙 X ⊗ₘ e) ⊗ₘ (e ⊗ₘ 𝟙 X)) ≫ k) h2
  have B := congrArg (fun k => ((λ_ X).inv ⊗ₘ (ρ_ X).inv) ≫ ((e ⊗ₘ 𝟙 X) ⊗ₘ (𝟙 X ⊗ₘ e)) ≫ k) h2
  beta_reduce at A B
  have lhsA : ((ρ_ X).inv ⊗ₘ (λ_ X).inv) ≫ ((𝟙 X ⊗ₘ e) ⊗ₘ (e ⊗ₘ 𝟙 X)) ≫ (a ⊗ₘ a) ≫ b = b := by
    rw [← Category.assoc, ← Category.assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    simp only [id_tensorHom, tensorHom_id, Category.assoc, r1, l1, Iso.inv_hom_id,
      id_whiskerRight, Category.id_comp]
  have lhsB : ((λ_ X).inv ⊗ₘ (ρ_ X).inv) ≫ ((e ⊗ₘ 𝟙 X) ⊗ₘ (𝟙 X ⊗ₘ e)) ≫ (a ⊗ₘ a) ≫ b = b := by
    rw [← Category.assoc, ← Category.assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    simp only [id_tensorHom, tensorHom_id, Category.assoc, r1, l1, Iso.inv_hom_id,
      id_whiskerRight, Category.id_comp]
  have rhsA : ((ρ_ X).inv ⊗ₘ (λ_ X).inv) ≫ ((𝟙 X ⊗ₘ e) ⊗ₘ (e ⊗ₘ 𝟙 X)) ≫ tensorμ X X X X ≫
      (b ⊗ₘ b) ≫ a = a := by
    rw [← Category.assoc (((𝟙 X ⊗ₘ e) ⊗ₘ (e ⊗ₘ 𝟙 X))), tensorμ_natural]
    rw [Category.assoc, ← Category.assoc (((𝟙 X ⊗ₘ e) ⊗ₘ (e ⊗ₘ 𝟙 X))), tensorHom_comp_tensorHom]
    simp only [tensorHom_id, id_tensorHom, r2, l2]
    rw [reassoc_of% L1]
  have rhsB : ((λ_ X).inv ⊗ₘ (ρ_ X).inv) ≫ ((e ⊗ₘ 𝟙 X) ⊗ₘ (𝟙 X ⊗ₘ e)) ≫ tensorμ X X X X ≫
      (b ⊗ₘ b) ≫ a = (β_ X X).hom ≫ a := by
    rw [← Category.assoc (((e ⊗ₘ 𝟙 X) ⊗ₘ (𝟙 X ⊗ₘ e))), tensorμ_natural]
    rw [Category.assoc, ← Category.assoc (((e ⊗ₘ 𝟙 X) ⊗ₘ (𝟙 X ⊗ₘ e))), tensorHom_comp_tensorHom]
    simp only [tensorHom_id, id_tensorHom, r2, l2]
    rw [reassoc_of% L2]
  rw [lhsA, rhsA] at A
  rw [lhsB, rhsB] at B
  exact ⟨A.symm, by rw [← B, A]⟩

theorem main' :
    (∀ (C : Type) [Category C] [Preadditive C] [HasBinaryBiproducts C] (X Y : C) (f g : Y ⟶ X),
      biprod.lift f g ≫ biprod.desc (𝟙 X) (𝟙 X) = f + g ∧
      biprod.lift g f ≫ biprod.desc (𝟙 X) (𝟙 X) = biprod.lift f g ≫ biprod.desc (𝟙 X) (𝟙 X)) ∧
    (∀ (C : Type) [Category C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
      (R : C) [MonObj R] (f g h : 𝟙_ C ⟶ R),
      globalMul R (globalMul R f g) h = globalMul R f (globalMul R g h) ∧
      globalMul R η[R] f = f ∧
      globalMul R f η[R] = f ∧
      globalMul R (f + g) h = globalMul R f h + globalMul R g h ∧
      globalMul R f (g + h) = globalMul R f g + globalMul R f h) ∧
    (∀ (C : Type) [Category C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
      [HasBinaryBiproducts C] (R X Y : C) [MonObj R]
      (f g : X ⟶ R) (h : Y ⟶ R),
      ((biprod.lift f g ≫ biprod.desc (𝟙 R) (𝟙 R)) ⊗ₘ h) ≫ μ[R] =
        (f ⊗ₘ h) ≫ μ[R] + (g ⊗ₘ h) ≫ μ[R] ∧
      (h ⊗ₘ (biprod.lift f g ≫ biprod.desc (𝟙 R) (𝟙 R))) ≫ μ[R] =
        (h ⊗ₘ f) ≫ μ[R] + (h ⊗ₘ g) ≫ μ[R]) ∧
    (∀ (C : Type) [Category C] [MonoidalCategory C] [BraidedCategory C] (X : C)
      (m₁ m₂ : MonObj X),
      @MonObj.one _ _ _ X m₁ = @MonObj.one _ _ _ X m₂ →
      (@MonObj.mul _ _ _ X m₁ ⊗ₘ @MonObj.mul _ _ _ X m₁) ≫ @MonObj.mul _ _ _ X m₂ =
        tensorμ X X X X ≫ (@MonObj.mul _ _ _ X m₂ ⊗ₘ @MonObj.mul _ _ _ X m₂) ≫
          @MonObj.mul _ _ _ X m₁ →
      @MonObj.mul _ _ _ X m₁ = @MonObj.mul _ _ _ X m₂ ∧
      (β_ X X).hom ≫ @MonObj.mul _ _ _ X m₁ = @MonObj.mul _ _ _ X m₁) := by
  refine ⟨fun C _ _ _ X Y f g => ⟨p1 C X Y f g, by rw [p1, p1, add_comm]⟩, ?_, ?_, ?_⟩
  · intro C _ _ _ _ R _ f g h
    refine ⟨gm_assoc R f g h, gm_one_left R f, gm_one_right R f, ?_, ?_⟩
    · unfold globalMul; rw [add_tensor']; simp
    · unfold globalMul; rw [tensor_add']; simp
  · intro C _ _ _ _ _ R X Y _ f g h
    rw [p1, add_tensor', tensor_add']
    simp
  · intro C _ _ _ X m₁ m₂ h1 h2
    exact p4 C X m₁ m₂ h1 h2

end OMA.X195w1_403014

theorem OMA.solution : type_of% @OMA.S_mo_403014.main := OMA.X195w1_403014.main'
