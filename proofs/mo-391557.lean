import OMAStatements.S_mo_391557
import Mathlib

namespace OMA.W295b

open CategoryTheory CategoryTheory.Limits

theorem key {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C]
    {P W Q X Z : C} (a : P ⟶ W) (f : W ⟶ X ⊞ Z) (g : X ⊞ Z ⟶ Q) :
    a ≫ f ≫ biprod.fst ≫ biprod.inl ≫ g + a ≫ f ≫ biprod.snd ≫ biprod.inr ≫ g = a ≫ f ≫ g := by
  rw [← Preadditive.comp_add, ← Preadditive.comp_add, ← Category.assoc biprod.fst,
    ← Category.assoc biprod.snd, ← Preadditive.add_comp, biprod.total, Category.id_comp]

theorem alg {C : Type*} [Category C] [Preadditive C] {X Y Z : C}
    (α α' : X ⟶ X) (β : X ⟶ Z) (β' : X ⟶ Y) (γ : Y ⟶ X) (γ' : Z ⟶ X) (δ : Y ⟶ Z)
    (δ' : Z ⟶ Y) (q : X ⟶ X)
    (h2 : α ≫ β' + β ≫ δ' = 0) (h4 : γ ≫ β' + δ ≫ δ' = 𝟙 Y) (h5 : α' ≫ α + β' ≫ γ = 𝟙 X)
    (h6 : α' ≫ β + β' ≫ δ = 0) (h7 : γ' ≫ α + δ' ≫ γ = 0) (h8 : γ' ≫ β + δ' ≫ δ = 𝟙 Z)
    (hu : IsIso (α + (β ≫ γ') ≫ q)) : Nonempty (Y ≅ Z) := by
  set u := α + (β ≫ γ') ≫ q with hu_def
  let γ₁ := γ + δ ≫ γ' ≫ q
  let t := δ' - γ' ≫ q ≫ β'
  let γ₁' := γ' - γ' ≫ q ≫ α'
  have hA : u ≫ β' + β ≫ t = 0 := by
    have : u ≫ β' + β ≫ t = α ≫ β' + β ≫ δ' := by
      simp only [u, t, Preadditive.add_comp, Preadditive.comp_sub, Category.assoc]; abel
    rw [this, h2]
  have hB : γ₁ ≫ β' + δ ≫ t = 𝟙 Y := by
    have : γ₁ ≫ β' + δ ≫ t = γ ≫ β' + δ ≫ δ' := by
      simp only [γ₁, t, Preadditive.add_comp, Preadditive.comp_sub, Category.assoc]; abel
    rw [this, h4]
  have hC : γ₁' ≫ u + t ≫ γ₁ = 0 := by
    have : γ₁' ≫ u + t ≫ γ₁ = (γ' ≫ α + δ' ≫ γ) + (γ' ≫ β + δ' ≫ δ) ≫ γ' ≫ q
        - γ' ≫ q ≫ (α' ≫ α + β' ≫ γ) - γ' ≫ q ≫ (α' ≫ β + β' ≫ δ) ≫ γ' ≫ q := by
      simp only [u, t, γ₁, γ₁', Preadditive.add_comp, Preadditive.comp_add, Preadditive.sub_comp,
        Preadditive.comp_sub, Category.assoc]; abel
    rw [this, h7, h8, h5, h6]; simp
  have hD : γ₁' ≫ β + t ≫ δ = 𝟙 Z := by
    have : γ₁' ≫ β + t ≫ δ = (γ' ≫ β + δ' ≫ δ) - γ' ≫ q ≫ (α' ≫ β + β' ≫ δ) := by
      simp only [t, γ₁', Preadditive.comp_add, Preadditive.sub_comp, Category.assoc]; abel
    rw [this, h8, h6]; simp
  have hβt : β ≫ t = -(u ≫ β') := eq_neg_of_add_eq_zero_right hA
  have htγ : t ≫ γ₁ = -(γ₁' ≫ u) := eq_neg_of_add_eq_zero_right hC
  refine ⟨⟨δ - γ₁ ≫ inv u ≫ β, t, ?_, ?_⟩⟩
  · rw [Preadditive.sub_comp, Category.assoc, Category.assoc, hβt, ← hB]
    simp only [Preadditive.comp_neg, IsIso.inv_hom_id_assoc]; abel
  · rw [Preadditive.comp_sub, ← Category.assoc t, htγ, ← hD]
    simp only [Preadditive.neg_comp, Category.assoc, IsIso.hom_inv_id_assoc]; abel

end OMA.W295b

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_391557.main := by
  intro C _ _ _ X hsr Y Z ⟨e⟩
  have h1 : (biprod.inl ≫ e.hom ≫ biprod.fst) ≫ (biprod.inl ≫ e.inv ≫ biprod.fst)
      + (biprod.inl ≫ e.hom ≫ biprod.snd) ≫ (biprod.inr ≫ e.inv ≫ biprod.fst) = 𝟙 X := by
    simp only [Category.assoc]; rw [OMA.W295b.key]; simp
  obtain ⟨q, hq⟩ := hsr _ _ _ h1
  refine OMA.W295b.alg (biprod.inl ≫ e.hom ≫ biprod.fst) (biprod.inl ≫ e.inv ≫ biprod.fst)
    (biprod.inl ≫ e.hom ≫ biprod.snd) (biprod.inl ≫ e.inv ≫ biprod.snd)
    (biprod.inr ≫ e.hom ≫ biprod.fst) (biprod.inr ≫ e.inv ≫ biprod.fst)
    (biprod.inr ≫ e.hom ≫ biprod.snd) (biprod.inr ≫ e.inv ≫ biprod.snd) q ?_ ?_ ?_ ?_ ?_ ?_ hq
  all_goals simp only [Category.assoc]; rw [OMA.W295b.key]; simp

