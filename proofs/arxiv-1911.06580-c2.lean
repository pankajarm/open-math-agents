import OMAStatements.S_arxiv_1911_06580_c2
import Mathlib


open OMA.S_arxiv_1911_06580_c2 CategoryTheory MonoidalCategory

namespace MCKprod

theorem dsum {C : Type*} [Category C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
    {X X' Y Y' : C} {J K : Type} (s : Finset J) (t : Finset K) (f : J → (X ⟶ X')) (g : K → (Y ⟶ Y')) :
    (∑ i ∈ s, f i) ⊗ₘ (∑ j ∈ t, g j) = ∑ i ∈ s, ∑ j ∈ t, (f i ⊗ₘ g j) := by
  rw [CategoryTheory.sum_tensor]
  exact Finset.sum_congr rfl fun i _ => CategoryTheory.tensor_sum _ _ _

theorem prod_mck {C D : Type*} [Category C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
    [BraidedCategory C] [Category D] [Preadditive D] [MonoidalCategory D] [MonoidalPreadditive D]
    (R : C ⥤ D) [R.Additive] [R.Monoidal] (X Y : C) [MonObj X] [MonObj Y] (M N : ℕ)
    (p : ℕ → (R.obj X ⟶ R.obj X)) (q : ℕ → (R.obj Y ⟶ R.obj Y)) (π : ℕ → (X ⟶ X)) (ρ : ℕ → (Y ⟶ Y))
    (h : IsMCK R X M p π) (h' : IsMCK R Y N q ρ) :
    IsMCK R (X ⊗ Y) (M + N) (prodProj R p q) (prodDec π ρ) := by
  have zt : ∀ {A A' B B' : C} (f : B ⟶ B'), (0 : A ⟶ A') ⊗ₘ f = 0 := fun f => by simp
  have tz : ∀ {A A' B B' : C} (f : B ⟶ B'), f ⊗ₘ (0 : A ⟶ A') = 0 := fun f => by simp
  have van : ∀ x : ℕ × ℕ, M < x.1 ∨ N < x.2 → (π x.1 ⊗ₘ ρ x.2) = 0 := by
    rintro x (hx | hx)
    · rw [h.vanish _ hx, zt]
    · rw [h'.vanish _ hx, tz]
  have comp : ∀ x y : ℕ × ℕ, (π x.1 ⊗ₘ ρ x.2) ≫ (π y.1 ⊗ₘ ρ y.2) =
      if x = y then (π x.1 ⊗ₘ ρ x.2) else 0 := by
    intro x y
    rw [tensorHom_comp_tensorHom]
    split_ifs with e
    · subst e; rw [h.idem, h'.idem]
    · by_cases e1 : x.1 = y.1
      · have e2 : x.2 ≠ y.2 := fun e2 => e (Prod.ext e1 e2)
        rw [h'.orth _ _ e2, tz]
      · rw [h.orth _ _ e1, zt]
  constructor
  · intro k hk
    refine Finset.sum_eq_zero fun x hx => van x ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    omega
  · rw [← id_tensorHom_id, ← h.sum_eq, ← h'.sum_eq, dsum, ← Finset.sum_product', 
      ← Finset.sum_fiberwise_of_maps_to (s := Finset.range (M + 1) ×ˢ Finset.range (N + 1))
        (t := Finset.range (M + N + 1)) (g := fun x => x.1 + x.2)]
    · refine Finset.sum_congr rfl fun k _ => ?_
      symm
      refine Finset.sum_subset ?_ ?_
      · intro x hx
        rw [Finset.mem_filter] at hx
        exact Finset.HasAntidiagonal.mem_antidiagonal.2 hx.2
      · intro x hx hx'
        apply van
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, hx, and_true] at hx'
        omega
    · intro x hx
      simp only [Finset.mem_product, Finset.mem_range] at hx ⊢
      omega
  · intro k
    simp only [prodDec, Preadditive.sum_comp, Preadditive.comp_sum, comp]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.sum_ite_eq', if_pos hx]
  · intro k l hkl
    simp only [prodDec, Preadditive.sum_comp, Preadditive.comp_sum, comp]
    refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => if_neg ?_
    rintro rfl
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx hy
    exact hkl (hy.symm.trans hx)
  · intro k
    simp only [prodProj, prodDec, Functor.map_sum, Preadditive.sum_comp, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Functor.Monoidal.map_tensor, h.lift, h'.lift]
    rfl
  · intro i j k hk
    have e : ∀ x y z : ℕ × ℕ, x ∈ Finset.HasAntidiagonal.antidiagonal i → y ∈ Finset.HasAntidiagonal.antidiagonal j →
        z ∈ Finset.HasAntidiagonal.antidiagonal k →
        ((π x.1 ⊗ₘ ρ x.2) ⊗ₘ (π y.1 ⊗ₘ ρ y.2)) ≫ (MonObj.mul : (X ⊗ Y) ⊗ (X ⊗ Y) ⟶ X ⊗ Y) ≫
          (π z.1 ⊗ₘ ρ z.2) = 0 := by
      intro x y z hx hy hz
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx hy hz
      have : ((π x.1 ⊗ₘ ρ x.2) ⊗ₘ (π y.1 ⊗ₘ ρ y.2)) ≫ (MonObj.mul : (X ⊗ Y) ⊗ (X ⊗ Y) ⟶ X ⊗ Y) ≫
          (π z.1 ⊗ₘ ρ z.2) = tensorμ X Y X Y ≫ (((π x.1 ⊗ₘ π y.1) ≫ MonObj.mul ≫ π z.1) ⊗ₘ
            ((ρ x.2 ⊗ₘ ρ y.2) ≫ MonObj.mul ≫ ρ z.2)) := by
        rw [MonObj.tensorObj.mul_def, ← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom,
          Category.assoc, tensorμ_natural_assoc]
      rw [this]
      by_cases h1 : z.1 = x.1 + y.1
      · have h2 : z.2 ≠ x.2 + y.2 := by omega
        rw [h'.mult _ _ _ h2, tz, Limits.comp_zero]
      · rw [h.mult _ _ _ h1, zt, Limits.comp_zero]
    simp only [prodDec, dsum, Preadditive.sum_comp, Preadditive.comp_sum]
    exact Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => Finset.sum_eq_zero fun z hz =>
      e _ _ _ (by assumption) (by assumption) (by assumption)

end MCKprod

open MCKprod in
theorem OMA.solution : type_of% @OMA.S_arxiv_1911_06580_c2.main := by
  intro C D _ _ _ _ _ _ _ _ _ R _ _ X Y _ _ M N p q π ρ h
  refine ⟨fun h' => prod_mck R X Y M N p q π ρ h h', fun i j S T a b ha hb => ?_⟩
  set c := (a ⊗ₘ b) ≫ MonObj.mul
  have hz : ∀ k, k ≠ i + j → c ≫ π k = 0 := by
    intro k hk
    have : a ⊗ₘ b = (a ⊗ₘ b) ≫ (π i ⊗ₘ π j) := by rw [tensorHom_comp_tensorHom, ha, hb]
    simp only [c]
    rw [this]
    simp only [Category.assoc]
    rw [h.mult i j k hk, Limits.comp_zero]
  have hs : c = ∑ k ∈ Finset.range (M + 1), c ≫ π k := by
    rw [← Preadditive.comp_sum, h.sum_eq, Category.comp_id]
  by_cases hk : i + j < M + 1
  · rw [Finset.sum_eq_single (i + j) (fun k _ hk => hz k hk)
      (fun hn => absurd (Finset.mem_range.2 hk) hn)] at hs
    exact hs.symm
  · rw [Finset.sum_eq_zero (fun k hk' => hz k (by rw [Finset.mem_range] at hk'; omega))] at hs
    rw [hs, Limits.zero_comp]
