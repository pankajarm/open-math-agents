import OMAStatements.S_mo_486565_c2
import Mathlib

namespace EquivD486565

open OMA.S_mo_486565_c2

lemma transl_coef {G : Type} [Group G] {d : ℕ} (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (g : G) (i j : Fin d) :
    transl g (coef ρ i j) = ∑ k, ρ g⁻¹ i k • coef ρ k j := by
  funext x
  simp [transl, coef, map_mul, Matrix.mul_apply, Finset.sum_apply]

lemma transl_char {G : Type} [Group G] (χ : G →* ℂ) (g : G) :
    transl g ⇑χ = χ g⁻¹ • ⇑χ := by
  funext x
  simp [transl, map_mul]

end EquivD486565

open OMA.S_mo_486565_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_486565_c2.main := by
  intro G _ V D hD
  refine ⟨fun d ρ hρ i j => ?_, fun χ hχ => ?_⟩
  · funext y
    have hmem : transl y⁻¹ (coef ρ i j) ∈ V := by
      rw [EquivD486565.transl_coef]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hρ k j)
    have h1 := congrFun (hD y⁻¹ ⟨coef ρ i j, hρ i j⟩ hmem) 1
    have hv : (⟨transl y⁻¹ (coef ρ i j), hmem⟩ : V) =
        ∑ k, ρ y i k • (⟨coef ρ k j, hρ k j⟩ : V) := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul]
      rw [EquivD486565.transl_coef, inv_inv]
    rw [hv, map_sum] at h1
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, transl, inv_inv, mul_one] at h1
    rw [← h1, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [coef, mul_comm]
  · funext y
    have hmem : transl y⁻¹ ⇑χ ∈ V := by
      rw [EquivD486565.transl_char]
      exact Submodule.smul_mem _ _ hχ
    have h1 := congrFun (hD y⁻¹ ⟨⇑χ, hχ⟩ hmem) 1
    have hv : (⟨transl y⁻¹ ⇑χ, hmem⟩ : V) = χ y • (⟨⇑χ, hχ⟩ : V) := by
      apply Subtype.ext
      simp only [Submodule.coe_smul]
      rw [EquivD486565.transl_char, inv_inv]
    rw [hv, map_smul] at h1
    simp only [Pi.smul_apply, smul_eq_mul, transl, inv_inv, mul_one] at h1
    rw [← h1]
    simp [mul_comm]
