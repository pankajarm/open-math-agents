import OMAStatements.S_mo_300624_c2
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Data.Complex.Basic

open OMA.S_mo_300624_c2

theorem OMA.solution : type_of% @OMA.S_mo_300624_c2.main := by
  intro G K I _ _ _ _ _ _ _ e H ψ n χ R C r c a hχ hR hC ha hr
  let b := ∏ i, a i ^ n i
  have twist (σ : K ≃ₐ[ℚ] K) : σ ∘ χ = brauer H ψ n σ := by
    funext g
    rw [Function.comp_apply, hχ]
    unfold brauer
    simp only [map_sum, map_mul, map_intCast, map_div₀, map_natCast]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    refine Finset.sum_congr rfl fun x _ => ?_
    split <;> simp
  have value (σ : K ≃ₐ[ℚ] K) : R (σ ∘ χ) / C (σ ∘ χ) = e (σ b) := by
    rw [twist, hR, hC, ← Finset.prod_div_distrib]
    unfold b
    simp only [map_prod, map_zpow₀, ← hr, div_zpow]
  refine ⟨Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (ha i), ?_, value⟩
  let F := IntermediateField.adjoin ℚ (Set.range χ)
  change b ∈ F
  rw [← IsGalois.fixedField_fixingSubgroup F, IntermediateField.mem_fixedField_iff]
  intro σ hσ
  have hfix : σ ∘ χ = χ := by
    funext g
    exact (IntermediateField.mem_fixingSubgroup_iff F σ).mp hσ (χ g)
      (IntermediateField.subset_adjoin ℚ _ ⟨g, rfl⟩)
  apply e.injective
  rw [← value, hfix]
  exact value (AlgEquiv.refl : K ≃ₐ[ℚ] K)
