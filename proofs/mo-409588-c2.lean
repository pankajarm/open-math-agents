import OMAStatements.S_mo_409588_c2
import Mathlib

namespace P409588

open OMA.S_mo_409588_c2 Module

lemma det_refl {v : E3} (hv : v ≠ 0) :
    LinearMap.det ((ℝ ∙ v)ᗮ.reflection.toLinearEquiv : E3 →ₗ[ℝ] E3) = -1 := by
  have := (ℝ ∙ v)ᗮ.det_reflection
  rw [Submodule.orthogonal_orthogonal, finrank_span_singleton hv] at this
  simpa using this

lemma exists_perp (y : E3) : ∃ u : E3, u ≠ 0 ∧ inner ℝ u y = 0 := by
  have h1 : finrank ℝ (ℝ ∙ y) ≤ 1 := by
    by_cases hy : y = 0
    · subst hy
      rw [Submodule.span_zero_singleton, finrank_bot]
      norm_num
    · rw [finrank_span_singleton hy]
  have h2 := (ℝ ∙ y).finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin] at h2
  have hne : (ℝ ∙ y)ᗮ ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at h2
    omega
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨u, hu0, ?_⟩
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hu
  rw [real_inner_comm]
  exact hu

lemma transitive (x y : E3) (h : ‖x‖ = ‖y‖) : ∃ A : SO3, A.1 x = y := by
  by_cases hxy : x = y
  · refine ⟨⟨LinearIsometryEquiv.refl ℝ E3, ?_⟩, hxy⟩
    have : ((LinearIsometryEquiv.refl ℝ E3).toLinearEquiv : E3 →ₗ[ℝ] E3) = LinearMap.id := rfl
    rw [this, LinearMap.det_id]
  · obtain ⟨u, hu0, hu⟩ := exists_perp y
    have hd : x - y ≠ 0 := sub_ne_zero.mpr hxy
    let R₁ := (ℝ ∙ (x - y))ᗮ.reflection
    let R₂ := (ℝ ∙ u)ᗮ.reflection
    refine ⟨⟨R₁.trans R₂, ?_⟩, ?_⟩
    · have : ((R₁.trans R₂).toLinearEquiv : E3 →ₗ[ℝ] E3) =
          (R₂.toLinearEquiv : E3 →ₗ[ℝ] E3) ∘ₗ (R₁.toLinearEquiv : E3 →ₗ[ℝ] E3) := rfl
      rw [this, LinearMap.det_comp, det_refl hu0, det_refl hd]
      norm_num
    · show R₂ (R₁ x) = y
      have e1 : R₁ x = y := Submodule.reflection_sub h
      rw [e1]
      apply Submodule.reflection_mem_subspace_eq_self
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      exact hu

lemma orbit_eq (ξ : E3) : orbit ξ = Metric.sphere 0 ‖ξ‖ := by
  ext η
  rw [mem_sphere_zero_iff_norm]
  constructor
  · rintro ⟨A, rfl⟩
    exact A.1.norm_map ξ
  · intro h
    obtain ⟨A, hA⟩ := transitive ξ η h.symm
    exact ⟨A, hA⟩

end P409588

open P409588 OMA.S_mo_409588_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_409588_c2.main := by
  refine ⟨orbit_eq, fun S => ⟨?_, ?_⟩⟩
  · rintro ⟨ξ, rfl⟩
    exact ⟨‖ξ‖, norm_nonneg _, orbit_eq ξ⟩
  · rintro ⟨r, hr, rfl⟩
    refine ⟨EuclideanSpace.single 0 r, ?_⟩
    rw [orbit_eq]
    congr 1
    rw [PiLp.norm_single]
    exact (abs_of_nonneg hr).symm
