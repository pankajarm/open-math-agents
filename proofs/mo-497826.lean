import OMAStatements.S_mo_497826
import Mathlib
-- Credit: @pankajarm

open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_497826.main := by
  intro G V _ _ _ _ _ _ ρ
  refine ⟨fun Φ => LinearMap.adjoint (ρ.flip Φ), ?_, ?_, ?_, ?_, ?_⟩
  · intro Φ ξ w
    rw [LinearMap.adjoint_inner_right]
    rfl
  · intro Φ μ' h
    apply LinearMap.ext
    intro w
    apply ext_inner_left ℝ
    intro ξ
    rw [h, LinearMap.adjoint_inner_right]
    rfl
  · intro Φ w α
    have hd : HasDerivAt (fun t : ℝ => w + t • ρ α Φ) (ρ α Φ) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).smul_const (ρ α Φ)).const_add w
      simpa using this
    have h2 := (hd.norm_sq).const_mul (1 / 2 : ℝ)
    refine h2.congr_deriv ?_
    rw [zero_smul, add_zero, LinearMap.adjoint_inner_right, LinearMap.flip_apply, real_inner_comm]
    ring
  · intro U_G U_V hint Φ w
    apply ext_inner_left ℝ
    intro ξ
    rw [LinearMap.adjoint_inner_right, LinearMap.flip_apply]
    have hξ : ξ = U_G (U_G.symm ξ) := (U_G.apply_symm_apply ξ).symm
    rw [hξ, hint, LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map,
      LinearMap.adjoint_inner_right, LinearMap.flip_apply]
  · intro hskew Φ
    apply ext_inner_left ℝ
    intro ξ
    rw [LinearMap.adjoint_inner_right, LinearMap.flip_apply, inner_zero_right]
    have h := hskew ξ Φ Φ
    have h' := real_inner_comm Φ ((ρ ξ) Φ)
    linarith
