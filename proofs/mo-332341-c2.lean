import OMAStatements.S_mo_332341_c2
import Mathlib

namespace W2_332341

/-- The real part of the quadratic form at an eigenvector. -/
lemma re_inner_eigen {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →ₗ[ℂ] E) (lam : ℂ) (ψ : E) (h : T ψ = lam • ψ) :
    (inner ℂ (T ψ) ψ).re = lam.re * ‖ψ‖ ^ 2 := by
  rw [h, inner_smul_left, inner_self_eq_norm_sq_to_K]
  simp [Complex.mul_re, ← Complex.ofReal_pow]

end W2_332341

open W2_332341 in
theorem OMA.solution : type_of% @OMA.S_mo_332341_c2.main := by
  intro E _ _ L V ε hL hV
  constructor
  · intro lam ψ hψ heig
    have hpos : 0 < ‖ψ‖ ^ 2 := by
      have : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ
      positivity
    have hsplit : (inner ℂ ((L + V) ψ) ψ).re
        = (inner ℂ (L ψ) ψ).re + (inner ℂ (V ψ) ψ).re := by
      rw [LinearMap.add_apply, inner_add_left]
      simp
    have hval : (inner ℂ ((L + V) ψ) ψ).re = lam.re * ‖ψ‖ ^ 2 :=
      re_inner_eigen (L + V) lam ψ heig
    have hle : lam.re * ‖ψ‖ ^ 2 ≤ ε * ‖ψ‖ ^ 2 := by
      rw [← hval, hsplit]
      have h1 := hL ψ
      have h2 := hV ψ
      linarith
    exact le_of_mul_le_mul_right (by linarith) hpos
  · intro δ
    refine ⟨(δ : ℂ) • LinearMap.id, 1, (δ : ℂ), ?_, one_ne_zero, ?_, ?_⟩
    · intro x
      have hx : (inner ℂ (((δ : ℂ) • LinearMap.id : ℂ →ₗ[ℂ] ℂ) x) x).re = δ * ‖x‖ ^ 2 := by
        have : ((δ : ℂ) • LinearMap.id : ℂ →ₗ[ℂ] ℂ) x = (δ : ℂ) • x := rfl
        rw [this, inner_smul_left, inner_self_eq_norm_sq_to_K]
        simp [Complex.mul_re, ← Complex.ofReal_pow]
      rw [hx]
    · show (0 : ℂ) + (δ : ℂ) • (1 : ℂ) = (δ : ℂ) • (1 : ℂ)
      simp
    · simp
