import OMAStatements.S_mo_291318
import Mathlib
-- Credit: @pankajarm
open Matrix
open scoped ComplexOrder

theorem x214w8_eig (n : ℕ) (U : Matrix (Fin n) (Fin n) ℂ) (hU : Uᴴ * U = 1)
    (μ : ℂ) (v : Fin n → ℂ) (hv : v ≠ 0) (h : U *ᵥ v = μ • v) : ‖μ‖ = 1 := by
  have key : star (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = star v ⬝ᵥ v := by
    rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, hU, vecMul_one]
  rw [h, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at key
  have hne : star v ⬝ᵥ v ≠ 0 := by
    intro h0; exact hv (dotProduct_star_self_eq_zero.mp h0)
  have h2 : star μ * μ * (star v ⬝ᵥ v) = 1 * (star v ⬝ᵥ v) := by
    rw [mul_assoc, key, one_mul]
  have h3 : star μ * μ = 1 := mul_right_cancel₀ hne h2
  have h4 : Complex.normSq μ = 1 := by
    have := Complex.normSq_eq_conj_mul_self (z := μ)
    exact_mod_cast (this.trans h3)
  rw [Complex.normSq_eq_norm_sq] at h4
  nlinarith [norm_nonneg μ]

theorem OMA.solution : type_of% @OMA.S_mo_291318.main := by
  intro n U hU
  refine ⟨fun μ v hv h => x214w8_eig n U hU μ v hv h, ?_⟩
  intro z hz
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  rw [sub_mulVec, one_mulVec, smul_mulVec, sub_eq_zero] at hv0
  have hz0 : z ≠ 0 := by
    rintro rfl; simp at hv0; exact hv hv0
  have hUv : U *ᵥ v = z⁻¹ • v := by
    conv_rhs => rw [hv0]
    rw [smul_smul, inv_mul_cancel₀ hz0, one_smul]
  have := x214w8_eig n U hU z⁻¹ v hv hUv
  rwa [norm_inv, inv_eq_one] at this
