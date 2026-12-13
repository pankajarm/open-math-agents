import OMAStatements.S_mo_491822
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_491822.main := by
  intro B _ _ _ M q hq hqq hsq τ hre him Φ hext hcen hpos
  set t : ℂ := τ ⟨q, hq⟩ with ht
  have htne : t ≠ 0 := by
    intro h0
    rw [h0] at hre
    simp at hre
  have hΦq : Φ q = t := hext ⟨q, hq⟩
  have htinv_im : (t⁻¹).im = 0 := by
    rw [Complex.inv_im, him]; simp
  have htinv_re : 0 < (t⁻¹).re := by
    rw [Complex.inv_re]
    exact div_pos hre (Complex.normSq_pos.mpr htne)
  refine ⟨t⁻¹ • Φ, ?_, ?_, ?_, ?_⟩
  · simp only [LinearMap.smul_apply, smul_eq_mul, hΦq]
    exact inv_mul_cancel₀ htne
  · intro a _ _
    simp only [LinearMap.smul_apply, smul_eq_mul, hext a]
  · intro a ha _ _ T _ _
    simp only [LinearMap.smul_apply, smul_eq_mul, hcen a ha T]
  · intro T
    obtain ⟨h1, h2⟩ := hpos T
    simp only [LinearMap.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im, htinv_im, h2]
    constructor
    · nlinarith
    · ring
