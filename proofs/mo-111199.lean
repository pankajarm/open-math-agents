import OMAStatements.S_mo_111199
import Mathlib

-- Credit: @pankajarm

namespace OMA.S_mo_111199

open Complex

theorem fe (s : ℂ) (hs : ∀ n : ℕ, s ≠ n) : riemannZeta s = chi s * riemannZeta (1 - s) := by
  have h1 : ∀ n : ℕ, (1 - s) ≠ -(n : ℂ) := by
    intro n h
    apply hs (n + 1)
    push_cast
    linear_combination -h
  have h2 : (1 - s) ≠ 1 := by
    intro h; apply hs 0; push_cast; linear_combination -h
  have := riemannZeta_one_sub h1 h2
  rw [show (1 : ℂ) - (1 - s) = s by ring] at this
  rw [this, chi]
  have e1 : (2 * (Real.pi : ℂ)) ^ (-(1 - s)) = (2 : ℂ) ^ (s - 1) * (Real.pi : ℂ) ^ (s - 1) := by
    rw [show -(1 - s) = s - 1 by ring]
    have := mul_cpow_ofReal_nonneg (a := 2) (b := Real.pi) (by norm_num) Real.pi_pos.le (s - 1)
    push_cast at this
    exact this
  have e2 : (2 : ℂ) ^ (s - 1) = (2 : ℂ) ^ s / 2 := by
    rw [cpow_sub _ _ (by norm_num), cpow_one]
  have e3 : Complex.cos ((Real.pi : ℂ) * (1 - s) / 2) = Complex.sin ((Real.pi : ℂ) * s / 2) := by
    rw [show (Real.pi : ℂ) * (1 - s) / 2 = (Real.pi : ℂ) / 2 - (Real.pi : ℂ) * s / 2 by ring]
    exact Complex.cos_pi_div_two_sub _
  rw [e1, e2, e3]
  field_simp

theorem gen_sq (z : ℂ) :
    ‖z + (starRingEnd ℂ) z‖ ^ 2 + ‖z - (starRingEnd ℂ) z‖ ^ 2 = 4 * ‖z‖ ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
  ring

theorem pos_aux : ∀ s : ℂ, (∀ n : ℕ, s ≠ n) → riemannZeta (1 - s) ≠ 0 →
    ((gPlus s).im = 0 ∧ (gMinus s).re = 0 ∧
      ‖gPlus s‖ ^ 2 + ‖gMinus s‖ ^ 2 = 4 * ‖chi s‖ ^ 2) ∧
    (gMinus s = 0 ↔ ‖gPlus s‖ = 2 * ‖chi s‖) ∧
    (gPlus (starRingEnd ℂ s) = gPlus s ∧ gMinus (starRingEnd ℂ s) = - gMinus s) ∧
    (riemannZeta s ≠ 0 →
      ((gMinus (1 - s) = 0 ↔ gMinus s = 0) ∧ (gPlus (1 - s) = 0 ↔ gPlus s = 0))) ∧
    (s.re = 1 / 2 → gMinus s = 0) := by
  intro s hs hz
  set z := riemannZeta (starRingEnd ℂ s) / riemannZeta (1 - s) with hzdef
  have hcz : (starRingEnd ℂ) z = riemannZeta s / riemannZeta (1 - starRingEnd ℂ s) := by
    rw [hzdef, map_div₀, riemannZeta_conj, Complex.conj_conj,
      show 1 - starRingEnd ℂ s = starRingEnd ℂ (1 - s) by simp, riemannZeta_conj]
  have hP : gPlus s = z + (starRingEnd ℂ) z := by rw [hcz]; rfl
  have hM : gMinus s = z - (starRingEnd ℂ) z := by rw [hcz]; rfl
  have hnz : ‖z‖ = ‖chi s‖ := by
    rw [hzdef, norm_div, riemannZeta_conj, Complex.norm_conj, fe s hs, norm_mul,
      mul_div_assoc, div_self (norm_ne_zero_iff.mpr hz), mul_one]
  have hsq : ‖gPlus s‖ ^ 2 + ‖gMinus s‖ ^ 2 = 4 * ‖chi s‖ ^ 2 := by
    rw [hP, hM, gen_sq, hnz]
  refine ⟨⟨?_, ?_, hsq⟩, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hP]; simp
  · rw [hM]; simp
  · constructor
    · intro h
      rw [h, norm_zero] at hsq
      have h0 : ‖gPlus s‖ ^ 2 = (2 * ‖chi s‖) ^ 2 := by linarith
      exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h0
    · intro h
      rw [h] at hsq
      have : ‖gMinus s‖ ^ 2 = 0 := by linarith
      exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)
  · simp only [gPlus, Complex.conj_conj]; ring
  · simp only [gMinus, Complex.conj_conj]; ring
  · intro _
    have hA : gMinus (1 - s) = ((starRingEnd ℂ) z)⁻¹ - z⁻¹ := by
      rw [hcz, hzdef, gMinus, inv_div, inv_div]
      congr 2 <;> simp
    have hB : gPlus (1 - s) = ((starRingEnd ℂ) z)⁻¹ + z⁻¹ := by
      rw [hcz, hzdef, gPlus, inv_div, inv_div]
      congr 2 <;> simp
    clear_value z
    rw [hA, hB, hM, hP, sub_eq_zero, sub_eq_zero, inv_inj, eq_comm, add_eq_zero_iff_eq_neg,
      add_eq_zero_iff_eq_neg, ← inv_neg, inv_inj]
    refine ⟨Iff.rfl, ?_⟩
    constructor
    · intro h; linear_combination h
    · intro h; linear_combination h
  · intro hre
    have h1 : 1 - s = starRingEnd ℂ s := by
      apply Complex.ext <;> simp [hre] <;> norm_num
    have h2 : 1 - starRingEnd ℂ s = s := by rw [← h1]; ring
    have hz' : riemannZeta (starRingEnd ℂ s) ≠ 0 := by rwa [← h1]
    have hs' : riemannZeta s ≠ 0 := by
      intro h; apply hz'; rw [riemannZeta_conj, h, map_zero]
    rw [gMinus, h1, h2, div_self hz', div_self hs', sub_self]

end OMA.S_mo_111199

theorem OMA.solution : type_of% @OMA.S_mo_111199.main := OMA.S_mo_111199.pos_aux
