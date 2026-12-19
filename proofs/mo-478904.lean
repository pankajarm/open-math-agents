import OMAStatements.S_mo_478904
import Mathlib
-- Credit: @pankajarm

open Complex
open scoped Real

namespace OMA.S_mo_478904

lemma F_conj (u : ℂ) : (starRingEnd ℂ) (F u) = F ((starRingEnd ℂ) u) := by
  simp only [F, ordinaryHypergeometric_eq_tsum, Complex.conj_tsum]
  congr 1
  funext n
  rw [Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal, map_pow]

lemma tprod_conj (g : ℕ → ℂ) (hg : ∀ n, (starRingEnd ℂ) (g n) = g n) :
    (starRingEnd ℂ) (∏' n, g n) = ∏' n, g n := by
  by_cases hm : Multipliable g
  · have h1 := hm.hasProd.map (starRingEnd ℂ) Complex.continuous_conj
    have h2 : ((starRingEnd ℂ) ∘ g) = g := funext hg
    rw [h2] at h1
    exact (h1.tprod_eq).symm
  · rw [tprod_eq_one_of_not_multipliable hm, map_one]

lemma tau_coe : (tau : ℂ) = (1 + I) / 2 := rfl

lemma q_val : cexp (2 * π * I * (tau : ℂ)) = ((-Real.exp (-π) : ℝ) : ℂ) := by
  rw [tau_coe]
  have : 2 * (π : ℂ) * I * ((1 + I) / 2) = ((-π : ℝ) : ℂ) + π * I := by
    push_cast
    ring_nf
    rw [I_sq]
    ring
  rw [this, Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp]
  push_cast
  ring

lemma q_conj : (starRingEnd ℂ) (cexp (2 * π * I * (tau : ℂ))) = cexp (2 * π * I * (tau : ℂ)) := by
  rw [q_val, Complex.conj_ofReal]

lemma qParam_conj : (starRingEnd ℂ) (Function.Periodic.qParam 1 (tau : ℂ)) =
    Function.Periodic.qParam 1 (tau : ℂ) := by
  have : Function.Periodic.qParam 1 (tau : ℂ) = cexp (2 * π * I * (tau : ℂ)) := by
    simp [Function.Periodic.qParam]
  rw [this, q_conj]

lemma E4_conj : (starRingEnd ℂ) (ModularForm.E₄ tau) = ModularForm.E₄ tau := by
  rw [EisensteinSeries.q_expansion_bernoulli (by norm_num) (by decide) tau]
  simp only [map_sub, map_one, map_mul, map_div₀, map_ofNat, map_ratCast, Complex.conj_tsum,
    map_natCast, map_zpow₀, q_conj]

lemma disc_conj : (starRingEnd ℂ) (ModularForm.eta tau ^ 24) = ModularForm.eta tau ^ 24 := by
  have h := ModularForm.discriminant_eq_q_prod tau
  have h' : ModularForm.discriminant tau = ModularForm.eta tau ^ 24 := rfl
  rw [← h', h, map_mul, qParam_conj]
  congr 1
  apply tprod_conj
  intro n
  rw [map_pow, map_sub, map_one, map_pow, qParam_conj]

lemma j_conj : (starRingEnd ℂ) (j₁A tau) = j₁A tau := by
  have : j₁A tau = ModularForm.E₄ tau ^ 3 / ModularForm.eta tau ^ 24 := by
    rw [j₁A, div_pow, ← pow_mul]
  rw [this, map_div₀, map_pow, E4_conj, disc_conj]

theorem disproof_aux : ¬ ((F (1 - alpha₁ tau) / F (alpha₁ tau)) ^ 2 = -((tau : ℂ) ^ 2)) := by
  intro H
  have hR : -((tau : ℂ) ^ 2) = -I / 2 := by
    rw [tau_coe]; ring_nf; rw [I_sq]; ring
  rw [hR] at H
  set r : ℂ := 1 - 1728 / j₁A tau with hr
  have hrc : (starRingEnd ℂ) r = r := by
    rw [hr, map_sub, map_one, map_div₀, j_conj, map_ofNat]
  have hrim : r.im = 0 := Complex.conj_eq_iff_im.mp hrc
  set s : ℂ := r ^ (1 / 2 : ℂ) with hs
  have hs2 : s ^ 2 = r := by
    rw [hs, show (1 / 2 : ℂ) = ((2 : ℕ) : ℂ)⁻¹ by norm_num]
    exact Complex.cpow_nat_inv_pow r (by norm_num)
  have hab : s.re * s.im = 0 := by
    have := congrArg Complex.im hs2
    rw [hrim, pow_two, Complex.mul_im] at this
    linarith
  have hα : alpha₁ tau = (1 - s) / 2 := rfl
  rw [hα] at H
  rcases mul_eq_zero.mp hab with ha | hb
  · -- s purely imaginary
    have hsc : (starRingEnd ℂ) s = -s := by
      apply Complex.ext <;> simp [ha]
    have h1 : F (1 - (1 - s) / 2) = (starRingEnd ℂ) (F ((1 - s) / 2)) := by
      rw [F_conj]; congr 1
      rw [map_div₀, map_sub, map_one, hsc, map_ofNat]; ring
    rw [h1] at H
    have hn := congrArg (fun z : ℂ => ‖z‖) H
    rw [norm_pow, norm_div, Complex.norm_conj] at hn
    have hI : ‖-I / 2‖ = 1 / 2 := by simp
    rw [hI] at hn
    by_cases h0 : ‖F ((1 - s) / 2)‖ = 0
    · rw [h0] at hn; norm_num at hn
    · rw [div_self h0] at hn; norm_num at hn
  · -- s real
    have hsc : (starRingEnd ℂ) s = s := Complex.conj_eq_iff_im.mpr hb
    have hc := congrArg (starRingEnd ℂ) H
    rw [map_pow, map_div₀, F_conj, F_conj] at hc
    have e1 : (starRingEnd ℂ) (1 - (1 - s) / 2) = 1 - (1 - s) / 2 := by
      rw [map_sub, map_one, map_div₀, map_sub, map_one, hsc, map_ofNat]
    have e2 : (starRingEnd ℂ) ((1 - s) / 2) = (1 - s) / 2 := by
      rw [map_div₀, map_sub, map_one, hsc, map_ofNat]
    rw [e1, e2, H, map_div₀, map_neg, Complex.conj_I, map_ofNat] at hc
    have := congrArg Complex.im hc
    norm_num at this

end OMA.S_mo_478904

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_478904.main) := OMA.S_mo_478904.disproof_aux
