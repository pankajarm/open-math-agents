import OMAStatements.S_mo_178008_c2
import Mathlib

namespace MO178008C2

open Complex

theorem term_bound (s : ℂ) (hs : 2 ≤ s.re) (n : ℕ) :
    0 ≤ (1 / (n : ℂ) ^ s).re + 1 / (n : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hs0 : s ≠ 0 := by
      intro h; rw [h] at hs; simp at hs; linarith
    simp [Complex.zero_cpow hs0]
  · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hnorm : ‖1 / (n : ℂ) ^ s‖ = 1 / (n : ℝ) ^ s.re := by
      rw [norm_div, norm_one, norm_natCast_cpow_of_pos hn]
    have hpow : (n : ℝ) ^ (2 : ℝ) ≤ (n : ℝ) ^ s.re :=
      Real.rpow_le_rpow_of_exponent_le h1 hs
    have hpos : (0 : ℝ) < (n : ℝ) ^ (2 : ℝ) := by positivity
    have hle : 1 / (n : ℝ) ^ s.re ≤ 1 / (n : ℝ) ^ 2 := by
      rw [show ((n : ℝ) ^ 2) = (n : ℝ) ^ (2 : ℝ) by norm_cast]
      exact one_div_le_one_div_of_le hpos hpow
    have hre := Complex.abs_re_le_norm (1 / (n : ℂ) ^ s)
    rw [hnorm] at hre
    have := neg_abs_le (1 / (n : ℂ) ^ s).re
    linarith

theorem bound (s : ℂ) (hs : 2 ≤ s.re) : 2 - Real.pi ^ 2 / 6 ≤ (riemannZeta s).re := by
  have hs1 : 1 < s.re := by linarith
  have hf : Summable (fun n : ℕ => 1 / (n : ℂ) ^ s) := Complex.summable_one_div_nat_cpow.mpr hs1
  have hfr : Summable (fun n : ℕ => (1 / (n : ℂ) ^ s).re) := (Complex.reCLM.summable hf)
  have hg : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) := Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hgt : ∑' n : ℕ, 1 / (n : ℝ) ^ 2 = Real.pi ^ 2 / 6 := hasSum_zeta_two.tsum_eq
  rw [zeta_eq_tsum_one_div_nat_cpow hs1, Complex.re_tsum hf]
  have hsum := hfr.add hg
  have h2 : (1 / ((1 : ℕ) : ℂ) ^ s).re + 1 / ((1 : ℕ) : ℝ) ^ 2 ≤
      ∑' n : ℕ, ((1 / (n : ℂ) ^ s).re + 1 / (n : ℝ) ^ 2) :=
    hsum.le_tsum 1 (fun j _ => term_bound s hs j)
  have h3 : ∑' n : ℕ, ((1 / (n : ℂ) ^ s).re + 1 / (n : ℝ) ^ 2) =
      (∑' n : ℕ, (1 / (n : ℂ) ^ s).re) + ∑' n : ℕ, 1 / (n : ℝ) ^ 2 := hfr.tsum_add hg
  have h4 : (1 / ((1 : ℕ) : ℂ) ^ s).re + 1 / ((1 : ℕ) : ℝ) ^ 2 = 2 := by
    simp; norm_num
  linarith

end MO178008C2

theorem OMA.solution : type_of% @OMA.S_mo_178008_c2.main := by
  have hpi : 0 < 2 - Real.pi ^ 2 / 6 := by
    have h1 := Real.pi_lt_d2
    have h2 := Real.pi_pos
    nlinarith
  refine ⟨MO178008C2.bound, hpi, ?_⟩
  ext s
  simp only [OMA.S_mo_178008_c2.reContour, Set.mem_inter_iff, Set.mem_ofPred_eq,
    Set.mem_empty_iff_false, iff_false, not_and]
  intro h0 hs
  have := MO178008C2.bound s hs
  linarith
