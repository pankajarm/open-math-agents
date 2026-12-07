import OMAStatements.S_mo_457020
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_457020.main := by
  intro k
  apply not_intervalIntegrable_of_sub_inv_isBigO_punctured (c := 1)
  · apply Asymptotics.IsBigO.of_bound (5 * 2 ^ (2 * k))
    have hI : Set.Ioo (1/2 : ℝ) (3/2) ∈ 𝓝[≠] (1 : ℝ) :=
      nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num) (by norm_num))
    filter_upwards [hI, self_mem_nhdsWithin] with r hr hne
    obtain ⟨h1, h2⟩ := hr
    have hne' : r - 1 ≠ 0 := sub_ne_zero.2 hne
    have hpos : 0 < |r - 1| := abs_pos.2 hne'
    have hA : (1/2 : ℝ) ^ (2 * k + 1) ≤ r ^ (2 * k + 1) :=
      pow_le_pow_left₀ (by norm_num) h1.le _
    have hkey : (2 : ℝ) ^ (2 * k) * (1/2) ^ (2 * k + 1) = 1/2 := by
      rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num
    have hrpos : 0 < r ^ (2 * k + 1) := pow_pos (by linarith) _
    have hden : 1 - r ^ 2 = -((r - 1) * (1 + r)) := by ring
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_div, hden, abs_neg, abs_mul,
      abs_of_pos hrpos, abs_of_pos (by linarith : (0:ℝ) < 1 + r)]
    rw [inv_eq_one_div, div_le_iff₀ hpos, mul_div_assoc', div_mul_eq_mul_div,
      le_div_iff₀ (by positivity)]
    have : (5 : ℝ) * 2 ^ (2 * k) * r ^ (2 * k + 1) ≥ 5 / 2 := by
      have h0 : (0:ℝ) ≤ 2 ^ (2 * k) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hA h0]
    nlinarith
  · norm_num
  · rw [Set.uIcc_of_le (by norm_num)]; norm_num
