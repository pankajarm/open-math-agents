import OMAStatements.S_mo_472734
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_472734.main := by
  intro K _ _
  set n := Module.finrank ℚ K with hn
  have hd := NumberField.abs_discr_ge' K
  rw [← hn, Int.cast_abs] at hd
  have hr := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [← hn] at hr
  have hpi : (1 : ℝ) ≤ 4 / Real.pi := by
    rw [le_div_iff₀ Real.pi_pos]; linarith [Real.pi_le_four]
  have hnpos : 0 < n := Module.finrank_pos
  set A : ℝ := (n : ℝ) ^ n / (n.factorial : ℝ) with hA
  set B : ℝ := (Real.pi / 4) ^ ((n : ℝ) / 2) with hB
  have hApos : 0 < A := by positivity
  have hBpos : 0 < B := by positivity
  have hB2 : B ^ 2 = (Real.pi / 4) ^ n := by
    rw [hB, ← Real.rpow_mul_natCast (by positivity), ← Real.rpow_natCast]
    congr 1; push_cast; ring
  have hpow : (4 / Real.pi) ^ (2 * NumberField.InfinitePlace.nrComplexPlaces K) ≤
      (4 / Real.pi) ^ n := pow_le_pow_right₀ hpi (by omega)
  have hsq : (A * B) ^ 2 ≤ |((NumberField.discr K : ℤ) : ℝ)| := by
    refine le_trans ?_ hd
    rw [mul_pow, hB2, hA, div_pow, ← pow_mul, mul_comm n 2]
    have h1 : (Real.pi / 4) ^ n = 1 / (4 / Real.pi) ^ n := by
      rw [one_div, ← inv_pow, inv_div]
    rw [h1, div_mul_div_comm, mul_one, mul_comm ((n.factorial : ℝ) ^ 2)]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_right hpow (by positivity)
  have hone : (1 : ℝ) ≤ |((NumberField.discr K : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero K)
  change A * B ≤ _
  rcases le_or_gt (A * B) 1 with h | h
  · linarith
  · nlinarith
