import OMAStatements.S_mo_284929_c2
import Mathlib

open OMA.S_mo_284929_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_284929_c2.main := by
  refine ⟨fun d => by rw [N]; ring, fun d hd => ?_, by rw [N]; norm_num, fun d hd => ?_,
    fun d hd => ?_⟩
  · have hd' : (2 : ℚ) ≤ d := by exact_mod_cast hd
    have e : (1 / 2 : ℚ) * d * (d - 2) * (d - 3) * (d + 2) -
        ((1 / 2 : ℚ) * d ^ 4 - d ^ 3 - (9 / 2 : ℚ) * d ^ 2 + 9 * d) =
        -((1 / 2 : ℚ) * d * (d - 2) * (d - 3)) := by ring
    constructor
    · intro h
      have h0 : (1 / 2 : ℚ) * d * (d - 2) * (d - 3) = 0 := by linarith
      have hd0 : (d : ℚ) ≠ 0 := by positivity
      rcases mul_eq_zero.1 h0 with h1 | h1
      · rcases mul_eq_zero.1 h1 with h2 | h2
        · rcases mul_eq_zero.1 h2 with h3 | h3
          · norm_num at h3
          · exact absurd h3 hd0
        · left; exact_mod_cast (by linarith : (d : ℚ) = 2)
      · right; exact_mod_cast (by linarith : (d : ℚ) = 3)
    · rintro (rfl | rfl) <;> norm_num
  · have h6 : (6 : ℚ) ≤ d := by exact_mod_cast hd
    rw [N]
    nlinarith [sq_nonneg ((d : ℚ) - 6), mul_nonneg (by linarith : (0 : ℚ) ≤ d - 6)
      (sq_nonneg (d : ℚ)), mul_nonneg (by linarith : (0 : ℚ) ≤ d - 6) (by linarith : (0 : ℚ) ≤ d)]
  · have h2 : (2 : ℚ) ≤ d := by exact_mod_cast hd
    rw [N]
    nlinarith [sq_nonneg (d : ℚ), mul_nonneg (by linarith : (0 : ℚ) ≤ d - 2) (sq_nonneg (d : ℚ)),
      mul_nonneg (by linarith : (0 : ℚ) ≤ d - 2) (by linarith : (0 : ℚ) ≤ d)]
