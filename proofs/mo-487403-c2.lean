import OMAStatements.S_mo_487403_c2
import Mathlib

namespace W5_487403

/-- `arctan 1, arctan 2, arctan 3, arctan 7` in terms of `π` and `θ = arctan (1/3)`. -/
lemma forms :
    Real.arctan 1 = Real.pi / 4 ∧
    Real.arctan 2 = Real.pi / 4 + Real.arctan (1 / 3) ∧
    Real.arctan 3 = Real.pi / 2 - Real.arctan (1 / 3) ∧
    Real.arctan 7 = Real.pi / 4 + 2 * Real.arctan (1 / 3) := by
  have e2 : Real.arctan 2 = Real.pi / 4 + Real.arctan (1 / 3) := by
    rw [← Real.arctan_one, Real.arctan_add (by norm_num)]; norm_num
  have e7 : Real.arctan 7 = Real.arctan 2 + Real.arctan (1 / 3) := by
    rw [Real.arctan_add (by norm_num)]; norm_num
  have e3 : Real.arctan 3 = Real.pi / 2 - Real.arctan (1 / 3) := by
    have := Real.arctan_inv_of_pos (by norm_num : (0:ℝ) < 3)
    rw [one_div]; linarith
  refine ⟨Real.arctan_one, e2, e3, ?_⟩
  rw [e7, e2]; ring

lemma identity :
    -15 * Real.arctan 1 ^ 3 + 10 * Real.arctan 2 ^ 3 + Real.arctan 3 ^ 3 - 3 * Real.arctan 7 ^ 3 +
        15 * Real.arctan (1 / 3) ^ 3 = 0 := by
  obtain ⟨h1, h2, h3, h7⟩ := forms
  rw [h1, h2, h3, h7]; ring

end W5_487403

open W5_487403 in
theorem OMA.solution : type_of% @OMA.S_mo_487403_c2.main := by
  refine ⟨identity, ![1, 2, 3, 7, 1 / 3], ![-15, 10, 1, -3, 15], ?_, ?_, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> norm_num at h <;> rfl
  · intro j; fin_cases j <;> norm_num
  · intro j; fin_cases j <;> norm_num
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
    push_cast
    linear_combination identity
