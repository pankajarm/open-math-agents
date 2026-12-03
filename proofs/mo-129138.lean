import OMAStatements.S_mo_129138
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_129138.main := by
  refine ⟨fun z hz => ?_, fun z w hz hw h => ?_⟩
  · have h1 : (1 : ℂ) - z ≠ 0 := by
      intro h0
      have : z = 1 := by linear_combination -h0
      rw [this] at hz
      simp at hz
    have hs := tsum_geometric_of_norm_lt_one hz
    have : (∑' n : ℕ, z ^ (n + 1)) = z * ∑' n : ℕ, z ^ n := by
      rw [← tsum_mul_left]
      congr 1
      funext n
      ring
    rw [this, hs, div_eq_mul_inv]
  · have h1 : (1 : ℂ) - z ≠ 0 := by
      intro h0
      have : z = 1 := by linear_combination -h0
      rw [this] at hz
      simp at hz
    have h2 : (1 : ℂ) - w ≠ 0 := by
      intro h0
      have : w = 1 := by linear_combination -h0
      rw [this] at hw
      simp at hw
    rw [div_eq_div_iff h1 h2] at h
    linear_combination h
