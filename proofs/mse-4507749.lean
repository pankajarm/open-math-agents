import OMAStatements.S_mse_4507749
import Mathlib

namespace OMA.W249

lemma summ (n : ℕ) : Summable (fun k : ℕ => 1/((k:ℝ)+1)^(n+2)) := by
  have h := (Real.summable_one_div_nat_pow (p := n+2)).mpr (by omega)
  have h2 := (summable_nat_add_iff 1).mpr h
  simpa using h2

lemma expser (x : ℝ) : ∑' n : ℕ, x^(n+2)/((Nat.factorial (n+2) : ℕ) : ℝ) = Real.exp x - 1 - x := by
  have hs := Real.summable_pow_div_factorial x
  have h := hs.sum_add_tsum_nat_add 2
  have he : Real.exp x = ∑' n : ℕ, x ^ n / ((Nat.factorial n : ℕ) : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [he, ← h]
  simp [Finset.sum_range_succ]
  ring

end OMA.W249

theorem OMA.solution : type_of% @OMA.S_mse_4507749.main := by
  have hL : ∀ n : ℕ, ENNReal.ofReal (OMA.S_mse_4507749.zeta (n+2)/(Nat.factorial (n+2):ℝ)) =
      ∑' k : ℕ, ENNReal.ofReal ((1/((k:ℝ)+1))^(n+2)/(Nat.factorial (n+2):ℝ)) := by
    intro n
    unfold OMA.S_mse_4507749.zeta
    rw [← tsum_div_const]
    rw [ENNReal.ofReal_tsum_of_nonneg]
    · congr 1; ext k; congr 1; rw [one_div_pow]
    · intro k; positivity
    · exact (OMA.W249.summ n).div_const _
  simp_rw [hL]
  rw [ENNReal.tsum_comm]
  congr 1; ext k
  rw [← ENNReal.ofReal_tsum_of_nonneg]
  · rw [OMA.W249.expser]
  · intro n; positivity
  · exact ((Real.summable_pow_div_factorial (1/((k:ℝ)+1))).comp_injective (add_left_injective 2))
