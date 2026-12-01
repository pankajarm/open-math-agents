import OMAStatements.S_mo_215466
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_215466.main := by
  intro n r s x hs hn hx
  calc (∑ i : Fin n, (x i) ^ 2) ≤ ∑ _i : Fin n, s ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        have h := hx i
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = (n : ℝ) * s ^ 2 := by simp
    _ ≤ r ^ 2 := hn
