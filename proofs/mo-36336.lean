import OMAStatements.S_mo_36336
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Pow.Real

theorem OMA.solution : type_of% @OMA.S_mo_36336.main := by
  refine ⟨?_, ?_⟩
  · intro u s hu hs v vbar hv
    have hu0 : 0 < u := by linarith
    have hlog : 0 < Real.log u := Real.log_pos hu
    have hinv : u⁻¹ < 1 := inv_lt_one_of_one_lt₀ hu
    have hinv0 : 0 < u⁻¹ := inv_pos.mpr hu0
    have hsabs : |s| = 1 := by rcases hs with rfl | rfl <;> simp
    have key1 : |Real.log u| = Real.log u := abs_of_pos hlog
    have key2 : |Real.log u⁻¹| = Real.log u := by rw [Real.log_inv, abs_neg, key1]
    have hexp : Real.exp (Real.log u) = u := Real.exp_log hu0
    have m1 : max 1 u = u := max_eq_right hu.le
    have m2 : max 1 u⁻¹ = 1 := max_eq_left hinv.le
    have habs : (|v| = u ∧ |vbar| = u⁻¹) ∨ (|v| = u⁻¹ ∧ |vbar| = u) := by
      rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; exact ⟨abs_of_pos hu0, by rw [abs_mul, hsabs, one_mul, abs_of_pos hinv0]⟩
      · left
        exact ⟨by rw [abs_neg, abs_of_pos hu0],
          by rw [abs_neg, abs_mul, hsabs, one_mul, abs_of_pos hinv0]⟩
      · right; exact ⟨abs_of_pos hinv0, by rw [abs_mul, hsabs, one_mul, abs_of_pos hu0]⟩
      · right
        exact ⟨by rw [abs_neg, abs_of_pos hinv0],
          by rw [abs_neg, abs_mul, hsabs, one_mul, abs_of_pos hu0]⟩
    unfold OMA.S_mo_36336.quadMahler
    rcases habs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, key1, hexp, m1, m2, mul_one]; exact ⟨rfl, rfl⟩
    · rw [h1, h2, key2, hexp, m1, m2, one_mul]; exact ⟨rfl, rfl⟩
  · intro c C hc hC
    obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (Real.exp (Real.log C / (1 - c))))
    have hn1 : (1 : ℝ) < n := lt_of_le_of_lt (le_max_left _ _) hn
    have hn2 : Real.exp (Real.log C / (1 - c)) < n := lt_of_le_of_lt (le_max_right _ _) hn
    refine ⟨n, by exact_mod_cast hn1.le, ?_⟩
    intro u ubar
    have hS0 : 0 ≤ Real.sqrt ((n:ℝ)^2 + 4) := Real.sqrt_nonneg _
    have hsq : Real.sqrt ((n:ℝ)^2 + 4) ^ 2 = (n:ℝ)^2 + 4 := Real.sq_sqrt (by positivity)
    have hSn : (n:ℝ) < Real.sqrt ((n:ℝ)^2 + 4) := by nlinarith
    have hu_def : u = ((n:ℝ) + Real.sqrt ((n:ℝ)^2 + 4)) / 2 := rfl
    have hub_def : ubar = ((n:ℝ) - Real.sqrt ((n:ℝ)^2 + 4)) / 2 := rfl
    have hu1 : 1 < u := by rw [hu_def]; linarith
    have hu0 : 0 < u := by linarith
    have hnu : (n:ℝ) ≤ u := by rw [hu_def]; linarith
    have hprod : u * ubar = -1 := by rw [hu_def, hub_def]; linear_combination (-1/4) * hsq
    have hinv : u * u⁻¹ = 1 := mul_inv_cancel₀ hu0.ne'
    have hubar : ubar = -u⁻¹ := by linear_combination u⁻¹ * hprod - ubar * hinv
    have hinvlt : u⁻¹ < 1 := inv_lt_one_of_one_lt₀ hu1
    have hinv0 : 0 < u⁻¹ := inv_pos.mpr hu0
    have hQM : OMA.S_mo_36336.quadMahler u ubar = u := by
      unfold OMA.S_mo_36336.quadMahler
      rw [hubar, abs_neg, abs_of_pos hinv0, abs_of_pos hu0, max_eq_right hu1.le,
        max_eq_left hinvlt.le, mul_one]
    have hexp : Real.exp (Real.log u) = u := Real.exp_log hu0
    refine ⟨?_, hubar, hu1, by rw [hQM, hexp], ?_⟩
    · rw [hu_def]; linear_combination (1/4) * hsq
    · rw [hQM]
      have hlogn : Real.log C / (1 - c) < Real.log n := by
        rw [Real.lt_log_iff_exp_lt (by linarith)]; exact hn2
      have hlogu : Real.log (n:ℝ) ≤ Real.log u := Real.log_le_log (by linarith) hnu
      have h1c : 0 < 1 - c := by linarith
      have hkey : Real.log C < (1 - c) * Real.log u := by
        rw [div_lt_iff₀ h1c] at hlogn
        nlinarith
      calc C * Real.exp (c * Real.log u) = Real.exp (Real.log C + c * Real.log u) := by
            rw [Real.exp_add, Real.exp_log hC]
        _ < Real.exp (Real.log u) := Real.exp_lt_exp.mpr (by linarith)
        _ = u := hexp
