import OMAStatements.S_mse_4906692
import Mathlib
-- Credit: @pankajarm

open Filter

theorem OMA.x143_mse4906692_bd (C s : ℝ) (hC : 0 < C)
    (h : ∀ n : ℕ, 0 < n → C * (n : ℝ) ^ s ≤ |Real.sin n|) (n : ℕ) :
    0 ≤ OMA.S_mse_4906692.term n ∧
      OMA.S_mse_4906692.term n ≤ (C ^ 2)⁻¹ * (n : ℝ) ^ (-(3 + 2 * s)) := by
  unfold OMA.S_mse_4906692.term
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · constructor <;> simp <;> positivity
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hpow : 0 < (n : ℝ) ^ s := Real.rpow_pos_of_pos hn' s
    have h1 := h n hn
    have hc : 0 < C * (n : ℝ) ^ s := mul_pos hC hpow
    have hsq : (C * (n : ℝ) ^ s) ^ 2 ≤ (Real.sin n) ^ 2 := by
      rw [← sq_abs (Real.sin n)]
      exact pow_le_pow_left₀ hc.le h1 2
    have hs2 : 0 < (Real.sin n) ^ 2 := lt_of_lt_of_le (by positivity) hsq
    refine ⟨by positivity, ?_⟩
    have e1 : ((n : ℝ) ^ s) ^ 2 = (n : ℝ) ^ (s * 2) := by
      rw [Real.rpow_mul hn'.le, Real.rpow_two]
    have e2 : (n : ℝ) ^ (3 + 2 * s) = (n : ℝ) ^ 3 * ((n : ℝ) ^ s) ^ 2 := by
      rw [Real.rpow_add hn', e1, mul_comm s 2]
      congr 1
      exact_mod_cast Real.rpow_natCast (n : ℝ) 3
    have e : (C ^ 2)⁻¹ * (n : ℝ) ^ (-(3 + 2 * s)) = 1 / ((n : ℝ) ^ 3 * (C * (n : ℝ) ^ s) ^ 2) := by
      rw [Real.rpow_neg hn'.le, e2, mul_pow]
      field_simp
    rw [e]
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul_of_nonneg_left hsq (by positivity)

theorem OMA.solution : type_of% @OMA.S_mse_4906692.main := by
  intro C s hC h
  have hb := OMA.x143_mse4906692_bd C s hC h
  constructor
  · intro hs
    have hlim : Tendsto (fun n : ℕ => (C ^ 2)⁻¹ * (n : ℝ) ^ (-(3 + 2 * s))) atTop (nhds 0) := by
      have := (tendsto_rpow_neg_atTop (show 0 < 3 + 2 * s by linarith)).comp
        tendsto_natCast_atTop_atTop
      simpa using this.const_mul (C ^ 2)⁻¹
    exact squeeze_zero (fun n => (hb n).1) (fun n => (hb n).2) hlim
  · intro hs
    have hsum : Summable (fun n : ℕ => (C ^ 2)⁻¹ * (n : ℝ) ^ (-(3 + 2 * s))) :=
      (Real.summable_nat_rpow.2 (by linarith)).mul_left _
    exact Summable.of_nonneg_of_le (fun n => (hb n).1) (fun n => (hb n).2) hsum
