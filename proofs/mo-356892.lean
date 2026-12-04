import OMAStatements.S_mo_356892
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_356892.main := by
  intro choose r hr
  have hf : ∀ b, 0 < OMA.S_mo_356892.factor b ∧ OMA.S_mo_356892.factor b ≤ 1 / 2 := by
    intro b; unfold OMA.S_mo_356892.factor; split_ifs <;> norm_num
  have hb : ∀ n, 0 ≤ OMA.S_mo_356892.run choose r n ∧
      OMA.S_mo_356892.run choose r n ≤ (1 / 2 : ℝ) ^ n * r := by
    intro n
    induction n with
    | zero => simp [OMA.S_mo_356892.run, hr.1]
    | succ n ih =>
      simp only [OMA.S_mo_356892.run]
      obtain ⟨h1, h2⟩ := hf (choose n)
      refine ⟨mul_nonneg h1.le ih.1, ?_⟩
      calc OMA.S_mo_356892.factor (choose n) * OMA.S_mo_356892.run choose r n
          ≤ (1 / 2) * ((1 / 2 : ℝ) ^ n * r) := mul_le_mul h2 ih.2 ih.1 (by norm_num)
        _ = (1 / 2 : ℝ) ^ (n + 1) * r := by ring
  refine ⟨fun n => ⟨(hb n).1, ?_⟩, ?_, ?_⟩
  · calc _ ≤ (1 / 2 : ℝ) ^ n * r := (hb n).2
      _ ≤ 1 * 1 := mul_le_mul (pow_le_one₀ (by norm_num) (by norm_num)) hr.2 hr.1 (by norm_num)
      _ = 1 := by norm_num
  · have ht : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n * r) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).mul_const r
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun n => (hb n).1) (fun n => (hb n).2)
  · intro hr0 n
    induction n with
    | zero => simpa [OMA.S_mo_356892.run] using hr0
    | succ n ih => exact mul_pos (hf (choose n)).1 ih
