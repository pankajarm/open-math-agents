import OMAStatements.S_mo_365050
import Mathlib

namespace W208

open OMA.S_mo_365050

theorem wpos {n : ℕ} (w : Fin n → Bool) (k : ℕ) : 0 < wealth (1 / 2 : ℝ) 4 w k := by
  unfold wealth
  apply Finset.prod_pos
  intro i _
  split_ifs <;> norm_num

theorem wsucc {n : ℕ} (a b : ℝ) (w : Fin n → Bool) (k : ℕ) :
    wealth a b w (k + 1) =
      wealth a b w k * (if h : k < n then (if w ⟨k, h⟩ then a else b) else 1) := by
  unfold wealth
  rw [Finset.prod_range_succ]

theorem term_le {m : ℕ} (w : Fin (m + 1) → Bool) :
    wealth (1 / 2 : ℝ) 4 w (m + 1) /
      (∑ k ∈ Finset.range (m + 1), wealth (1 / 2 : ℝ) 4 w k) ^ 2 ≤ 4 := by
  set D := ∑ k ∈ Finset.range (m + 1), wealth (1 / 2 : ℝ) 4 w k with hD
  have hP := wpos w m
  have hx : (if h : m < m + 1 then (if w ⟨m, h⟩ then (1 / 2 : ℝ) else 4) else 1) ≤ 4 := by
    split_ifs <;> norm_num
  have hD1 : wealth (1 / 2 : ℝ) 4 w m ≤ D :=
    Finset.single_le_sum (f := fun k => wealth (1 / 2 : ℝ) 4 w k)
      (fun k _ => (wpos w k).le) (Finset.mem_range.mpr (Nat.lt_succ_self m))
  have hD0 : wealth (1 / 2 : ℝ) 4 w 0 ≤ D :=
    Finset.single_le_sum (f := fun k => wealth (1 / 2 : ℝ) 4 w k)
      (fun k _ => (wpos w k).le) (Finset.mem_range.mpr (Nat.succ_pos m))
  have h0 : wealth (1 / 2 : ℝ) 4 w 0 = 1 := by simp [wealth]
  rw [h0] at hD0
  have hDpos : 0 < D := by linarith
  rw [wsucc, div_le_iff₀ (by positivity)]
  have : wealth (1 / 2 : ℝ) 4 w m ≤ D ^ 2 := by nlinarith
  nlinarith
  
theorem Q_le (m : ℕ) : quotientExpectation (1 / 2 : ℝ) 4 (m + 1) ≤ 4 := by
  unfold quotientExpectation
  rw [div_le_iff₀ (by positivity)]
  calc (∑ w : Fin (m + 1) → Bool, wealth (1 / 2 : ℝ) 4 w (m + 1) /
        (∑ k ∈ Finset.range (m + 1), wealth (1 / 2 : ℝ) 4 w k) ^ 2)
      ≤ ∑ w : Fin (m + 1) → Bool, (4 : ℝ) := Finset.sum_le_sum (fun w _ => term_le w)
    _ = 4 * 2 ^ (m + 1) := by simp [mul_comm]

theorem Q_nonneg (n : ℕ) : 0 ≤ quotientExpectation (1 / 2 : ℝ) 4 n := by
  unfold quotientExpectation
  apply div_nonneg _ (by positivity)
  apply Finset.sum_nonneg
  intro w _
  exact div_nonneg (wpos w n).le (sq_nonneg _)

theorem G_eq (n : ℕ) : guessedNormalizer (1 / 2 : ℝ) 4 n = (9 / 8 : ℝ) ^ n := by
  unfold guessedNormalizer
  have hw : ∀ w : Fin n → Bool, 1 / wealth (1 / 2 : ℝ) 4 w n =
      ∏ i : Fin n, (if w i then (2 : ℝ) else 1 / 4) := by
    intro w
    unfold wealth
    rw [Finset.prod_range (fun i => if h : i < n then (if w ⟨i, h⟩ then (1 / 2 : ℝ) else 4) else 1)]
    rw [one_div, ← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro i _
    simp only [i.isLt, dif_pos]
    split_ifs <;> norm_num
  simp only [hw]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (j : Bool) => if j then (2 : ℝ) else 1 / 4)]
  simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rw [← div_pow]
  norm_num

end W208

open W208 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_365050.main) := by
  intro H
  obtain ⟨c, hc, ht⟩ := H (1 / 2) 4 (by norm_num) (by norm_num) (by norm_num)
  have h0 : Filter.Tendsto
      (fun n : ℕ => OMA.S_mo_365050.quotientExpectation (1 / 2 : ℝ) 4 n /
        OMA.S_mo_365050.guessedNormalizer (1 / 2 : ℝ) 4 n) Filter.atTop (nhds 0) := by
    have hg : Filter.Tendsto (fun n : ℕ => 4 * (8 / 9 : ℝ) ^ n) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 8 / 9)
        (by norm_num)).const_mul 4
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
    · exact Filter.Eventually.of_forall fun n => by
        rw [G_eq]
        exact div_nonneg (Q_nonneg n) (by positivity)
    · rw [Filter.eventually_atTop]
      refine ⟨1, fun n hn => ?_⟩
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [G_eq, div_le_iff₀ (by positivity), mul_assoc, ← mul_pow]
      norm_num
      exact Q_le m
  have := tendsto_nhds_unique ht h0
  linarith
