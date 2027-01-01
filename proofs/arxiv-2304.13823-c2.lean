import OMAStatements.S_arxiv_2304_13823_c2
import Mathlib

namespace WG00f

open OMA.S_arxiv_2304_13823_c2

lemma syl_ge (m : ℕ) : 2 ≤ syl m := by
  induction m with
  | zero => simp [syl]
  | succ m ih =>
    simp only [syl]
    have : 1 ≤ syl m - 1 := by omega
    nlinarith

lemma syl_prod (m : ℕ) : syl m = (∏ i ∈ Finset.range m, syl i) + 1 := by
  induction m with
  | zero => simp [syl]
  | succ m ih =>
    rw [Finset.prod_range_succ]
    have h2 := syl_ge m
    have hp : ∏ i ∈ Finset.range m, syl i = syl m - 1 := by omega
    rw [hp]
    simp only [syl]
    ring

lemma dvd_pred (i j : ℕ) (h : i < j) : syl i ∣ syl j - 1 := by
  have hp := syl_prod j
  have : syl j - 1 = ∏ k ∈ Finset.range j, syl k := by omega
  rw [this]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_range.2 h)

lemma recip_sum (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), (1 : ℚ) / syl i) + 1 / ((syl (n + 1) : ℚ) - 1) = 1 := by
  induction n with
  | zero =>
    simp [syl]
    norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h2 := syl_ge (n + 1)
    have e : (syl (n + 2) : ℚ) - 1 = (syl (n + 1) : ℚ) * ((syl (n + 1) : ℚ) - 1) := by
      show ((syl (n + 1) * (syl (n + 1) - 1) + 1 : ℕ) : ℚ) - 1 = _
      push_cast [Nat.cast_sub (by omega : 1 ≤ syl (n + 1))]
      ring
    rw [e]
    have hs : (2 : ℚ) ≤ syl (n + 1) := by exact_mod_cast h2
    have h1 : (syl (n + 1) : ℚ) - 1 ≠ 0 := by linarith
    have h0 : (syl (n + 1) : ℚ) ≠ 0 := by linarith
    have key : 1 / (syl (n + 1) : ℚ) + 1 / ((syl (n + 1) : ℚ) * ((syl (n + 1) : ℚ) - 1)) =
        1 / ((syl (n + 1) : ℚ) - 1) := by
      field_simp
      ring
    linarith [ih, key]

end WG00f

open WG00f OMA.S_arxiv_2304_13823_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2304_13823_c2.main := by
  refine ⟨syl_prod, ?_, recip_sum, ?_, ?_, ?_, ?_, by norm_num, ?_, by norm_num, ?_⟩
  · intro i j h
    obtain ⟨q, hq⟩ := dvd_pred i j h
    have h2 := syl_ge j
    have e : syl j = syl i * q + 1 := by omega
    rw [e]
    simp
  · intro n
    have h := recip_sum n
    have hs : ∀ i, ((syl i : ℚ) - 1) / syl i = 1 - 1 / syl i := by
      intro i
      have : (syl i : ℚ) ≠ 0 := by
        have := syl_ge i
        positivity
      field_simp
    have h2 := syl_ge (n + 1)
    have hs2 : (2 : ℚ) ≤ syl (n + 1) := by exact_mod_cast h2
    have hlast : ((syl (n + 1) : ℚ) - 2) / ((syl (n + 1) : ℚ) - 1) =
        1 - 1 / ((syl (n + 1) : ℚ) - 1) := by
      have : (syl (n + 1) : ℚ) - 1 ≠ 0 := by linarith
      field_simp
      ring
    simp only [hs, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one, hlast]
    push_cast
    linarith
  · intro n i hi
    exact dvd_pred i (n + 1) (by omega)
  · intro n
    have h := recip_sum n
    have h2 := syl_ge (n + 1)
    have hs2 : (2 : ℚ) ≤ syl (n + 1) := by exact_mod_cast h2
    have hd : (syl (n + 1) : ℚ) - 1 ≠ 0 := by linarith
    have e : ∑ i ∈ Finset.range (n + 1), ((syl (n + 1) : ℚ) - 1) / syl i =
        ((syl (n + 1) : ℚ) - 1) * ∑ i ∈ Finset.range (n + 1), (1 : ℚ) / syl i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [e]
    have h' : ∑ i ∈ Finset.range (n + 1), (1 : ℚ) / syl i = 1 - 1 / ((syl (n + 1) : ℚ) - 1) := by
      linarith
    rw [h']
    field_simp
    ring
  · funext i
    fin_cases i <;> simp [A2, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · funext i
    fin_cases i <;> simp [A2, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · rw [Matrix.det_succ_row_zero]
    simp [A2, Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove]
