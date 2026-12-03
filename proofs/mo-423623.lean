import OMAStatements.S_mo_423623
import Mathlib

namespace OMA.W294

open OMA.S_mo_423623

theorem cover (n : ℕ) (b s : ℝ) (hs : s ≠ 0) (x : Fin n → ℝ)
    (hw0 : 0 ≤ 1 - ∑ j, (x j - b) / s) (hw : ∀ j, 0 ≤ (x j - b) / s) :
    x ∈ convexHull ℝ (Set.range (vertices n b s)) := by
  let w : Option (Fin n) → ℝ := fun o => match o with
    | none => 1 - ∑ j, (x j - b) / s
    | some i => (x i - b) / s
  have hw' : ∀ o, 0 ≤ w o := by
    intro o; cases o with
    | none => exact hw0
    | some i => exact hw i
  have hsum : ∑ o, w o = 1 := by
    rw [Fintype.sum_option]; simp [w]
  have hx : x = ∑ o, w o • vertices n b s o := by
    funext j
    rw [Fintype.sum_option]
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, vertices, w]
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    rw [← Finset.sum_mul]
    field_simp
    ring
  rw [hx]
  exact (convex_convexHull ℝ _).sum_mem (fun o _ => hw' o) (by simpa using hsum)
    (fun o _ => subset_convexHull ℝ _ (Set.mem_range_self o))

end OMA.W294

open OMA.S_mo_423623 in
theorem OMA.solution : type_of% @OMA.S_mo_423623.main := by
  intro n hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  simp only
  refine ⟨?_, ?_⟩
  · intro v j
    cases v with
    | none =>
      simp only [vertices]
      constructor
      · rw [abs_zero]; positivity
      · rw [abs_one]; linarith
    | some i =>
      simp only [vertices]
      constructor
      · split_ifs
        · rw [zero_add, abs_of_nonneg (by positivity)]
        · simp; positivity
      · split_ifs
        · rw [abs_le]; constructor <;> linarith
        · simp; linarith
  · intro x hx
    have hr : (n : ℝ) / 2 ≠ 0 := by positivity
    have hr' : (0 : ℝ) < (n : ℝ) / 2 := by positivity
    have hsum : ∑ j, x j + ∑ j, (1 - x j) = n := by
      rw [← Finset.sum_add_distrib]; simp
    rcases le_total (∑ j, x j) ((n : ℝ) / 2) with h | h
    · left
      apply OMA.W294.cover n 0 _ hr
      · rw [← Finset.sum_div, sub_nonneg, div_le_one hr']
        simpa using h
      · intro j; simp only [sub_zero]; exact div_nonneg (hx j).1 hr'.le
    · right
      have hneg : -((n : ℝ) / 2) ≠ 0 := neg_ne_zero.mpr hr
      apply OMA.W294.cover n 1 _ hneg
      · rw [← Finset.sum_div, sub_nonneg]
        have : ∑ j, (x j - 1) / -((n : ℝ) / 2) = (∑ j, (1 - x j)) / ((n : ℝ) / 2) := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl (fun j _ => by rw [div_neg, ← neg_div, neg_sub])
        rw [← Finset.sum_div] at this
        rw [this, div_le_one hr']
        linarith
      · intro j
        rw [div_neg, ← neg_div, neg_sub]
        exact div_nonneg (by linarith [(hx j).2]) hr'.le
