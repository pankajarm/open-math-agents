import OMAStatements.S_mo_477681_c2
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open OMA.S_mo_477681_c2

private noncomputable def w (i : ℕ) : ℝ := 1 / (((i : ℝ)+1)*((i : ℝ)+2))

private theorem mellinBound (a b : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    1/(2*(a^2+b^2)^2) ≤ (1/(a*(a+1)))*(1/(b*(b+1)))/2 := by
  have a0 : 0 < a := by linarith
  have b0 : 0 < b := by linarith
  have e := mul_le_mul (show a*(a+1) ≤ 2*a^2 by nlinarith)
    (show b*(b+1) ≤ 2*b^2 by nlinarith) (by positivity) (by positivity)
  field_simp
  nlinarith [sq_nonneg (a^2-b^2)]

private theorem tel (n : ℕ) :
    ∑ i ∈ Finset.range n, w i = 1 - 1/((n:ℝ)+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,w,Nat.cast_succ]
    field_simp
    ring

private theorem wb (n : ℕ) :
    0 ≤ ∑ i ∈ Finset.range n, w i ∧ ∑ i ∈ Finset.range n, w i ≤ 1 := by
  constructor
  · apply Finset.sum_nonneg
    intro i _
    unfold w
    positivity
  rw [tel]
  exact sub_le_self _ (by positivity)

theorem OMA.solution : type_of% @OMA.S_mo_477681_c2.main := by
  let S : Set ℝ := {s | ∃ m n, s = rect m n}
  have U : (1/2:ℝ) ∈ upperBounds S := by
    rintro x ⟨m,n,rfl⟩
    calc
      rect m n ≤ ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n, w i * w j / 2 := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        unfold term w
        simpa only [add_assoc,one_add_one_eq_two] using
          mellinBound ((i:ℝ)+1) ((j:ℝ)+1) (by simp) (by simp)
      _ = (∑ i ∈ Finset.range m, w i) * (∑ j ∈ Finset.range n, w j) / 2 := by
        simp_rw [← Finset.sum_div,← Finset.mul_sum,← Finset.sum_mul]
      _ ≤ 1/2 := by
        have h := mul_le_mul (wb m).2 (wb n).2 (wb n).1 (by norm_num)
        linarith
  have low : (1/8:ℝ) ∈ S := ⟨1,1,by norm_num [rect,term]⟩
  have h : IsLUB S (sSup S) := isLUB_csSup ⟨_,low⟩ ⟨_,U⟩
  refine ⟨_,h,h.1 low,h.2 U,?_⟩
  linarith [h.1 low]
