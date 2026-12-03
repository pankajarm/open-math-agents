import OMAStatements.S_mo_82118
import Mathlib

namespace OMA.W210

open OMA.S_mo_82118

lemma resp_bound (second : Bool) (r γ : ℝ) (hr : 0 < r) (hγ : 0 < γ) (m : ℕ) :
    |response second r γ m| ≤ 1 := by
  by_cases hm : m = 0
  · simp [response, hm]
  simp only [response, hm, if_false]
  have hm' : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hexp : 0 < ((m : ℝ) + 1) / m * r := by positivity
  have h2 : 1 < (2 : ℝ) ^ (((m : ℝ) + 1) / m * r) :=
    Real.one_lt_rpow (by norm_num) hexp
  have hneg : -((2 : ℝ) ^ (((m : ℝ) + 1) / m * r) - 1) / γ < 0 :=
    div_neg_of_neg_of_pos (by linarith) hγ
  have hz0 : 0 < Real.exp (-((2 : ℝ) ^ (((m : ℝ) + 1) / m * r) - 1) / γ) := Real.exp_pos _
  have hz1 : Real.exp (-((2 : ℝ) ^ (((m : ℝ) + 1) / m * r) - 1) / γ) < 1 := by
    have := Real.exp_lt_exp.mpr hneg
    rwa [Real.exp_zero] at this
  generalize Real.exp (-((2 : ℝ) ^ (((m : ℝ) + 1) / m * r) - 1) / γ) = z at hz0 hz1 ⊢
  have hw0 : 0 ≤ (m : ℝ) / ((m : ℝ) + 1) := by positivity
  have hw1 : (m : ℝ) / ((m : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hp1 : z ^ m ≤ z ^ (m - 1) :=
    pow_le_pow_of_le_one hz0.le hz1.le (Nat.sub_le _ _)
  have hp2 : z ^ (m - 1) ≤ 1 := pow_le_one₀ hz0.le hz1.le
  have hp3 : 0 ≤ z ^ m := by positivity
  cases second
  · simp only [Bool.false_eq_true, if_false]
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  · simp only [if_true]
    rw [abs_of_nonneg (mul_nonneg hw0 (by linarith))]
    nlinarith

end OMA.W210

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_82118.main := by
  intro n p hp r γ hr hγ second A E
  have hE : E = ∑ m, OMA.S_mo_82118.weight n p hp m * OMA.S_mo_82118.response second r γ m := by
    show ∫ m, _ ∂(PMF.binomial p hp n).toMeasure = _
    rw [PMF.integral_eq_sum]
    rfl
  refine ⟨hE, ?_⟩
  rw [hE, ← Finset.sum_add_sum_compl A, add_sub_cancel_left]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  have hw : 0 ≤ OMA.S_mo_82118.weight n p hp m := ENNReal.toReal_nonneg
  rw [abs_mul, abs_of_nonneg hw]
  exact mul_le_of_le_one_right hw (OMA.W210.resp_bound second r γ hr hγ _)
