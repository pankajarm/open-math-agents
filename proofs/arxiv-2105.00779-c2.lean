import OMAStatements.S_arxiv_2105_00779_c2
import Mathlib

namespace W2105

open Filter OMA.S_arxiv_2105_00779_c2

lemma denom_pos (c t : ℝ) (h0 : 0 < c) (h1 : c < 1) : 0 < 1 - c + c * Real.exp t := by
  have := Real.exp_pos t
  nlinarith [mul_pos h0 this]

lemma sol_pos (c t : ℝ) (h0 : 0 < c) (h1 : c < 1) : 0 < orderOneSolution c t := by
  unfold orderOneSolution
  exact div_pos (mul_pos h0 (Real.exp_pos t)) (denom_pos c t h0 h1)

lemma sol_lt_one (c t : ℝ) (h0 : 0 < c) (h1 : c < 1) : orderOneSolution c t < 1 := by
  unfold orderOneSolution
  rw [div_lt_one (denom_pos c t h0 h1)]
  linarith

lemma sol_deriv (c t : ℝ) (h0 : 0 < c) (h1 : c < 1) :
    HasDerivAt (orderOneSolution c)
      (orderOneSolution c t * (1 - orderOneSolution c t)) t := by
  have hD := denom_pos c t h0 h1
  have hnum : HasDerivAt (fun s => c * Real.exp s) (c * Real.exp t) t :=
    (Real.hasDerivAt_exp t).const_mul c
  have hden : HasDerivAt (fun s => 1 - c + c * Real.exp s) (c * Real.exp t) t := by
    simpa using hnum.const_add (1 - c)
  have h := hnum.div hden hD.ne'
  have heq : orderOneSolution c t * (1 - orderOneSolution c t) =
      (c * Real.exp t * (1 - c + c * Real.exp t) - c * Real.exp t * (c * Real.exp t)) /
        (1 - c + c * Real.exp t) ^ 2 := by
    unfold orderOneSolution
    field_simp
  rw [heq]
  exact h

lemma sol_cont (c : ℝ) (h0 : 0 < c) (h1 : c < 1) : Continuous (orderOneSolution c) := by
  unfold orderOneSolution
  exact Continuous.div (continuous_const.mul Real.continuous_exp)
    (continuous_const.add (continuous_const.mul Real.continuous_exp))
    (fun t => (denom_pos c t h0 h1).ne')

lemma sol_alt (c : ℝ) (h0 : 0 < c) (h1 : c < 1) :
    orderOneSolution c = fun t => c / ((1 - c) * Real.exp (-t) + c) := by
  funext t
  unfold orderOneSolution
  have he := Real.exp_pos t
  have hne : Real.exp (-t) * Real.exp t = 1 := by
    rw [← Real.exp_add]; simp
  have hD := denom_pos c t h0 h1
  have hD2 : 0 < (1 - c) * Real.exp (-t) + c := by
    have := Real.exp_pos (-t)
    nlinarith [mul_pos (sub_pos.mpr h1) this]
  rw [div_eq_div_iff hD.ne' hD2.ne']
  have : (1 - c + c * Real.exp t) = ((1 - c) * Real.exp (-t) + c) * Real.exp t := by
    rw [add_mul, mul_assoc, hne]; ring
  rw [this]; ring

end W2105

open W2105 OMA.S_arxiv_2105_00779_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2105_00779_c2.main := by
  intro c h0 h1
  refine ⟨fun t _ => ⟨sol_pos c t h0 h1, sol_lt_one c t h0 h1, ?_⟩, ?_⟩
  · have hint : IntervalIntegrable
        (fun s => orderOneSolution c s * (1 - orderOneSolution c s)) MeasureTheory.volume 0 t := by
      apply Continuous.intervalIntegrable
      exact (sol_cont c h0 h1).mul (continuous_const.sub (sol_cont c h0 h1))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => sol_deriv c s h0 h1) hint]
    have h00 : orderOneSolution c 0 = c := by
      unfold orderOneSolution; simp
    rw [h00]; ring
  · rw [sol_alt c h0 h1]
    have hlim : Filter.Tendsto (fun t : ℝ => (1 - c) * Real.exp (-t) + c) Filter.atTop
        (nhds ((1 - c) * 0 + c)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (1 - c)).add_const c
    have h2 := (tendsto_const_nhds (x := c)).div hlim (by simp [h0.ne'])
    have hc : c / ((1 - c) * 0 + c) = 1 := by
      simp [h0.ne']
    rw [hc] at h2
    exact h2
