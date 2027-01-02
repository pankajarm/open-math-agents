import OMAStatements.S_arxiv_2309_09961_c2
import Mathlib

namespace W28b
open OMA.S_arxiv_2309_09961_c2 Polynomial

noncomputable def qf (c : ℝ) (x : E 1) : ℝ := c / 2 * ‖x‖ ^ 2

lemma grad_qf (c : ℝ) (x : E 1) : HasGradientAt (qf c) (c • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (c / 2)
  have e : (InnerProductSpace.toDual ℝ (E 1)) (c • x) = (c / 2) • 2 • (innerSL ℝ) x := by
    apply ContinuousLinearMap.ext
    intro y
    simp only [InnerProductSpace.toDual_apply_apply, real_inner_smul_left,
      ContinuousLinearMap.smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul]
    push_cast
    ring
  rw [e]
  exact h

lemma smooth_qf {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) : IsSmoothConvex 1 (qf c) := by
  refine ⟨?_, fun x => (grad_qf c x).differentiableAt, fun x y => ?_⟩
  · have := ((convexOn_univ_norm (E := E 1)).pow (fun x _ => norm_nonneg x) 2).smul
      (show 0 ≤ c / 2 by linarith)
    exact this
  · rw [(grad_qf c x).gradient, (grad_qf c y).gradient, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg h0]
    gcongr

lemma iter_qf {t : ℕ} (c : ℝ) (h : Fin t → ℝ) (x : E 1) (k : ℕ) :
    gdIter (qf c) 1 h x k =
      (∏ j ∈ Finset.range k, if hj : j < t then 1 - c * h ⟨j, hj⟩ else 1) • x := by
  induction k with
  | zero => simp [gdIter]
  | succ k ih =>
    rw [gdIter, Finset.prod_range_succ]
    split_ifs with hk
    · rw [(grad_qf c _).gradient, ih, smul_smul, smul_smul, ← sub_smul]
      congr 1
      ring
    · rw [ih, mul_one]

lemma iter_end {t : ℕ} (c : ℝ) (h : Fin t → ℝ) (x : E 1) :
    gdIter (qf c) 1 h x t = (∏ i, (1 - c * h i)) • x := by
  rw [iter_qf, Finset.prod_range]
  simp

/-- The test on the quadratic `c/2 ‖x‖²`, started at a unit vector. -/
lemma test {t : ℕ} {h : Fin t → ℝ} (hs : Straightforward h) {c : ℝ} (h0 : 0 < c) (h1 : c ≤ 1) :
    ∃ D0 : ℝ, 1 ≤ D0 ∧ ∀ D, D0 ≤ D →
      (∏ i, (1 - c * h i)) ^ 2 ≤ 1 - (∑ i, h i) / D ^ 2 * (c / 2) := by
  obtain ⟨Δ, hΔ, H⟩ := hs
  refine ⟨1 + 1 / Δ, by have := one_div_pos.2 hΔ; linarith, fun D hD => ?_⟩
  have hp := one_div_pos.2 hΔ
  have hD1 : 1 ≤ D := by linarith
  have hDp : 0 < D := by linarith
  let e : E 1 := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  have hδ : c / 2 ≤ 1 * D ^ 2 * Δ := by
    have a : 1 ≤ D * Δ := by
      have := mul_le_mul_of_nonneg_right hD hΔ.le
      rw [add_mul, one_div_mul_cancel hΔ.ne'] at this
      linarith
    nlinarith
  have hq0 : qf c 0 = 0 := by simp [qf]
  have hqe : qf c e = c / 2 := by simp [qf, he]
  have key := H 1 D one_pos hDp (c / 2) ⟨by positivity, hδ⟩ 1 (qf c) e 0 (smooth_qf h0.le h1)
    (by rw [sub_zero, he]; exact hD1) (by rw [hq0, hqe]; linarith)
    (by rw [(grad_qf c 0).gradient, smul_zero])
  rw [iter_end, hq0, qf, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs, one_mul] at key
  have hc : 0 < c / 2 := by positivity
  have : c / 2 * (∏ i, (1 - c * h i)) ^ 2 ≤
      c / 2 * (1 - (∑ i, h i) / D ^ 2 * (c / 2)) := by nlinarith
  exact le_of_mul_le_mul_left this hc

lemma prod_le {t : ℕ} {h : Fin t → ℝ} (hs : Straightforward h) {c : ℝ} (h0 : 0 ≤ c)
    (h1 : c ≤ 1) : |∏ i, (1 - c * h i)| ≤ 1 := by
  rcases h0.eq_or_lt with rfl | h0
  · simp
  obtain ⟨D0, hD0, H⟩ := test hs h0 h1
  rw [← sq_le_one_iff_abs_le_one]
  have hlim : Filter.Tendsto (fun D : ℝ => 1 - (∑ i, h i) / D ^ 2 * (c / 2)) Filter.atTop
      (nhds (1 - 0 * (c / 2))) := by
    refine tendsto_const_nhds.sub (Filter.Tendsto.mul_const _ ?_)
    exact Filter.Tendsto.div_atTop tendsto_const_nhds (Filter.tendsto_pow_atTop two_ne_zero)
  have := ge_of_tendsto hlim (Filter.eventually_atTop.2 ⟨D0, H⟩)
  simpa using this

lemma prod_lt {t : ℕ} {h : Fin t → ℝ} (hs : Straightforward h) (hS : 0 < ∑ i, h i) :
    (∏ i, (1 - 1 * h i)) ^ 2 < 1 := by
  obtain ⟨D0, hD0, H⟩ := test hs one_pos le_rfl
  have h1 := H D0 le_rfl
  have : 0 < (∑ i, h i) / D0 ^ 2 * (1 / 2) := by positivity
  linarith

noncomputable def P {t : ℕ} (h : Fin t → ℝ) : ℝ[X] := ∏ i, (C (1 - h i / 2) + C (h i / 2) * X)

lemma eval_P {t : ℕ} (h : Fin t → ℝ) (x : ℝ) :
    (P h).eval x = ∏ i, (1 - (1 - x) / 2 * h i) := by
  rw [P, eval_prod]
  apply Finset.prod_congr rfl
  intro i _
  simp
  ring

lemma deg_P {t : ℕ} (h : Fin t → ℝ) : (P h).degree ≤ t := by
  rw [P]
  refine (degree_prod_le _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => (1 : WithBot ℕ)) fun i _ => ?_).trans (by simp)
  rw [add_comm]
  exact degree_linear_le

lemma der_P {t : ℕ} (h : Fin t → ℝ) : (derivative (P h)).eval 1 = (∑ i, h i) / 2 := by
  rw [P, derivative_prod_finset, eval_finset_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  simp [eval_prod]

theorem sum_lt {t : ℕ} (ht : 1 ≤ t) {h : Fin t → ℝ} (hs : Straightforward h) :
    ∑ i, h i < 2 * (t : ℝ) ^ 2 := by
  have hb : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |(P h).eval x| ≤ 1 := by
    intro x hx
    rw [eval_P]
    exact prod_le hs (by linarith [hx.2]) (by linarith [hx.1])
  have hT : (derivative (Chebyshev.T ℝ t)).eval 1 = (t : ℝ) ^ 2 := by
    rw [Chebyshev.derivative_T_eval_one]; simp
  have h1 := Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one (k := 1) le_rfl (deg_P h) hb
  have h2 := Chebyshev.eval_iterate_derivative_eq_iff_of_bounded (k := 1) one_pos ht le_rfl
    (deg_P h) hb
  simp only [Function.iterate_one] at h1 h2
  rw [der_P, hT] at h1 h2
  refine lt_of_le_of_ne (by linarith) fun heq => ?_
  have h3 : P h = Chebyshev.T ℝ t := h2.1 (by linarith)
  have hS : 0 < ∑ i, h i := by
    rw [heq]
    have : (0 : ℝ) < t := by exact_mod_cast ht
    positivity
  have h4 := prod_lt hs hS
  have h5 := eval_P h (-1)
  rw [h3, Chebyshev.T_eval_neg_one] at h5
  have h6 : (((t : ℤ).negOnePow : ℤ) : ℝ) ^ 2 = 1 := by
    rcases Int.even_or_odd (t : ℤ) with h | h
    · rw [Int.negOnePow_even _ h]; simp
    · rw [Int.negOnePow_odd _ h]; simp
  have h7 : ∏ i, (1 - (1 - -1) / 2 * h i) = ∏ i, (1 - 1 * h i) := by
    apply Finset.prod_congr rfl
    intro i _
    ring
  rw [h7] at h5
  rw [← h5] at h4
  linarith

end W28b

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_09961_c2.main := by
  intro t ht h hs
  have hp : (0 : ℝ) < t := by exact_mod_cast ht
  have h1 := W28b.sum_lt ht hs
  refine ⟨h1, ?_, fun c hc => W28b.prod_le hs hc.1 hc.2⟩
  rw [div_lt_iff₀ hp]
  nlinarith
