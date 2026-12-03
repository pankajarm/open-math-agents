import OMAStatements.S_mo_253004
import Mathlib

namespace OMA.W257

open MeasureTheory OMA.S_mo_253004

noncomputable def bb : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩

lemma bb_zero (y : ℝ) (hy : 2 ≤ |y|) : bb y = 0 := by
  have : y ∉ Function.support bb := by
    rw [bb.support_eq]
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero, not_lt]
    exact hy
  exact Function.notMem_support.mp this

lemma bb_one (y : ℝ) (hy : |y| ≤ 1) : bb y = 1 := by
  apply bb.one_of_mem_closedBall
  simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  exact hy

lemma bb_test : IsTest (fun x => bb x) :=
  ⟨bb.contDiff, bb.hasCompactSupport⟩

noncomputable def phi (ε : ℝ) (x : ℝ) : ℝ := x * bb (ε⁻¹ * x)

lemma phi_bound (ε : ℝ) (hε : 0 < ε) (x : ℝ) : |phi ε x| ≤ 2 * ε := by
  unfold phi
  rcases lt_or_ge |x| (2 * ε) with h | h
  · rw [abs_mul]
    have h1 : |bb (ε⁻¹ * x)| ≤ 1 := by
      rw [abs_of_nonneg bb.nonneg]; exact bb.le_one
    calc |x| * |bb (ε⁻¹ * x)| ≤ |x| * 1 := by gcongr
      _ ≤ 2 * ε := by linarith
  · have : bb (ε⁻¹ * x) = 0 := by
      apply bb_zero
      rw [abs_mul, abs_of_pos (inv_pos.mpr hε)]
      rw [le_inv_mul_iff₀ hε]; linarith
    rw [this]; simp; positivity

lemma phi_out (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (x : ℝ) (hx : x ∉ Set.Icc (-2 : ℝ) 2) :
    phi ε x = 0 := by
  unfold phi
  have hx' : 2 < |x| := by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hx | hx
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have : bb (ε⁻¹ * x) = 0 := by
    apply bb_zero
    rw [abs_mul, abs_of_pos (inv_pos.mpr hε)]
    rw [le_inv_mul_iff₀ hε]; nlinarith
  rw [this, mul_zero]

lemma phi_test (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) : IsTest (phi ε) := by
  refine ⟨?_, ?_⟩
  · unfold phi
    exact contDiff_id.mul (bb.contDiff.comp (contDiff_const.mul contDiff_id))
  · exact HasCompactSupport.intro isCompact_Icc (phi_out ε hε hε1)

lemma phi_deriv (ε : ℝ) (hε : 0 < ε) : deriv (phi ε) 0 = 1 := by
  have h : phi ε =ᶠ[nhds 0] id := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with x hx
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
    unfold phi
    rw [bb_one, mul_one, id]
    rw [abs_mul, abs_of_pos (inv_pos.mpr hε), inv_mul_le_iff₀ hε]; linarith
  rw [h.deriv_eq, deriv_id]

lemma int_bound (p : Measure ℝ) [IsLocallyFiniteMeasure p] (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    |∫ x, phi ε x ∂p| ≤ 2 * ε * p.real (Set.Icc (-2) 2) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (-2 : ℝ) 2)
    (fun x hx => phi_out ε hε hε1 x hx)]
  have := norm_setIntegral_le_of_norm_le_const (μ := p) (f := phi ε)
    (s := Set.Icc (-2 : ℝ) 2) (isCompact_Icc.measure_lt_top) (C := 2 * ε) (fun x _ => by
      rw [Real.norm_eq_abs]; exact phi_bound ε hε x)
  simpa [Real.norm_eq_abs] using this

/-- The derivative of the Dirac mass is not a signed Radon measure. -/
lemma key (p q : Measure ℝ) [IsLocallyFiniteMeasure p] [IsLocallyFiniteMeasure q] :
    ¬ ∀ φ, IsTest φ → deriv φ 0 = pair p q φ := by
  intro H
  set M := p.real (Set.Icc (-2) 2) + q.real (Set.Icc (-2) 2) with hM
  have hM0 : 0 ≤ M := by positivity
  set ε := 1 / (4 * M + 4) with hεdef
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by
    rw [hεdef, div_le_one (by positivity)]; linarith
  have h := H (phi ε) (phi_test ε hε hε1)
  rw [phi_deriv ε hε] at h
  unfold pair at h
  have h1 := int_bound p ε hε hε1
  have h2 := int_bound q ε hε hε1
  have h3 : 1 ≤ 2 * ε * M := by
    rw [hM, mul_add]
    have := abs_sub (∫ x, phi ε x ∂p) (∫ x, phi ε x ∂q)
    rw [← h, abs_one] at this
    linarith
  have h4 : 2 * ε * M < 1 := by
    rw [hεdef]
    rw [show 2 * (1 / (4 * M + 4)) * M = (2 * M) / (4 * M + 4) by ring,
      div_lt_one (by positivity)]
    linarith
  linarith

lemma int_deriv_zero (φ : ℝ → ℝ) (hφ : IsTest φ) : ∫ x, deriv φ x = 0 := by
  have hd : Differentiable ℝ φ := hφ.1.differentiable (by simp)
  have hc : Continuous (deriv φ) := hφ.1.continuous_deriv (by simp)
  apply integral_eq_zero_of_hasDerivAt_of_integrable (fun x => (hd x).hasDerivAt)
  · exact hc.integrable_of_hasCompactSupport hφ.2.deriv
  · exact hφ.1.continuous.integrable_of_hasCompactSupport hφ.2

noncomputable def posR : ℕ → Measure ℝ := fun k => if k = 1 then Measure.dirac 0 else 0
noncomputable def negR : ℕ → Measure ℝ := fun _ => 0
noncomputable def negR' : ℕ → Measure ℝ := fun k => if k = 1 then volume else 0

lemma posR_lf (k : ℕ) : IsLocallyFiniteMeasure (posR k) := by
  unfold posR; split_ifs <;> infer_instance
lemma negR_lf (k : ℕ) : IsLocallyFiniteMeasure (negR k) := by
  unfold negR; infer_instance
lemma negR'_lf (k : ℕ) : IsLocallyFiniteMeasure (negR' k) := by
  unfold negR'; split_ifs <;> infer_instance

noncomputable def R1 : Rep := ⟨1, posR, negR, posR_lf, negR_lf⟩
noncomputable def R2 : Rep := ⟨1, posR, negR', posR_lf, negR'_lf⟩

lemma act_R1 (φ : ℝ → ℝ) : R1.act φ = - deriv φ 0 := by
  simp [Rep.act, R1, Finset.sum_range_succ, pair, posR, negR, iteratedDeriv_one]

lemma act_R2 (φ : ℝ → ℝ) (hφ : IsTest φ) : R2.act φ = - deriv φ 0 := by
  simp [Rep.act, R2, Finset.sum_range_succ, pair, posR, negR', iteratedDeriv_one,
    int_deriv_zero φ hφ]

lemma act_zero (R : Rep) (h : R.n = 0) (φ : ℝ → ℝ) :
    R.act φ = pair (R.pos 0) (R.neg 0) φ := by
  simp [Rep.act, h]

lemma pair_swap (p q : Measure ℝ) (f : ℝ → ℝ) : pair p q f = - pair q p f := by
  unfold pair; ring

lemma minOrder (R : Rep) (hR : ∀ φ, IsTest φ → R.act φ = - deriv φ 0) (hn : R.n = 1) :
    MinimalOrder R := by
  intro R' h
  rw [hn]
  by_contra hlt
  have h0 : R'.n = 0 := by omega
  have := R'.pos_lf 0
  have := R'.neg_lf 0
  apply key (R'.neg 0) (R'.pos 0)
  intro φ hφ
  have := h φ hφ
  rw [act_zero R' h0, hR φ hφ, pair_swap] at this
  linarith

lemma sumMin (R : Rep) (hn : R.n = 1)
    (hR : ∀ φ, IsTest φ → (-1 : ℝ) ^ 1 * pair (R.pos 1) (R.neg 1) (iteratedDeriv 1 φ) =
      - deriv φ 0) : SummandsMinimal R := by
  intro k hk1 hk2 ⟨j, p, q, hj, hp, hq, H⟩
  have hk : k = 1 := by omega
  subst hk
  have hj0 : j = 0 := by omega
  subst hj0
  apply key q p
  intro φ hφ
  have := H φ hφ
  rw [hR φ hφ, pow_zero, one_mul, iteratedDeriv_zero, pair_swap] at this
  linarith

theorem neg : ¬ (type_of% @OMA.S_mo_253004.main) := by
  intro H
  have hS1 : SummandsMinimal R1 := sumMin R1 rfl (fun φ _ => by
    simp [R1, pair, posR, negR, iteratedDeriv_one])
  have hS2 : SummandsMinimal R2 := sumMin R2 rfl (fun φ hφ => by
    simp [R2, pair, posR, negR', iteratedDeriv_one, int_deriv_zero φ hφ])
  have hM1 : MinimalOrder R1 := minOrder R1 (fun φ _ => act_R1 φ) rfl
  have hM2 : MinimalOrder R2 := minOrder R2 act_R2 rfl
  have hSD : SameDist R1 R2 := fun φ hφ => by rw [act_R1, act_R2 φ hφ]
  have := H R1 R2 hM1 hS1 hM2 hS2 hSD 1 le_rfl (fun x => bb x) bb_test
  simp [R1, R2, pair, posR, negR, negR'] at this
  have hpos : 0 < ∫ x, bb x := bb.integral_pos
  linarith

end OMA.W257

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_253004.main) := OMA.W257.neg
