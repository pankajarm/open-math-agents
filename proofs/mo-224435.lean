import OMAStatements.S_mo_224435
import Mathlib

namespace OMA.W293D

open MeasureTheory Filter Topology

noncomputable def chi : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩

noncomputable def psi (y : ℝ) : ℝ := y * chi y

lemma psi_contDiff {n : ℕ∞} : ContDiff ℝ n psi := contDiff_id.mul chi.contDiff

lemma chi_zero_out {y : ℝ} (hy : 2 < |y|) : chi y = 0 := by
  apply Function.notMem_support.mp
  rw [chi.support_eq]
  simp only [Metric.mem_ball, Real.dist_eq, sub_zero, not_lt]
  exact le_of_lt (by simpa [chi] using hy)

lemma psi_zero_out {y : ℝ} (hy : 2 < |y|) : psi y = 0 := by
  simp [psi, chi_zero_out hy]

lemma dpsi_zero_out {y : ℝ} (hy : 2 < |y|) : deriv psi y = 0 := by
  have h : psi =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hy] with z hz
    exact psi_zero_out hz
  rw [h.deriv_eq]
  simp

lemma psi_cs : HasCompactSupport psi :=
  HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) 2) (fun x hx => psi_zero_out (by
    simpa [Real.dist_eq] using hx))

lemma dpsi0 : deriv psi 0 = 1 := by
  have hd : HasDerivAt psi (1 * chi 0 + 0 * deriv chi 0) 0 := by
    exact (hasDerivAt_id' (0 : ℝ)).mul
      ((chi.contDiff (n := 1)).differentiable one_ne_zero 0).hasDerivAt
  rw [hd.deriv]
  have : chi 0 = 1 := chi.one_of_mem_closedBall (by simp [chi])
  simp [this]

lemma bounds : ∃ M : ℝ, ∀ y, |psi y| ≤ M ∧ |deriv psi y| ≤ M := by
  obtain ⟨A, hA⟩ := (psi_contDiff (n := 0)).continuous.bounded_above_of_compact_support psi_cs
  obtain ⟨B, hB⟩ := ((psi_contDiff (n := 1)).continuous_deriv le_rfl).bounded_above_of_compact_support
    psi_cs.deriv
  exact ⟨max A B, fun y => ⟨(hA y).trans (le_max_left _ _), (hB y).trans (le_max_right _ _)⟩⟩

noncomputable def phif (n : ℕ) (x : ℝ) : ℝ := psi ((n + 1) * x) / (n + 1)

lemma phif_contDiff (n : ℕ) {m : ℕ∞} : ContDiff ℝ m (phif n) :=
  (psi_contDiff.comp (contDiff_const.mul contDiff_id)).div_const _

lemma phif_zero_out (n : ℕ) {x : ℝ} (hx : 2 < (n + 1) * |x|) : phif n x = 0 := by
  have : 2 < |((n : ℝ) + 1) * x| := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < n + 1)]; exact hx
  simp [phif, psi_zero_out this]

lemma phif_cs (n : ℕ) : HasCompactSupport (phif n) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) 2) (fun x hx => phif_zero_out n (by
    have h1 : 2 < |x| := by simpa [Real.dist_eq] using hx
    have h2 : (1 : ℝ) ≤ n + 1 := by have := n.cast_nonneg (α := ℝ); linarith
    nlinarith [abs_nonneg x]))

lemma phif_deriv (n : ℕ) (x : ℝ) : deriv (phif n) x = deriv psi ((n + 1) * x) := by
  have h1 : HasDerivAt (fun x : ℝ => ((n : ℝ) + 1) * x) ((n : ℝ) + 1) x := by
    simpa using (hasDerivAt_id x).const_mul ((n : ℝ) + 1)
  have h2 := (((psi_contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp x h1).div_const
    ((n : ℝ) + 1)
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have h3 : HasDerivAt (phif n) (deriv psi ((n + 1) * x)) x :=
    h2.congr_deriv (by field_simp)
  exact h3.deriv

noncomputable def phi (n : ℕ) : OMA.S_mo_224435.Tests :=
  ⟨phif n, phif_contDiff n, phif_cs n, by simp⟩

lemma coe_phi (n : ℕ) : ⇑(phi n) = phif n := rfl

lemma eventually_zero (x : ℝ) (hx : x ≠ 0) :
    ∀ᶠ n : ℕ in atTop, phif n x = 0 ∧ deriv (phif n) x = 0 := by
  have hx' : 0 < |x| := abs_pos.mpr hx
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / |x|)
  filter_upwards [eventually_ge_atTop N] with n hn
  have h3 : 2 < (n + 1) * |x| := by
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    rw [div_lt_iff₀ hx'] at hN
    nlinarith
  refine ⟨phif_zero_out n h3, ?_⟩
  rw [phif_deriv]
  apply dpsi_zero_out
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < n + 1)]; exact h3

end OMA.W293D

open MeasureTheory Filter Topology OMA.W293D in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_224435.main) := by
  intro H
  let L : (OMA.S_mo_224435.Bounded × OMA.S_mo_224435.Bounded) →L[ℝ] ℝ :=
    (BoundedContinuousFunction.evalCLM ℝ (0 : ℝ)).comp (ContinuousLinearMap.snd ℝ _ _)
  obtain ⟨f, g, hf, hg, hT⟩ := H (L.comp OMA.S_mo_224435.W0.subtypeL)
  have key : ∀ n, (L.comp OMA.S_mo_224435.W0.subtypeL) (OMA.S_mo_224435.testInW0 (phi n)) = 1 := by
    intro n
    simp only [L, OMA.S_mo_224435.testInW0, OMA.S_mo_224435.jet]
    simp
    rw [coe_phi, ((phif_contDiff n (m := 1)).differentiable one_ne_zero 0).lineDeriv_eq_fderiv]
    change deriv (phif n) 0 = 1
    rw [phif_deriv, mul_zero, dpsi0]
  obtain ⟨M, hM⟩ := bounds
  have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := compl_mem_ae_iff.mpr (measure_singleton 0)
  have hn1 : ∀ n : ℕ, (1 : ℝ) ≤ n + 1 := fun n => by have := n.cast_nonneg (α := ℝ); linarith
  have lim1 : Tendsto (fun n : ℕ => ∫ x, f x * phi n x) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (fun x => ‖f x‖ * M)
      (F := fun n x => f x * phi n x) (f := fun _ => (0 : ℝ))
      (fun n => hf.aestronglyMeasurable.mul (phif_contDiff n (m := 0)).continuous.aestronglyMeasurable)
      (hf.norm.mul_const M)
      (fun n => Eventually.of_forall (fun x => by
        rw [norm_mul, coe_phi]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        rw [Real.norm_eq_abs, phif, abs_div, abs_of_pos (by positivity : (0 : ℝ) < n + 1)]
        rw [div_le_iff₀ (by positivity)]
        have := (hM ((n + 1) * x)).1
        have h0 : 0 ≤ M := (abs_nonneg _).trans this
        nlinarith [hn1 n]))
      (by
        filter_upwards [hae] with x hx
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_zero x hx] with n hn
        rw [coe_phi, hn.1, mul_zero])
    simpa using this
  have lim2 : Tendsto (fun n : ℕ => ∫ x, g x * deriv (phi n) x) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (fun x => ‖g x‖ * M)
      (F := fun n x => g x * deriv (phi n) x) (f := fun _ => (0 : ℝ))
      (fun n => hg.aestronglyMeasurable.mul
        ((phif_contDiff n (m := 1)).continuous_deriv le_rfl).aestronglyMeasurable)
      (hg.norm.mul_const M)
      (fun n => Eventually.of_forall (fun x => by
        rw [norm_mul, coe_phi]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        rw [Real.norm_eq_abs, phif_deriv]
        exact (hM _).2))
      (by
        filter_upwards [hae] with x hx
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_zero x hx] with n hn
        rw [coe_phi, hn.2, mul_zero])
    simpa using this
  have lim := lim1.sub lim2
  rw [sub_zero] at lim
  have lim' : Tendsto (fun n : ℕ => (1 : ℝ)) atTop (𝓝 0) := by
    refine lim.congr (fun n => ?_)
    rw [← hT, key]
  have := tendsto_nhds_unique lim' tendsto_const_nhds
  norm_num at this
