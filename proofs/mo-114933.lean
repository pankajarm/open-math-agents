import OMAStatements.S_mo_114933
import Mathlib

open MeasureTheory Filter Topology
open scoped ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_114933.main := by
  set a : ℝ → ℝ := Real.smoothTransition with ha
  set u : ℝ → ℝ := fun x => 1 - Real.smoothTransition (x + 1) with hu
  have has : ContDiff ℝ ∞ a := Real.smoothTransition.contDiff
  have hus : ContDiff ℝ ∞ u :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const))
  have hd0 : ∀ x, x ∉ Set.Icc (0:ℝ) 1 → deriv a x = 0 := by
    intro x hx
    rcases not_and_or.mp hx with h | h
    · have : a =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
        filter_upwards [Iio_mem_nhds (not_le.mp h)] with y hy
        exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
      rw [this.deriv_eq, deriv_const]
    · have : a =ᶠ[𝓝 x] fun _ => (1:ℝ) := by
        filter_upwards [Ioi_mem_nhds (not_le.mp h)] with y hy
        exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
      rw [this.deriv_eq, deriv_const]
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (has.continuous_deriv (by norm_num)).continuousOn
  set K : ℝ := |C| + 1 with hK
  have hK0 : 0 < K := by positivity
  have hb : ∀ x, ‖deriv a x‖ ≤ K := by
    intro x
    by_cases hx : x ∈ Set.Icc (0:ℝ) 1
    · exact (hC x hx).trans (by rw [hK]; linarith [le_abs_self C])
    · rw [hd0 x hx, norm_zero]; exact hK0.le
  have hu0 : ∀ x, 0 ≤ x → u x = 0 := by
    intro x hx
    simp only [hu]
    rw [Real.smoothTransition.one_of_one_le (by linarith)]; ring
  refine ⟨a, K, u, has, Real.smoothTransition.one_of_one_le le_rfl, hK0, ?_, ?_, hus, ?_, ?_, ?_, ?_⟩
  · intro x y
    have := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := a) (s := Set.univ) (C := K)
      (fun z _ => (has.differentiable (by norm_num)).differentiableAt) (fun z _ => hb z)
      convex_univ (Set.mem_univ y) (Set.mem_univ x)
    simpa [Real.norm_eq_abs] using this
  · intro h
    have h2 : IntegrableOn (fun r : ℝ => r⁻¹) (Set.Ioo 0 1) := by
      have h3 := Integrable.const_mul h K
      refine h3.congr (Filter.Eventually.of_forall fun r => ?_)
      simp only [mul_inv]
      rw [← mul_assoc, mul_inv_cancel₀ hK0.ne', one_mul]
    have h4 : IntervalIntegrable (fun r : ℝ => r⁻¹) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr h2
    rw [intervalIntegrable_inv_iff] at h4
    simp at h4
  · simp only [hu]
    rw [Real.smoothTransition.zero_of_nonpos (by norm_num)]; ring
  · refine ⟨MemLp.zero, Filter.Eventually.of_forall (fun _ => rfl), fun φ _ _ => ?_⟩
    simp
  · refine ⟨?_, ?_, fun φ _ _ => ?_⟩
    · refine memLp_top_of_bound hus.continuous.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun x => ?_)
      simp only [hu, Real.norm_eq_abs]
      rw [abs_le]
      constructor <;> linarith [Real.smoothTransition.nonneg (x+1), Real.smoothTransition.le_one (x+1)]
    · filter_upwards [Ioi_mem_nhds (show (0:ℝ) < 1 by norm_num)] with x hx
      exact hu0 x (le_of_lt hx)
    · have : (fun x => u x * deriv (fun y => a y * φ y) x) = fun _ => (0:ℝ) := by
        funext x
        by_cases hx : 0 ≤ x
        · rw [hu0 x hx, zero_mul]
        · have : (fun y => a y * φ y) =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
            filter_upwards [Iio_mem_nhds (not_le.mp hx)] with y hy
            rw [show a y = 0 from Real.smoothTransition.zero_of_nonpos (le_of_lt hy), zero_mul]
          rw [this.deriv_eq, deriv_const, mul_zero]
      rw [this, integral_zero]
  · intro h
    have h1 : u = 0 := (Continuous.ae_eq_iff_eq volume hus.continuous continuous_const).mp h
    have h2 := congrFun h1 (-1)
    simp only [hu, Pi.zero_apply] at h2
    rw [Real.smoothTransition.zero_of_nonpos (by norm_num)] at h2
    norm_num at h2
