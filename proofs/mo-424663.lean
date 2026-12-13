import OMAStatements.S_mo_424663
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_424663

theorem sol_aux (ψ : ℝ → ℝ) (hc : Continuous ψ) (hm : Monotone ψ) (h0 : ψ 0 = 0) :
      (∀ t : ℝ, 0 ≤ t → 0 ≤ (fun t => ∫ s in (0 : ℝ)..t, ψ s) t) ∧
      MonotoneOn (fun t => ∫ s in (0 : ℝ)..t, ψ s) (Set.Ici 0) ∧
      ConvexOn ℝ (Set.Ici 0) (fun t => ∫ s in (0 : ℝ)..t, ψ s) ∧
      (∀ t : ℝ, 0 ≤ t → (fun t => ∫ s in (0 : ℝ)..t, ψ s) t ≤ t * ψ t) := by
  have hint : ∀ a b : ℝ, IntervalIntegrable ψ MeasureTheory.volume a b :=
    fun a b => hc.intervalIntegrable a b
  have hderiv : ∀ t, HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, ψ s) (ψ t) t :=
    fun t => intervalIntegral.integral_hasDerivAt_right (hint 0 t)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  refine ⟨fun t ht => ?_, fun a ha b hb hab => ?_, ?_, fun t ht => ?_⟩
  · apply intervalIntegral.integral_nonneg ht
    intro s hs
    rw [← h0]; exact hm hs.1
  · simp only
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 a) (hint a b)]
    have : 0 ≤ ∫ s in a..b, ψ s := by
      apply intervalIntegral.integral_nonneg hab
      intro s hs
      rw [← h0]; exact hm (le_trans (Set.mem_Ici.mp ha) hs.1)
    linarith
  · have hd : Differentiable ℝ (fun t => ∫ s in (0 : ℝ)..t, ψ s) :=
      fun t => (hderiv t).differentiableAt
    have hdd : deriv (fun t => ∫ s in (0 : ℝ)..t, ψ s) = ψ := by
      funext t; exact (hderiv t).deriv
    have := Monotone.convexOn_univ_of_deriv hd (by rw [hdd]; exact hm)
    exact this.subset (Set.subset_univ _) (convex_Ici 0)
  · simp only
    have := intervalIntegral.integral_mono_on ht (hint 0 t) (intervalIntegrable_const)
      (fun s (hs : s ∈ Set.Icc 0 t) => hm hs.2)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at this
    exact this

end OMA.S_mo_424663

theorem OMA.solution : type_of% @OMA.S_mo_424663.main :=
  fun ψ hc hm h0 => OMA.S_mo_424663.sol_aux ψ hc hm h0
