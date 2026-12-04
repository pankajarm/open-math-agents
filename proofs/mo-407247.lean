import OMAStatements.S_mo_407247
import Mathlib

namespace OMA.W294B

open MeasureTheory Filter Topology

theorem key (f : ℝ → ℝ) (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hs : tsupport f ⊆ Set.Ioo (0 : ℝ) 1) :
    ENNReal.ofReal 2 ≤ eLpNorm (fun x => - iteratedDeriv 2 f x - 2) 2
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  set μ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1) with hμ
  have : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  have hc2 : Continuous (iteratedDeriv 2 f) :=
    hf.continuous_iteratedDeriv 2 (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤))
  have hd1 : Differentiable ℝ (iteratedDeriv 1 f) :=
    hf.differentiable_iteratedDeriv 1 (by exact_mod_cast WithTop.coe_lt_top _)
  have h0 : iteratedDeriv 1 f 0 = 0 := by
    rw [iteratedDeriv_one]
    exact deriv_of_notMem_tsupport (fun h => by simpa using (hs h).1)
  have h1 : iteratedDeriv 1 f 1 = 0 := by
    rw [iteratedDeriv_one]
    exact deriv_of_notMem_tsupport (fun h => by simpa using (hs h).2)
  have hI : ∫ x in (0:ℝ)..1, iteratedDeriv 2 f x = 0 := by
    rw [intervalIntegral.integral_deriv_eq_sub' (iteratedDeriv 1 f)
      (iteratedDeriv_succ).symm (fun x _ => hd1 x) hc2.continuousOn, h0, h1, sub_zero]
  have hI' : ∫ x, iteratedDeriv 2 f x ∂μ = 0 := by
    rw [hμ, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, hI]
  have hint : Integrable (iteratedDeriv 2 f) μ :=
    (hc2.integrableOn_Icc (a := 0) (b := 1)).mono_set Set.Ioo_subset_Icc_self
  have hg : ∫ x, (- iteratedDeriv 2 f x - 2) ∂μ = -2 := by
    have hn : Integrable (fun x => - iteratedDeriv 2 f x) μ := hint.neg
    rw [integral_sub (f := fun x => - iteratedDeriv 2 f x) (g := fun _ => (2:ℝ)) hn
      (integrable_const _), integral_neg, hI']
    simp
  have hmeas : AEStronglyMeasurable (fun x => - iteratedDeriv 2 f x - 2) μ :=
    (hc2.neg.sub continuous_const).aestronglyMeasurable
  calc ENNReal.ofReal 2 = ‖∫ x, (- iteratedDeriv 2 f x - 2) ∂μ‖ₑ := by
        rw [hg]; simp [Real.enorm_eq_ofReal_abs]
    _ ≤ ∫⁻ x, ‖- iteratedDeriv 2 f x - 2‖ₑ ∂μ := enorm_integral_le_lintegral_enorm _
    _ = eLpNorm (fun x => - iteratedDeriv 2 f x - 2) 1 μ := eLpNorm_one_eq_lintegral_enorm.symm
    _ ≤ _ := eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) hmeas

end OMA.W294B

open MeasureTheory Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_407247.main := by
  rintro ⟨v, hv, -, h2⟩
  have := ge_of_tendsto' h2 (fun n => OMA.W294B.key (v n) (hv n).1 (hv n).2.2)
  simp at this
