import OMAStatements.S_mo_419894
import Mathlib

namespace OMA.P419894
open OMA.S_mo_419894 Set MeasureTheory

theorem radius_neg (z : ℝ × ℝ) : radius (-z) = radius z := by
  simp [radius]

theorem kernel_neg (z : ℝ × ℝ) : kernel (-z) = -kernel z := by
  simp [kernel, radius_neg, neg_div]

theorem cont_radius : Continuous radius := by
  unfold radius; fun_prop

theorem meas_kernel : Measurable kernel := by
  unfold kernel
  exact measurable_fst.div (cont_radius.measurable.pow_const 3)

theorem abs_fst_le (z : ℝ × ℝ) : |z.1| ≤ radius z :=
  Real.abs_le_sqrt (by nlinarith [sq_nonneg z.2])

theorem abs_snd_le (z : ℝ × ℝ) : |z.2| ≤ radius z :=
  Real.abs_le_sqrt (by nlinarith [sq_nonneg z.1])

theorem part1 (ε : ℝ) (hε : 0 < ε) (R : ℝ) :
    IntegrableOn kernel {z | ε ≤ radius z ∧ radius z ≤ R} ∧
      ∫ z in {z | ε ≤ radius z ∧ radius z ≤ R}, kernel z = 0 := by
  set A := {z : ℝ × ℝ | ε ≤ radius z ∧ radius z ≤ R} with hA
  have hcl : IsClosed A :=
    (isClosed_le continuous_const cont_radius).inter (isClosed_le cont_radius continuous_const)
  have hbd : Bornology.IsBounded A := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨R, fun z hz => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    simp only [Real.norm_eq_abs]
    exact max_le ((abs_fst_le z).trans hz.2) ((abs_snd_le z).trans hz.2)
  have hc : IsCompact A := Metric.isCompact_of_isClosed_isBounded hcl hbd
  have hcont : ContinuousOn kernel A := by
    unfold kernel
    refine continuous_fst.continuousOn.div (cont_radius.pow 3).continuousOn ?_
    intro z hz
    exact pow_ne_zero _ (by linarith [hz.1])
  refine ⟨hcont.integrableOn_compact hc, ?_⟩
  have hmA : MeasurableSet A := hcl.measurableSet
  rw [← integral_indicator hmA]
  have hneg : ∀ z, A.indicator kernel (-z) = -A.indicator kernel z := by
    intro z
    have : (-z ∈ A) ↔ (z ∈ A) := by simp [hA, radius_neg]
    by_cases h : z ∈ A
    · rw [indicator_of_mem (this.mpr h), indicator_of_mem h, kernel_neg]
    · rw [indicator_of_notMem (fun h' => h (this.mp h')), indicator_of_notMem h, neg_zero]
  have := integral_neg_eq_self (A.indicator kernel) (volume : Measure (ℝ × ℝ))
  simp only [hneg, integral_neg] at this
  linarith

theorem part2 (ε : ℝ) (hε : 0 < ε) : ¬ IntegrableOn kernel {z | ε ≤ radius z} := by
  intro h
  set P := {z : ℝ × ℝ | ε < z.1 ∧ 0 < z.2 ∧ z.2 < z.1} with hPdef
  have hPS : P ⊆ {z | ε ≤ radius z} := fun z hz =>
    le_trans hz.1.le ((le_abs_self _).trans (abs_fst_le z))
  have hP := h.mono_set hPS
  have hmP : MeasurableSet P :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_fst))
  have hfin : ∫⁻ z in P, ‖kernel z‖ₑ < ⊤ := hP.2
  have inner : ∀ x ∈ Ioi ε, ENNReal.ofReal (1 / (3 * x)) ≤
      ∫⁻ y, P.indicator (fun z => ‖kernel z‖ₑ) (x, y) := by
    intro x hx
    have hx0 : 0 < x := lt_trans hε hx
    calc ENNReal.ofReal (1 / (3 * x)) = ∫⁻ _ in Ioo 0 x, ENNReal.ofReal (1 / (3 * x ^ 2)) := by
          rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp; ring
      _ ≤ ∫⁻ y in Ioo 0 x, P.indicator (fun z => ‖kernel z‖ₑ) (x, y) := by
          refine setLIntegral_mono' measurableSet_Ioo (fun y hy => ?_)
          have hmem : (x, y) ∈ P := ⟨hx, hy.1, hy.2⟩
          rw [indicator_of_mem hmem]
          have hr2 : radius (x, y) ^ 2 = x ^ 2 + y ^ 2 := by
            unfold radius; rw [Real.sq_sqrt (by positivity)]
          have hrpos : 0 < radius (x, y) := by
            unfold radius; apply Real.sqrt_pos.mpr; positivity
          have hr : radius (x, y) ≤ 3 / 2 * x := by
            nlinarith [hy.1, hy.2]
          have hr3 : radius (x, y) ^ 3 ≤ 3 * x ^ 3 := by
            have : radius (x, y) ^ 3 = radius (x, y) ^ 2 * radius (x, y) := by ring
            have h1 : x ^ 2 + y ^ 2 ≤ 2 * x ^ 2 := by nlinarith [hy.1, hy.2]
            rw [this, hr2]
            calc (x ^ 2 + y ^ 2) * radius (x, y) ≤ 2 * x ^ 2 * radius (x, y) :=
                  mul_le_mul_of_nonneg_right h1 hrpos.le
              _ ≤ 2 * x ^ 2 * (3 / 2 * x) := mul_le_mul_of_nonneg_left hr (by positivity)
              _ = 3 * x ^ 3 := by ring
          have hk : 1 / (3 * x ^ 2) ≤ kernel (x, y) := by
            unfold kernel
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
          rw [Real.enorm_eq_ofReal (le_trans (by positivity) hk)]
          exact ENNReal.ofReal_le_ofReal hk
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have key : ∫⁻ x in Ioi ε, ENNReal.ofReal (1 / (3 * x)) ≤ ∫⁻ z in P, ‖kernel z‖ₑ := by
    rw [← lintegral_indicator hmP, Measure.volume_eq_prod,
      lintegral_prod _ ((meas_kernel.enorm.indicator hmP).aemeasurable)]
    exact (setLIntegral_mono' measurableSet_Ioi inner).trans (setLIntegral_le_lintegral _ _)
  have hlt := lt_of_le_of_lt key hfin
  have hint : IntegrableOn (fun x : ℝ => (ENNReal.ofReal (1 / (3 * x))).toReal) (Ioi ε) :=
    integrable_toReal_of_lintegral_ne_top (by fun_prop) hlt.ne
  apply not_integrableOn_Ioi_inv (a := ε)
  refine (hint.const_mul 3).congr ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx => ?_)
  have hx0 : 0 < x := lt_trans hε hx
  simp only
  rw [ENNReal.toReal_ofReal (by positivity)]
  field_simp

end OMA.P419894

open OMA.S_mo_419894 OMA.P419894 Set MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_419894.main := by
  intro ε hε
  exact ⟨fun R => part1 ε hε R, part2 ε hε⟩
