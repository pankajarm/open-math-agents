import OMAStatements.S_arxiv_2606_15086_c2
import Mathlib

open OMA.S_arxiv_2606_15086_c2 MeasureTheory

namespace GaugeW

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem lp_eq {X : Type} [MeasurableSpace X] (μ : Measure X) (g : X → E) {r : ℝ} (hr : 1 ≤ r) :
    eLpNorm g (ENNReal.ofReal r) μ = (∫⁻ x, ‖g x‖ₑ ^ r ∂μ) ^ (1 / r) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp; linarith) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by linarith)]

theorem slice {X : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] (h0 : μ ≠ 0)
    {g : X → E} (hg : Integrable g μ) (v : E) {r : ℝ} (hr : 1 ≤ r) :
    ‖v - ⨍ x, g x ∂μ‖ₑ ^ r * μ Set.univ ≤ ∫⁻ x, ‖g x - v‖ₑ ^ r ∂μ := by
  have hr0 : 0 < r := by linarith
  have hu : μ Set.univ ≠ 0 := by simpa using h0
  have hut : μ Set.univ ≠ ⊤ := measure_ne_top _ _
  haveI : NeZero μ := ⟨h0⟩
  set P := (μ Set.univ)⁻¹ • μ with hP
  haveI : IsProbabilityMeasure P := isProbabilityMeasureSMul
  have hgP : Integrable g P := hg.smul_measure (ENNReal.inv_ne_top.mpr hu)
  have h1 : v - ⨍ x, g x ∂μ = ∫ x, (v - g x) ∂P := by
    rw [integral_sub (integrable_const _) hgP]; simp [average, hP]
  have hm : AEStronglyMeasurable (fun x => v - g x) P :=
    aestronglyMeasurable_const.sub hgP.aestronglyMeasurable
  have h2 : ‖v - ⨍ x, g x ∂μ‖ₑ ≤ (∫⁻ x, ‖v - g x‖ₑ ^ r ∂P) ^ (1 / r) := by
    rw [h1, ← lp_eq P _ hr]
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [← eLpNorm_one_eq_lintegral_enorm]
    exact eLpNorm_le_eLpNorm_of_exponent_le (by simpa using ENNReal.ofReal_le_ofReal hr) hm
  have h3 := ENNReal.rpow_le_rpow h2 hr0.le
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one, hP,
    lintegral_smul_measure] at h3
  calc _ ≤ ((μ Set.univ)⁻¹ • ∫⁻ x, ‖v - g x‖ₑ ^ r ∂μ) * μ Set.univ := mul_le_mul_left h3 _
    _ = ∫⁻ x, ‖v - g x‖ₑ ^ r ∂μ := by
      rw [smul_eq_mul, mul_comm, ← mul_assoc, ENNReal.mul_inv_cancel hu hut, one_mul]
    _ = _ := by simp_rw [enorm_sub_rev]

end GaugeW

open GaugeW

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_15086_c2.main := by
  intro E _ _ _ I B' B r f hr hI hBB h0 hB hf
  have hr0 : 0 < r := by linarith
  haveI : IsFiniteMeasure (volume.restrict I) := ⟨by simpa using hI.lt_top⟩
  haveI : IsFiniteMeasure (volume.restrict B) := ⟨by simpa using hB.lt_top⟩
  have hB' : volume B' ≠ ⊤ := ne_top_of_le_ne_top hB (measure_mono hBB)
  haveI : IsFiniteMeasure (volume.restrict B') := ⟨by simpa using hB'.lt_top⟩
  have hle : volume.restrict B' ≤ volume.restrict B := Measure.restrict_mono hBB le_rfl
  have h0' : volume.restrict B' ≠ 0 := by rwa [Ne, Measure.restrict_eq_zero]
  have hfm : AEStronglyMeasurable f ((volume.restrict I).prod (volume.restrict B)) :=
    hf.aestronglyMeasurable
  haveI : IsFiniteMeasure (window I B) := by unfold window; infer_instance
  have hfi : Integrable f ((volume.restrict I).prod (volume.restrict B)) :=
    hf.integrable (by simpa using ENNReal.ofReal_le_ofReal hr)
  have hsl : ∀ᵐ t ∂(volume.restrict I), Integrable (fun x => f (t, x)) (volume.restrict B') :=
    hfi.prod_right_ae.mono fun t ht => ht.mono_measure hle
  have hfi' : Integrable f ((volume.restrict I).prod (volume.restrict B')) :=
    hfi.mono_measure (Measure.prod_mono le_rfl hle)
  have hgm : AEStronglyMeasurable (fun t => ⨍ x in B', f (t, x)) (volume.restrict I) := by
    simp_rw [average_eq]
    exact (hfi'.aestronglyMeasurable.integral_prod_right').const_smul _
  refine ⟨iInf₂_le (fun t => ⨍ x in B', f (t, x)) hgm, ?_⟩
  have hK : (1 + (volume B / volume B') ^ (1 / r)) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,
      ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.div_ne_top hB h0)⟩
  have hK0 : (1 + (volume B / volume B') ^ (1 / r)) ≠ 0 := by simp
  unfold quotientDist
  rw [ENNReal.mul_iInf_of_ne hK0 hK]
  refine le_iInf fun c => ?_
  rw [ENNReal.mul_iInf_of_ne hK0 hK]
  refine le_iInf fun hc => ?_
  have hc' : AEStronglyMeasurable (fun z : ℝ × Space => c z.1)
      ((volume.restrict I).prod (volume.restrict B)) := hc.comp_fst
  have hg' : AEStronglyMeasurable (fun z : ℝ × Space => ⨍ x in B', f (z.1, x))
      ((volume.restrict I).prod (volume.restrict B)) := hgm.comp_fst
  have e : normalized B' f = (fun z => f z - c z.1) + fun z => (c z.1 - ⨍ x in B', f (z.1, x)) := by
    ext z; simp [normalized]
  rw [e]
  refine (eLpNorm_add_le (hfm.sub hc') (hc'.sub hg')
    (by simpa using ENNReal.ofReal_le_ofReal hr)).trans ?_
  rw [add_mul, one_mul]
  refine add_le_add le_rfl ?_
  rw [lp_eq _ _ hr, lp_eq _ _ hr, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  unfold window
  have hfc : AEStronglyMeasurable (fun z : ℝ × Space => f z - c z.1)
      ((volume.restrict I).prod (volume.restrict B)) := hfm.sub hc'
  rw [lintegral_prod _ ((hc'.sub hg').enorm.pow_const r),
    lintegral_prod _ (hfc.enorm.pow_const r),
    ← lintegral_const_mul'' _ (hfc.enorm.pow_const r).lintegral_prod_right']
  refine lintegral_mono_ae ?_
  filter_upwards [hsl] with t ht
  have hs := (slice _ h0' ht (c t) hr).trans (lintegral_mono' hle le_rfl)
  simp only [Measure.restrict_apply_univ] at hs
  have hL : (∫⁻ _ in B, ‖c t - ⨍ x in B', f (t, x)‖ₑ ^ r) =
      ‖c t - ⨍ x in B', f (t, x)‖ₑ ^ r * volume B := by
    rw [lintegral_const, Measure.restrict_apply_univ]
  calc _ = ‖c t - ⨍ x in B', f (t, x)‖ₑ ^ r * volume B := hL
    _ = (volume B / volume B') * (‖c t - ⨍ x in B', f (t, x)‖ₑ ^ r * volume B') := by
        generalize ‖c t - ⨍ x in B', f (t, x)‖ₑ ^ r = X
        have h : (volume B / volume B') * (X * volume B') = X * volume B := by
          rw [← mul_assoc, mul_right_comm, ENNReal.div_mul_cancel h0 hB', mul_comm]
        exact h.symm
    _ ≤ _ := mul_le_mul_right hs _
