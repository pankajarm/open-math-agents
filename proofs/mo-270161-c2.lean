import OMAStatements.S_mo_270161_c2
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Ring

open MeasureTheory OMA.S_mo_270161_c2
open scoped NNReal

private lemma small_image_chart {X Y : Type}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (e : X ≃ₜ Y) {K : ℝ≥0} {d : ℝ} {S : Set X} (h : LipschitzWith K e)
    (hd : 0 ≤ d) (hs : small d S) : small d (e '' S) := by
  refine ⟨e.isClosed_image.mpr hs.1, fun y => ?_⟩
  obtain ⟨U, hu, hy, hf⟩ := hs.2 (e.symm y)
  refine ⟨e '' U, e.isOpen_image.mpr hu, ⟨e.symm y, hy, e.apply_symm_apply y⟩, ?_⟩
  rw [← Set.image_inter e.injective]
  exact (h.hausdorffMeasure_image_le hd (S ∩ U)).trans_lt
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hd ENNReal.coe_ne_top) hf)

private lemma change_curvature_frame {Y V W : Type}
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [LocallyCompactSpace Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {μ : Measure Y} {F : Y → V} {G : Y → W} {A : Y → V →L[ℝ] W}
    (ha : Continuous A) (he : ∀ y, A y (F y) = G y)
    (hg : AEStronglyMeasurable (fun y => ‖G y‖^2) μ)
    (hf : LocallyIntegrable (fun y => ‖F y‖^2) μ) :
    LocallyIntegrable (fun y => ‖G y‖^2) μ := by
  have hb := hf.continuous_mul (ha.norm.pow 2)
  refine hb.mono hg (Filter.Eventually.of_forall ?_)
  intro y
  change ‖‖G y‖^2‖ ≤ ‖‖A y‖^2 * ‖F y‖^2‖
  rw [Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)), ← mul_pow, ← he y]
  exact pow_le_pow_left₀ (norm_nonneg _) ((A y).le_opNorm (F y)) 2

theorem OMA.solution : type_of% @OMA.S_mo_270161_c2.main := by
  intro X Y V W _ _ _ _ _ _ _ _ _ _ _ e K L d S μ w F G A B he hi hd hw hp ha hb hA hB hf hg
  refine ⟨⟨small_image_chart e he hd, ?_⟩, ?_, ?_⟩
  · intro h
    have h' := small_image_chart e.symm hi hd h
    simpa [Set.image_image] using h'
  · intro h
    apply change_curvature_frame ha hA hg
    have h' := h.continuous_mul (hw.inv₀ (fun y => (hp y).ne'))
    exact h'.congr (Filter.Eventually.of_forall fun y => inv_mul_cancel_left₀ (hp y).ne' _)
  · intro h
    exact (change_curvature_frame hb hB hf h).continuous_mul hw
