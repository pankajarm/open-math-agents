import OMAStatements.S_mo_227767
import Mathlib

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_227767.main := by
  rintro ⟨c, hc, h⟩
  have hd : Metric.diam (Icc (0 : ℝ) 1) = 1 := by simp [Real.diam_Icc]
  set r : ℝ := (1 + c) / (4 * c) with hr
  have hc0 : 0 < c := by linarith
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 / 2 := by
    rw [hr, div_lt_iff₀ (by positivity)]; linarith
  have hr2 : 1 < 2 * r * c := by
    rw [hr]; field_simp; linarith
  let x : unitInterval := ⟨1/2, by constructor <;> norm_num⟩
  have key := h x r hr0 (by rw [hd]; linarith)
  have hfin : ∀ s : Set unitInterval, volume s ≠ ⊤ := fun s => measure_ne_top _ _
  have hle1 : (volume (Metric.ball x (2 * r))).toReal ≤ 1 := by
    have : volume (Metric.ball x (2 * r)) ≤ 1 := by
      calc volume (Metric.ball x (2 * r)) ≤ volume (univ : Set unitInterval) := measure_mono (subset_univ _)
        _ = 1 := measure_univ
    have := ENNReal.toReal_mono ENNReal.one_ne_top this
    simpa using this
  have hge : 2 * r ≤ (volume (Metric.ball x r)).toReal := by
    have hsub : Ioo (1/2 - r) (1/2 + r) ⊆ Subtype.val '' Metric.ball x r := by
      intro y hy
      refine ⟨⟨y, ?_, ?_⟩, ?_, rfl⟩
      · linarith [hy.1]
      · linarith [hy.2]
      · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
        constructor <;> simp [x] <;> linarith [hy.1, hy.2]
    have h1 : volume (Ioo (1/2 - r) (1/2 + r)) ≤ volume (Metric.ball x r) := by
      rw [unitInterval.volume_apply]; exact measure_mono hsub
    rw [Real.volume_Ioo] at h1
    have := ENNReal.toReal_mono (hfin _) h1
    rw [ENNReal.toReal_ofReal (by linarith)] at this
    linarith
  nlinarith
