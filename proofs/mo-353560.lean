import OMAStatements.S_mo_353560
import Mathlib

-- Credit: @pankajarm

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_353560.main := by
  intro α
  have hmp : MeasurePreserving (fun p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) => (p.1 + α, p.2))
      volume volume :=
    (measurePreserving_add_right (volume : Measure (AddCircle (1 : ℝ))) α).prod
      (MeasurePreserving.id (volume : Measure (AddCircle (1 : ℝ))))
  refine ⟨hmp, fun he => ?_⟩
  have : IsProbabilityMeasure (volume : Measure (AddCircle (1 : ℝ))) :=
    ⟨by rw [AddCircle.measure_univ]; simp⟩
  set B : Set (AddCircle (1 : ℝ)) := Metric.closedBall 0 (1 / 4)
  have hBm : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hB : volume B = ENNReal.ofReal (1 / 2) := by
    simp only [B]; rw [AddCircle.volume_closedBall]; norm_num
  have hS : MeasurableSet ((Set.univ : Set (AddCircle (1 : ℝ))) ×ˢ B) := (MeasurableSet.univ (α := AddCircle (1 : ℝ))).prod hBm
  have hpre : (fun p : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) => (p.1 + α, p.2)) ⁻¹' ((Set.univ : Set (AddCircle (1 : ℝ))) ×ˢ B)
      = Set.univ ×ˢ B := by
    ext p; simp
  have hvol : (volume : Measure (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))) ((Set.univ : Set (AddCircle (1 : ℝ))) ×ˢ B)
      = ENNReal.ofReal (1 / 2) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, measure_univ, one_mul, hB]
  rcases he.toPreErgodic.prob_eq_zero_or_one hS hpre with h | h <;> rw [hvol] at h
  · simp at h
  · rw [← ENNReal.ofReal_one] at h
    have := (ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)).mp h
    norm_num at this
