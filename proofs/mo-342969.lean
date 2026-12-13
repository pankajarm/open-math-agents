import OMAStatements.S_mo_342969
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_342969.main := by
  intro X _ w θ hw P
  have hA : ∀ (A : Set X), MeasurableSet A →
      P A = ∑' j, w j * A.indicator (1 : X → ENNReal) (θ j) := by
    intro A hA
    simp only [P, MeasureTheory.Measure.sum_apply _ hA, MeasureTheory.Measure.smul_apply,
      MeasureTheory.Measure.dirac_apply' _ hA, smul_eq_mul]
  refine ⟨⟨?_⟩, hA⟩
  rw [hA _ MeasurableSet.univ]
  simpa using hw
