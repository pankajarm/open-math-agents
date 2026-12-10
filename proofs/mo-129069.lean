import OMAStatements.S_mo_129069
import Mathlib

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_129069.main := by
  intro Ω m₀ μ _ m hm Y hY
  have hX : Measurable[m₀, m] (id : Ω → Ω) := fun s hs => hm s hs
  have hcomap : m.comap id = m := MeasurableSpace.comap_id
  refine ⟨@condDistrib Ω Ω ℝ _ _ _ m₀ m Y id μ _, inferInstance, ?_, ?_⟩
  · have := condExp_ae_eq_integral_condDistrib' (mβ := m) hX hY
    rw [hcomap] at this
    exact this
  · intro A B hA hB
    have hA' : MeasurableSet[m.comap id] A := by rw [hcomap]; exact hA
    exact setLIntegral_condDistrib_of_measurableSet (mβ := m) hX hY.1.aemeasurable hB hA'
