import OMAStatements.S_mo_121495
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_121495.main := by
  intro d hd
  let i0 : Fin d := ⟨0, hd⟩
  refine ⟨Unit, inferInstance, MeasureTheory.Measure.dirac (), fun x _ => expNegInvGlue (x i0),
    inferInstance, ?_, ?_⟩
  · constructor
    intro I
    constructor
    rw [MeasureTheory.Measure.map_const]
    simp only [MeasureTheory.measure_univ, one_smul]
    infer_instance
  · refine Filter.Eventually.of_forall (fun _ => ⟨?_, ?_⟩)
    · exact expNegInvGlue.contDiff.comp (contDiff_apply ℝ ℝ i0)
    · intro h
      have hl : AnalyticOnNhd ℝ (fun t : ℝ => (fun _ : Fin d => t)) Set.univ := by
        intro t _
        exact (ContinuousLinearMap.pi (fun _ : Fin d => ContinuousLinearMap.id ℝ ℝ)).analyticAt t
      have hg : AnalyticOnNhd ℝ expNegInvGlue Set.univ := by
        have := h.comp hl (fun _ _ => Set.mem_univ _)
        exact this
      have hz : expNegInvGlue =ᶠ[nhds (-1:ℝ)] 0 := by
        filter_upwards [Iio_mem_nhds (show (-1:ℝ) < 0 by norm_num)] with t ht
        exact expNegInvGlue.zero_of_nonpos (le_of_lt ht)
      have := hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
        (Set.mem_univ _) hz (Set.mem_univ (1:ℝ))
      have hp := expNegInvGlue.pos_of_pos (show (0:ℝ) < 1 by norm_num)
      simp at this
      linarith
