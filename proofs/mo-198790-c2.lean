import OMAStatements.S_mo_198790_c2
import Mathlib

open MeasureTheory ProbabilityTheory

namespace W3aMo198790

theorem bounded_law {m : ℕ} (K : Set (Fin m → ℝ)) (μ : Measure (Fin m → ℝ))
    (f : (Fin m → ℝ) → ℝ) (hK : IsCompact K) (hμ : μ Kᶜ = 0) (hf : Continuous f) :
    ∃ B : ℝ, 0 ≤ B ∧ Measure.map f μ {x | B < |x|} = 0 := by
  have hS : IsCompact (f '' K) := hK.image hf
  obtain ⟨B, hB⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hS.isBounded
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  have hmeas : MeasurableSet {x : ℝ | max B 0 < |x|} :=
    measurableSet_lt measurable_const measurable_abs
  rw [Measure.map_apply hf.measurable hmeas]
  refine measure_mono_null ?_ hμ
  intro x hx hxK
  have h1 : f x ∈ Metric.closedBall (0 : ℝ) B := hB ⟨x, hxK, rfl⟩
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at h1
  have h2 : max B 0 < |f x| := hx
  have h3 : B ≤ max B 0 := le_max_left _ _
  linarith

theorem gauss_pos (c : ℝ) (v : NNReal) (hv : v ≠ 0) (B : ℝ) :
    gaussianReal c v {x | B < |x|} ≠ 0 := by
  intro h
  have h1 : volume {x : ℝ | B < |x|} = 0 := gaussianReal_absolutelyContinuous' c hv h
  have h2 : Set.Ioi |B| ⊆ {x : ℝ | B < |x|} := by
    intro x hx
    have hx' : |B| < x := hx
    have : x ≤ |x| := le_abs_self x
    have : B ≤ |B| := le_abs_self B
    show B < |x|
    linarith
  have h3 : volume (Set.Ioi |B|) = 0 := measure_mono_null h2 h1
  rw [Real.volume_Ioi] at h3
  exact ENNReal.top_ne_zero h3

end W3aMo198790

theorem OMA.solution : type_of% @OMA.S_mo_198790_c2.main := by
  intro m K μ f hK hμ hf
  obtain ⟨B, -, hB⟩ := W3aMo198790.bounded_law K μ f hK hμ hf
  refine ⟨⟨B, hB⟩, ?_⟩
  intro c v hv heq
  rw [heq] at hB
  exact W3aMo198790.gauss_pos c v hv B hB
