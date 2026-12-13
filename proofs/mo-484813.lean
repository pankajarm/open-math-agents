import OMAStatements.S_mo_484813
import Mathlib
-- Credit: @pankajarm

open MeasureTheory

theorem mo484813_mp {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (T : X → X) (S : Y → Y) (π : X → Y)
    (hS : Measurable S) (hπ : Measurable π) (hc : π ∘ T = S ∘ π)
    (hT : MeasurePreserving T μ μ) : MeasurePreserving S (μ.map π) (μ.map π) := by
  refine ⟨hS, ?_⟩
  rw [Measure.map_map hS hπ, ← hc, ← Measure.map_map hπ hT.measurable, hT.map_eq]

theorem OMA.solution : type_of% @OMA.S_mo_484813.main := by
  intro X Y _ _ μ _ T S π hS hπ hc
  refine ⟨fun hT => ⟨Measure.isProbabilityMeasure_map hπ.aemeasurable,
    mo484813_mp μ T S π hS hπ hc hT⟩, fun hE => ?_⟩
  refine ⟨mo484813_mp μ T S π hS hπ hc hE.toMeasurePreserving, ⟨fun s hs hSs => ?_⟩⟩
  have hpre : T ⁻¹' (π ⁻¹' s) = π ⁻¹' s := by
    rw [← Set.preimage_comp, hc, Set.preimage_comp, hSs]
  have h := hE.aeconst_set (hπ hs) hpre
  rw [Filter.eventuallyConst_set] at h ⊢
  rcases h with h | h
  · left
    rw [ae_map_iff (p := fun y => y ∈ s) hπ.aemeasurable hs]
    exact h
  · right
    rw [ae_map_iff (p := fun y => y ∉ s) hπ.aemeasurable hs.compl]
    exact h
