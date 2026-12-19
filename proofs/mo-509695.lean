import OMAStatements.S_mo_509695
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_509695.main := by
  refine ⟨⟨fun z => z, differentiable_id⟩, ⟨fun _ => 0, differentiable_const _⟩,
    fun z => ⟨rfl, rfl⟩, ?_, ?_⟩
  · rintro ⟨g, hg, hev⟩
    have hc : Tendsto (fun t : ℂ => t * g t) (𝓝[≠] 0) (𝓝 0) := by
      have h0 : ContinuousAt g 0 := hg.continuousAt
      have h1 : Tendsto (fun t : ℂ => t * g t) (𝓝 0) (𝓝 (0 * g 0)) := tendsto_id.mul h0
      rw [zero_mul] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    have h2 : (fun t : ℂ => t * g t) =ᶠ[𝓝[≠] 0] fun _ => 1 := by
      filter_upwards [hev, self_mem_nhdsWithin] with t ht htne
      rw [← ht]
      exact mul_inv_cancel₀ htne
    exact zero_ne_one (tendsto_nhds_unique (hc.congr' h2) tendsto_const_nhds)
  · exact ⟨fun _ => 0, analyticAt_const, Filter.Eventually.of_forall fun _ => rfl⟩
