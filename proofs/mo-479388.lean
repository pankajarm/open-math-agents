import OMAStatements.S_mo_479388
import Mathlib
-- Credit: @pankajarm

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_479388.main := by
  refine ⟨fun Ωs αs βs Ω α β dα dβ hα hβ hdα hdβ => ⟨fun c => ?_, ?_, fun c => ?_⟩, fun αs hs => ?_⟩
  · have e : (fun s => ((c * α + β) - (c * αs s + βs s)) / (Ω - Ωs s)) =
        fun s => c * ((α - αs s) / (Ω - Ωs s)) + (β - βs s) / (Ω - Ωs s) := by
      funext s; ring
    rw [e]
    exact (hdα.const_mul c).add hdβ
  · have e : (fun s => (α * β - αs s * βs s) / (Ω - Ωs s)) =
        fun s => α * ((β - βs s) / (Ω - Ωs s)) + βs s * ((α - αs s) / (Ω - Ωs s)) := by
      funext s; ring
    rw [e]
    have := (hdβ.const_mul α).add (hβ.mul hdα)
    simpa [mul_comm] using this
  · simp
  · have hc : CauchySeq αs := by
      apply cauchySeq_of_summable_dist
      simpa [Real.dist_eq] using hs
    exact cauchySeq_tendsto_of_complete hc
