import OMAStatements.S_mo_264486
import Mathlib
-- Credit: @pankajarm

open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_264486.main := by
  intro X _
  refine ⟨fun f _ hs => hs.is_zero_at_infty, ?_, ?_⟩
  · intro f hf ht
    let g : ZeroAtInftyContinuousMap X ℝ := ⟨⟨f, hf⟩, ht⟩
    refine ⟨‖g.toBCF‖, fun x => ?_⟩
    have h1 : ‖g.toBCF x‖ ≤ ‖g.toBCF‖ := g.toBCF.norm_coe_le_norm x
    rw [Real.norm_eq_abs] at h1
    exact h1
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · show Tendsto (fun _ : X => (0 : ℝ)) _ _
      exact tendsto_const_nhds
    · intro f hf g hg
      show Tendsto (fun x => f x + g x) _ _
      simpa using hf.add hg
    · intro f hf g hg
      show Tendsto (fun x => f x * g x) _ _
      simpa using hf.mul hg
    · intro c f hf
      show Tendsto (fun x => c • f x) _ _
      simpa using hf.const_smul c
    · have hS : {f : BoundedContinuousFunction X ℝ | Tendsto f (cocompact X) (𝓝 0)} =
          Set.range (ZeroAtInftyContinuousMap.toBCF : ZeroAtInftyContinuousMap X ℝ → _) := by
        ext f
        constructor
        · intro hf
          exact ⟨⟨f.toContinuousMap, hf⟩, rfl⟩
        · rintro ⟨g, rfl⟩
          exact g.zero_at_infty'
      rw [hS]
      exact ZeroAtInftyContinuousMap.isClosed_range_toBCF
