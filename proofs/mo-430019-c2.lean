import OMAStatements.S_mo_430019_c2
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.Homeomorph.Lemmas

open OMA.S_mo_430019_c2 Metric Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_430019_c2.main := by
  intro X _ _ S W h f hS hW im hu
  have hc : Continuous f :=
    hu.continuous (Eventually.of_forall fun t => (h t).continuous).frequently
  have hs : Function.Surjective f := by
    intro y
    change y ∈ Set.range f
    rw [← (isCompact_range hc).isClosed.closure_eq]
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨t, ht⟩ := (Metric.tendstoUniformly_iff.mp hu ε hε).exists
    refine ⟨f ((h t).symm y), ⟨_, rfl⟩, ?_⟩
    rw [dist_comm]
    simpa using ht ((h t).symm y)
  have hn : ¬ Function.Injective f := by
    intro hi
    let e : X ≃ₜ X := Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective f ⟨hi, hs⟩) hc
    apply hW
    intro γ hγ hγW
    have avoids (z) : e.symm (γ z) ∉ S := by
      intro hz
      apply hγW z
      rw [← im]
      exact ⟨_, hz, e.apply_symm_apply _⟩
    obtain ⟨D, hD, hDS, hB⟩ := hS (e.symm ∘ γ) (e.symm.continuous.comp hγ) avoids
    refine ⟨e ∘ D, e.continuous.comp hD, ?_, ?_⟩
    · intro z hz
      rw [← im] at hz
      obtain ⟨x, hx, hxD⟩ := hz
      exact hDS z ((hi hxD) ▸ hx)
    · intro z
      rw [Function.comp_apply, hB, Function.comp_apply, e.apply_symm_apply]
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨x, y, hxy, hne⟩ := hn
  have hlim : Tendsto (fun t => dist (h t x) (h t y)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [hxy] using (hu.tendsto_at x).dist (hu.tendsto_at y)
  refine ⟨x, y, hne, hxy, hlim, ?_⟩
  intro K
  exact (tendsto_const_nhds (x := K) |>.mul hlim).eventually
    (gt_mem_nhds (by simpa using dist_pos.mpr hne))
