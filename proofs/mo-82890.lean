import OMAStatements.S_mo_82890
import Mathlib

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_82890.main := by
  intro X G E _ _ _ _ _ _ _ c hc
  constructor
  · intro h x
    choose g hg using fun t : E => h x ((c x).symm (c x x + t))
    have hT : ∀ᶠ t : E in 𝓝 0, c x x + t ∈ (c x).target := by
      have h1 : ContinuousAt (fun t : E => c x x + t) 0 := by fun_prop
      apply h1.eventually_mem
      apply (c x).open_target.mem_nhds
      simpa using (c x).map_source (hc x)
    refine ⟨g, ContinuousLinearMap.id ℝ E, ?_, ?_, ?_, ?_⟩
    · rw [hg, add_zero, (c x).left_inv (hc x)]
    · filter_upwards [hT] with t ht
      rw [hg]
      exact (c x).map_target ht
    · have h2 : HasStrictFDerivAt (fun t : E => c x x + t) (ContinuousLinearMap.id ℝ E) 0 :=
        (hasStrictFDerivAt_id (0 : E)).const_add (c x x)
      apply h2.congr_of_eventuallyEq
      filter_upwards [hT] with t ht
      rw [hg, (c x).right_inv ht]
    · first
        | exact LinearMap.range_id
        | simp
  · intro h
    have key : ∀ x : X, MulAction.orbit G x ∈ 𝓝 x := by
      intro x
      obtain ⟨g, D, h0, hs, hD, hr⟩ := h x
      have hm := hD.map_nhds_eq_of_surj hr
      simp only [h0] at hm
      have hS : ∀ᶠ z in 𝓝 (c x x), (c x).symm z ∈ MulAction.orbit G x := by
        rw [← hm, eventually_map]
        filter_upwards [hs] with t ht
        rw [(c x).left_inv ht]
        exact MulAction.mem_orbit x (g t)
      filter_upwards [((c x).continuousAt (hc x)).eventually hS,
        (c x).open_source.mem_nhds (hc x)] with y hy hy'
      rwa [(c x).left_inv hy'] at hy
    have ho : ∀ x : X, IsOpen (MulAction.orbit G x) := by
      intro x
      rw [isOpen_iff_mem_nhds]
      intro y hy
      rw [← MulAction.orbit_eq_iff.mpr hy]
      exact key y
    intro x y
    have hcl : IsClosed (MulAction.orbit G x) := by
      rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro z hz
      filter_upwards [key z] with w hw hw'
      apply hz
      rw [← MulAction.orbit_eq_iff.mpr hw', MulAction.orbit_eq_iff.mpr hw]
      exact MulAction.mem_orbit_self z
    have hu := IsClopen.eq_univ ⟨hcl, ho x⟩ ⟨x, MulAction.mem_orbit_self x⟩
    have hy : y ∈ MulAction.orbit G x := by rw [hu]; trivial
    exact hy
