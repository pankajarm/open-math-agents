import OMAStatements.S_mo_433664
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_433664.main := by
  have h1 : Tendsto (fun t : ℝ => Real.pi * Real.sqrt (t * (1 - t))) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have : Tendsto (fun t : ℝ => Real.pi * Real.sqrt (t * (1 - t))) (𝓝 (0:ℝ))
          (𝓝 (Real.pi * Real.sqrt (0 * (1 - 0)))) := by
        apply Tendsto.const_mul
        apply Tendsto.sqrt
        exact (continuous_id.mul (continuous_const.sub continuous_id)).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    · have : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Set.Ioo (0:ℝ) 1 :=
        Ioo_mem_nhdsGT (by norm_num)
      filter_upwards [this] with t ht
      simp only [Set.mem_Ioi]
      apply mul_pos Real.pi_pos
      apply Real.sqrt_pos.mpr
      exact mul_pos ht.1 (by linarith [ht.2])
  have := tendsto_inv_nhdsGT_zero.comp h1
  refine this.congr ?_
  intro t
  simp [one_div]
