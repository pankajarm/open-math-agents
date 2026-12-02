import OMAStatements.S_mo_395137
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_395137.main := by
  intro u h1 _ hc1 hc2 hpos hpde
  have hg1 : deriv (fun x => deriv (fun y => u 1 y) x) 0 = 0 := by
    have hev : (fun x => deriv (fun y => u 1 y) x) =ᶠ[𝓝 0] fun _ => (0:ℝ) := by
      have h0 : Set.Ioo (-1:ℝ) 1 ∈ 𝓝 (0:ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
      filter_upwards [h0] with x hx
      have h2 : (fun y => u 1 y) =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using h1 y hy
      rw [h2.deriv_eq]; simp
    rw [hev.deriv_eq]; simp
  have hT : Tendsto (fun t => -deriv (fun x => deriv (fun y => u t y) x) 0) (𝓝[<] 1) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.2; constructor
    · have h3 : Tendsto (fun t => -deriv (fun x => deriv (fun y => u t y) x) 0) (𝓝 1)
          (𝓝 (-deriv (fun x => deriv (fun y => u 1 y) x) 0)) := (hc2.tendsto 1).neg
      rw [hg1, neg_zero] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0:ℝ) < 1)] with t ht
      exact hpos t ht 0 (by norm_num)
  have hL := Real.tendsto_log_nhdsGT_zero.comp hT
  have hR : Tendsto (fun t => 2 * deriv (fun s => u s 0) t) (𝓝[<] 1)
      (𝓝 (2 * deriv (fun s => u s 0) 1)) :=
    ((hc1.tendsto 1).const_mul 2).mono_left nhdsWithin_le_nhds
  have heq : (fun t => 2 * deriv (fun s => u s 0) t) =ᶠ[𝓝[<] 1]
      (Real.log ∘ fun t => -deriv (fun x => deriv (fun y => u t y) x) 0) := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0:ℝ) < 1)] with t ht
    exact hpde t ht 0 (by norm_num)
  exact not_tendsto_nhds_of_tendsto_atBot hL _ (hR.congr' heq)
