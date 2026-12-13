import OMAStatements.S_mo_324403
import Mathlib
-- Credit: @pankajarm

theorem x202w7_infDist (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    (x : E) (hx : ‖x‖ < 1) :
    Metric.infDist x (Metric.sphere (0 : E) 1) = 1 - ‖x‖ := by
  apply le_antisymm
  · by_cases h0 : x = 0
    · subst h0
      obtain ⟨y, hy⟩ := exists_norm_eq E (zero_le_one' ℝ)
      have hm : y ∈ Metric.sphere (0 : E) 1 := by simpa using hy
      have := Metric.infDist_le_dist_of_mem (x := (0 : E)) hm
      rw [dist_comm, dist_zero_right, hy] at this
      simpa using this
    · have hn : 0 < ‖x‖ := norm_pos_iff.mpr h0
      have hm : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
      refine (Metric.infDist_le_dist_of_mem hm).trans (le_of_eq ?_)
      have he : ‖x‖⁻¹ • x - x = (‖x‖⁻¹ - 1) • x := by rw [sub_smul, one_smul]
      have hi : 1 ≤ ‖x‖⁻¹ := one_le_inv_iff₀.mpr ⟨hn, hx.le⟩
      rw [dist_comm, dist_eq_norm, he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      field_simp
  · have hne : (Metric.sphere (0 : E) 1).Nonempty := by
      obtain ⟨y, hy⟩ := exists_norm_eq E (zero_le_one' ℝ)
      exact ⟨y, by simpa using hy⟩
    refine (Metric.le_infDist hne).mpr ?_
    intro y hy
    rw [mem_sphere_zero_iff_norm] at hy
    rw [dist_eq_norm]
    have := norm_sub_norm_le y x
    rw [norm_sub_rev] at this ⊢
    · linarith [norm_sub_rev y x]

theorem OMA.solution : type_of% @OMA.S_mo_324403.main := by
  intro E _ _ _ x hx
  exact x202w7_infDist E x hx
