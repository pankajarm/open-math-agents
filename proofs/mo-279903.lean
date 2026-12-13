import OMAStatements.S_mo_279903
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_279903.main := by
  intro E _ _ _ _ Ric hc hpos
  have hK : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere 0 1
  have hne : (Metric.sphere (0 : E) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨w, hw, hmin⟩ := hK.exists_isMinOn hne hc.continuousOn
  have hw0 : w ≠ 0 := by
    intro h; rw [h] at hw; simp at hw
  have hk : 0 < Ric w w := hpos w hw0
  have key : ∀ v : E, Ric w w * ‖v‖ ^ 2 ≤ Ric v v := by
    intro v
    by_cases hv : v = 0
    · subst hv; simp
    have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    set u : E := ‖v‖⁻¹ • v with hu
    have hus : u ∈ Metric.sphere (0 : E) 1 := by
      simp [hu, norm_smul, hn.ne']
    have h1 : Ric w w ≤ Ric u u := hmin hus
    have hvu : v = ‖v‖ • u := by
      rw [hu, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    have : Ric v v = ‖v‖ ^ 2 * Ric u u := by
      conv_lhs => rw [hvu]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring
    rw [this]
    nlinarith [sq_nonneg ‖v‖]
  refine ⟨Ric w w, hk, key, ?_⟩
  intro G dL h g v
  have := key (dL g v)
  rwa [h] at this
