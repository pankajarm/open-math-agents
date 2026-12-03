import OMAStatements.S_mo_331509
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_331509.main := by
  intro Ω _ μ _ Y _ f g hg
  constructor
  · intro hbest
    obtain ⟨φ, hφ1, hφx⟩ := exists_dual_vector'' ℝ (Submodule.Quotient.mk (f - g) : Lp ℝ 1 μ ⧸ Y)
    refine ⟨φ.comp Y.mkQL, ?_, ?_, ?_⟩
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => ?_)
      simp only [ContinuousLinearMap.comp_apply, Submodule.mkQL_apply, Submodule.mkQ_apply, one_mul]
      calc _ ≤ ‖φ‖ * ‖(Submodule.Quotient.mk x : Lp ℝ 1 μ ⧸ Y)‖ := φ.le_opNorm _
        _ ≤ 1 * ‖x‖ := mul_le_mul hφ1 (Submodule.Quotient.norm_mk_le Y _) (norm_nonneg _) zero_le_one
        _ = ‖x‖ := one_mul _
    · intro h hh
      simp [(Submodule.Quotient.mk_eq_zero Y).2 hh]
    · simp only [ContinuousLinearMap.comp_apply, Submodule.mkQL_apply, Submodule.mkQ_apply]
      rw [hφx, RCLike.ofReal_real_eq_id, id]
      apply le_antisymm (Submodule.Quotient.norm_mk_le Y _)
      rw [show ‖(Submodule.Quotient.mk (f - g) : Lp ℝ 1 μ ⧸ Y)‖ = Metric.infDist (f - g) (Y : Set (Lp ℝ 1 μ)) from QuotientAddGroup.norm_mk (f - g)]
      apply (Metric.le_infDist (Set.nonempty_of_mem Y.zero_mem)).2
      intro y hy
      rw [dist_eq_norm, show f - g - y = f - (g + y) by abel]
      exact hbest _ (Y.add_mem hg hy)
  · rintro ⟨ℓ, hℓ1, hℓY, hℓ⟩ h hh
    calc ‖f - g‖ = ℓ (f - g) := hℓ.symm
      _ = ℓ (f - h) := by
        have : f - g = (f - h) + (h - g) := by abel
        rw [this, map_add, hℓY _ (Y.sub_mem hh hg), add_zero]
      _ ≤ ‖ℓ (f - h)‖ := Real.le_norm_self _
      _ ≤ ‖ℓ‖ * ‖f - h‖ := ℓ.le_opNorm _
      _ ≤ 1 * ‖f - h‖ := mul_le_mul_of_nonneg_right hℓ1 (norm_nonneg _)
      _ = ‖f - h‖ := one_mul _
