import OMAStatements.S_mo_255393
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_255393.main := by
  intro Y L
  have hn : ∀ t : ℝ, 0 < t → ‖OMA.S_mo_255393.integrand Y L t‖ = t ^ (-2:ℝ) := by
    intro t ht
    unfold OMA.S_mo_255393.integrand
    rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, norm_div, norm_one, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, Real.rpow_neg ht.le,
      Real.rpow_two, one_div]
  refine ⟨hn, fun h => ?_⟩
  have h2 : MeasureTheory.IntegrableOn (fun t : ℝ => t ^ (-2:ℝ)) (Set.Ioo (0:ℝ) 1) :=
    MeasureTheory.IntegrableOn.congr_fun (f := fun t => ‖OMA.S_mo_255393.integrand Y L t‖)
      h.norm (fun t ht => hn t ht.1) measurableSet_Ioo
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff one_pos] at h2
  norm_num at h2
