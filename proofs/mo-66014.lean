import OMAStatements.S_mo_66014
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_66014.main := by
  intro d ε T f hε hT hT1 hf
  set E := OMA.S_mo_66014.interpolate (fun i => f (OMA.S_mo_66014.coordinateBasis d i)) with hE
  have hS : OMA.S_mo_66014.reconstruct (fun i => f (OMA.S_mo_66014.coordinateBasis d i))
      = (1 / 2 : ℝ) • (E + ContinuousLinearMap.adjoint E) := rfl
  have hEb : ∀ i, E (OMA.S_mo_66014.coordinateBasis d i) = f (OMA.S_mo_66014.coordinateBasis d i) := by
    intro i
    simp [hE, OMA.S_mo_66014.interpolate]
  have hbn : ∀ i, ‖OMA.S_mo_66014.coordinateBasis d i‖ = 1 := by
    intro i
    simp [OMA.S_mo_66014.coordinateBasis]
  have hrepr : ∀ v i, (OMA.S_mo_66014.coordinateBasis d).repr v i = v i := by
    intro v i
    simp [OMA.S_mo_66014.coordinateBasis]
  have hD : ‖E - T‖ ≤ Real.sqrt d * ε := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    have hv : v = ∑ i, v i • OMA.S_mo_66014.coordinateBasis d i := by
      conv_lhs => rw [← (OMA.S_mo_66014.coordinateBasis d).sum_repr v]
      simp only [hrepr]
    have h1 : (E - T) v = ∑ i, v i • (E - T) (OMA.S_mo_66014.coordinateBasis d i) := by
      conv_lhs => rw [hv]
      simp [map_sum, map_smul]
    have h2 : ‖(E - T) v‖ ≤ ∑ i, |v i| * ε := by
      rw [h1]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_smul, Real.norm_eq_abs]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      have := hf (OMA.S_mo_66014.coordinateBasis d i)
      rw [hbn, mul_one, norm_sub_rev] at this
      simpa [hEb] using this
    have h3 : ∑ i, |v i| ≤ Real.sqrt d * ‖v‖ := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) (fun i => |v i|)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, sq_abs] at hcs
      have hn : ‖v‖ ^ 2 = ∑ i, (v i) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp
      rw [← hn] at hcs
      apply abs_le_of_sq_le_sq' _ (by positivity) |>.2
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      exact hcs
    calc ‖(E - T) v‖ ≤ ∑ i, |v i| * ε := h2
      _ = (∑ i, |v i|) * ε := by rw [Finset.sum_mul]
      _ ≤ (Real.sqrt d * ‖v‖) * ε := mul_le_mul_of_nonneg_right h3 hε
      _ = Real.sqrt d * ε * ‖v‖ := by ring
  simp only [hS]
  constructor
  · rw [map_smulₛₗ, map_add, ContinuousLinearMap.adjoint_adjoint, add_comm]
    simp
  · have : (1 / 2 : ℝ) • (E + ContinuousLinearMap.adjoint E) - T
        = (1 / 2 : ℝ) • ((E - T) + ContinuousLinearMap.adjoint (E - T)) := by
      rw [map_sub, hT]
      module
    rw [this, norm_smul]
    have h4 : ‖(E - T) + ContinuousLinearMap.adjoint (E - T)‖ ≤ 2 * (Real.sqrt d * ε) := by
      refine (norm_add_le _ _).trans ?_
      rw [LinearIsometryEquiv.norm_map]
      linarith
    rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]
    linarith
