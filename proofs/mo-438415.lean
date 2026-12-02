import OMAStatements.S_mo_438415
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_438415.main := by
  intro a b C hb hC x hx
  set y : ℝ → ℝ := fun x => (a + x) / (2 * b) with hy
  have hyd : ∀ x, HasDerivAt y (1 / (2 * b)) x := by
    intro x
    have := ((hasDerivAt_id x).const_add a).div_const (2 * b)
    simpa [y] using this
  have hd1 : ∀ x, Real.cos (y x) ≠ 0 →
      HasDerivAt (OMA.S_mo_438415.h a b C) (Real.tan (y x) / b) x := by
    intro x hx
    have ht : HasDerivAt (fun x => Real.tan (y x)) (1 / Real.cos (y x) ^ 2 * (1 / (2 * b))) x :=
      (Real.hasDerivAt_tan hx).comp x (hyd x)
    have hpos : (0:ℝ) < 1 + Real.tan (y x) ^ 2 := by positivity
    have hl := ((ht.pow 2).const_add 1).log hpos.ne'
    have hl2 := hl.sub_const (Real.log (2 * C * b ^ 2))
    refine hl2.congr_deriv ?_
    have hc2 : Real.cos (y x) ^ 2 ≠ 0 := pow_ne_zero _ hx
    simp only [Pi.pow_apply]
    rw [Real.tan_eq_sin_div_cos]
    have := Real.sin_sq_add_cos_sq (y x)
    field_simp
    norm_num
    have hc : Real.cos (y x) * (Real.cos (y x))⁻¹ = 1 := mul_inv_cancel₀ hx
    linear_combination (2 * Real.sin (y x)) * hc
  have hopen : IsOpen {x | Real.cos (y x) ≠ 0} :=
    isOpen_ne_fun (Real.continuous_cos.comp (by fun_prop)) continuous_const
  have hev : deriv (OMA.S_mo_438415.h a b C) =ᶠ[nhds x] fun x => Real.tan (y x) / b := by
    filter_upwards [hopen.mem_nhds hx] with z hz
    exact (hd1 z hz).deriv
  rw [hev.deriv_eq]
  have hx' : Real.cos (y x) ≠ 0 := hx
  have ht0 := (Real.hasDerivAt_tan hx').comp x (hyd x)
  have ht : HasDerivAt (fun x => Real.tan (y x) / b) _ x := ht0.div_const b
  rw [ht.deriv]
  unfold OMA.S_mo_438415.h
  have hpos : (0:ℝ) < 1 + Real.tan (y x) ^ 2 := by positivity
  have hpos2 : (0:ℝ) < 2 * C * b ^ 2 := by positivity
  rw [Real.exp_sub, Real.exp_log hpos, Real.exp_log hpos2]
  change _ = C * ((1 + Real.tan (y x) ^ 2) / (2 * C * b ^ 2))
  rw [Real.tan_eq_sin_div_cos]
  have := Real.sin_sq_add_cos_sq (y x)
  field_simp
  linear_combination (-1 : ℝ) * this
