import OMAStatements.S_mo_469574_c2
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Basic

open OMA.S_mo_469574_c2

theorem OMA.solution : type_of% @OMA.S_mo_469574_c2.main := by
  have ratio (z : ℂ) : framed z ↔ ‖z‖ = 1 := by
    constructor
    · rintro ⟨a,b,ha,hb,rfl⟩
      rw [norm_div, hb, ha, div_one]
    · intro h
      exact ⟨1,z,norm_one,h,(div_one _).symm⟩
  refine ⟨?_, ratio, ?_⟩
  · intro E _ _ f ε J he df odd h1
    constructor
    · intro flat
      have hzero : f 0 = 0 := by
        have h := odd 0
        rw [neg_zero] at h
        linarith
      obtain ⟨r,hr,slope⟩ := exists_hasDerivAt_eq_slope f (deriv f) he
        df.continuous.continuousOn (fun t _ => (df t).hasDerivAt)
      rw [h1, hzero, sub_zero, sub_zero] at slope
      have hn : deriv f r ≠ 0 := slope.symm ▸ (div_pos one_pos he).ne'
      exact (smul_eq_zero.mp (flat r hr)).resolve_left hn
    · rintro rfl r _
      exact smul_zero _
  · intro z hz δ hδ
    have hu := (ratio z).mp hz
    let c := (δ/2 : ℝ)
    have hc : 0 < c := half_pos hδ
    have hnorm : ‖((1+c : ℝ) : ℂ)*z‖ = 1+c := by
      rw [norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    refine ⟨((1+c : ℝ) : ℂ)*z, ?_, ?_, ?_⟩
    · intro e
      rw [e, norm_zero] at hnorm
      linarith
    · rw [Complex.ofReal_add, Complex.ofReal_one, add_mul, one_mul, add_sub_cancel_left,
        norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
      exact half_lt_self hδ
    · rw [ratio, hnorm]
      linarith
