import OMAStatements.S_mo_371286_c2
import Mathlib.Data.Real.Basic
import Mathlib.Logic.ExistsUnique
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

open OMA.S_mo_371286_c2

theorem OMA.solution : type_of% @OMA.S_mo_371286_c2.main := by
  intro a b c d
  constructor
  · rintro ⟨_,_,u,v,hc⟩
    have tr : a+d = 0 := (mul_eq_zero.mp (show (a+d)*c = 0 by
      linear_combination u)).resolve_right hc.ne'
    have j : c⁻¹*c = 1 := inv_mul_cancel₀ hc.ne'
    refine ⟨(c⁻¹*d,c⁻¹),?_,?_⟩
    · dsimp [compatible]
      refine ⟨inv_pos.mpr hc, ?_, j, ?_, rfl⟩
      · linear_combination tr + d*j
      · linear_combination c⁻¹*v - b*j
    · rintro ⟨x,y⟩ ⟨_,_,hy,_,hx⟩
      have e : y = c⁻¹ := mul_right_cancel₀ hc.ne' (hy.trans j.symm)
      exact Prod.ext ((show y*d = x from hx).symm.trans (congrArg (· * d) e)) e
  · rintro ⟨⟨x,y⟩,h,_⟩
    dsimp [compatible] at h
    obtain ⟨hy,ha,one,hb,hx⟩ := h
    have tr : a+d = 0 := by linear_combination ha + c*hx - d*one
    have v : c*b+d*d = -1 := by linear_combination c*hb - one - d*ha + d*tr
    have hc : 0 < c := by
      apply lt_of_not_ge
      intro hu
      linarith [mul_nonpos_of_nonneg_of_nonpos hy.le hu]
    refine ⟨?_,?_,?_,v,hc⟩
    · linear_combination v + (a-d)*tr
    · linear_combination b*tr
    · linear_combination c*tr
