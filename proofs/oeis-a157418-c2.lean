import OMAStatements.S_oeis_a157418_c2
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Field.Basic

open OMA.S_oeis_a157418_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a157418_c2.main := by
  constructor
  · decide +kernel
  · intro K _ t B A C hu hv hb ha hc
    have h : B*(1-t*B)-t*(1+B)^2 = 0 := sub_eq_zero.mpr hb
    constructor
    · apply mul_left_cancel₀ hu
      calc
        (1+t)*C = 1+2*B := hc
        _ = (1+t) + t*(1+2*B)^2 + 2*(B*(1-t*B)-t*(1+B)^2) := by ring
        _ = (1+t) + t*(1+2*B)^2 := by rw [h]; ring
        _ = (1+t)*(1+(t+t^2)*C^2) := by rw [← hc]; ring
    · have hprod : (1+t*C)*(1-t*B) = 1+t := by
        apply mul_left_cancel₀ hu
        calc
          (1+t)*((1+t*C)*(1-t*B)) =
              (1+t+t*((1+t)*C))*(1-t*B) := by ring
          _ = (1+t+t*(1+2*B))*(1-t*B) := by rw [hc]
          _ = (1+t)*(1+t)+t*(B*(1-t*B)-t*(1+B)^2) := by ring
          _ = (1+t)*(1+t) := by rw [h]; ring
      apply mul_right_cancel₀ hv
      rw [ha, mul_assoc (t*C) (1+t*C) (1-t*B), hprod, ← hc]
      ring
