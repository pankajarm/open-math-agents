import OMAStatements.S_mo_127336_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open OMA.S_mo_127336_c2

theorem OMA.solution : type_of% @OMA.S_mo_127336_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · simp [tangent]
  · intro h v
    apply Prod.ext
    · simp only [tangent, shear]
      ring
    · simp only [tangent, shear]
      ring
  · rintro ⟨a,b,c,d,hj,hcomm⟩
    have hc := congrArg Prod.fst (hcomm (1,0))
    have hs := congrArg Prod.fst (hj (1,0))
    simp [J, shear] at hc hs
    have hb : b = 0 := by linarith
    rw [hb] at hs
    nlinarith [sq_nonneg a]
