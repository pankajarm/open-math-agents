import OMAStatements.S_mo_490440_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Logic.ExistsUnique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_490440_c2

theorem OMA.solution : type_of% @OMA.S_mo_490440_c2.main := by
  intro L u v hL hu
  have hL' := hL.ne'
  have hu' := hu.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r
    refine ⟨r*u/L, ?_, ?_⟩
    · field_simp
    · intro y hy
      field_simp at hy ⊢
      linarith
  · rintro ⟨x,y⟩
    refine ⟨?_, ?_, ?_⟩
    · apply Prod.ext <;> simp only [J, A, B, C, Prod.fst_neg, Prod.snd_neg] <;>
        field_simp <;> ring
    · apply Prod.ext <;> simp only [J, A, B, C, dz] <;> field_simp <;> ring
    · intro h
      change 0 < x*(A L u v*x + B L u v*y) - y*(-B L u v*x - C L u*y)
      have hq : x*(A L u v*x + B L u v*y) - y*(-B L u v*x - C L u*y) =
          (u/L)*x^2 + (L/u)*(y-v*x/u)^2 := by
        unfold A B C
        field_simp
        ring
      rw [hq]
      by_cases hx : x = 0
      · subst x
        have hy : y ≠ 0 := fun e => h (by rw [e]; rfl)
        simp only [mul_zero, zero_div, sub_zero, zero_pow (by decide : 2 ≠ 0), zero_add]
        exact mul_pos (div_pos hL hu) (sq_pos_of_ne_zero hy)
      · exact add_pos_of_pos_of_nonneg (mul_pos (div_pos hu hL) (sq_pos_of_ne_zero hx))
          (mul_nonneg (div_pos hL hu).le (sq_nonneg _))
  · intro t x y ht
    simp only [dz,B,C]
    field_simp
    ring
  · refine ⟨L/u^2, 2*L*v/u^3, ?_⟩
    intro t ht
    unfold A B C
    refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring
