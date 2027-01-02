import OMAStatements.S_mo_409408_c2
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_409408_c2

theorem OMA.solution : type_of% @OMA.S_mo_409408_c2.main := by
  intro n m hn hm
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  refine ⟨?_,?_,?_⟩
  · intro x y
    unfold square same
    change (∃ a : ℤ, _) ↔ ∃ a : ℤ, m*x-y=m*n*a
    apply exists_congr
    intro a
    have hc : m*x-y = m*n*a ↔ (m : ℚ)*x-y = (m : ℚ)*n*a := by norm_cast
    rw [hc]
    field_simp
  · intro x y
    unfold same
    rw [← mul_sub]
    constructor
    · rintro ⟨k,hk⟩
      rw [mul_assoc] at hk
      exact ⟨k, mul_left_cancel₀ hm.ne' hk⟩
    · rintro ⟨k,hk⟩
      exact ⟨k, by rw [hk,mul_assoc]⟩
  · intro h
    simp only [same,sub_zero,dvd_refl,true_and]
    intro hdiv
    have hle := Int.le_of_dvd hn hdiv
    nlinarith
