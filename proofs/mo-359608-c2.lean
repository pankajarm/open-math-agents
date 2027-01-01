import OMAStatements.S_mo_359608_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring

open OMA.S_mo_359608_c2

private theorem turn {F : Type} [Field F] (t : F) (h : t ≠ 0) (X : List F) :
    exterior X t⁻¹ * t^X.length = reversed X t := by
  induction X with
  | nil => simp [exterior, reversed]
  | cons a xs ih =>
    change ((1+a*t⁻¹) * exterior xs t⁻¹) * t^(xs.length+1) = (t+a)*reversed xs t
    have ha : (1+a*t⁻¹)*t = t+a := by
      rw [add_mul, one_mul, mul_assoc, inv_mul_cancel₀ h, mul_one]
    rw [pow_succ, ← ih, ← ha]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_359608_c2.main := by
  intro F inst X Y
  have h0 (L : List F) : reversed L 0 = L.prod := by
    simp [reversed]
  refine ⟨?_, h0 X, h0 Y, ?_, ?_⟩
  · intro t ht
    rw [div_mul_div_comm, turn t ht X, turn t ht Y]
  · rw [h0 X, h0 Y]
    rfl
  · intro Z hz
    unfold graded
    apply Prod.ext
    · simp
      <;> omega
    · simp only [List.prod_append]
      exact mul_div_mul_right _ _ hz
