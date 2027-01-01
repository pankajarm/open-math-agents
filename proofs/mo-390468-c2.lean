import OMAStatements.S_mo_390468_c2
import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.Abel

open OMA.S_mo_390468_c2

theorem OMA.solution : type_of% @OMA.S_mo_390468_c2.main := by
  intro A inst alt fail
  refine ⟨?_, ?_, ?_⟩
  · intro V F mul inj
    obtain ⟨i, j, k, h⟩ := fail
    apply h
    apply inj
    funext x
    rw [mul, mul, mul, mul]
  · intro u hu x
    rw [alt, hu, neg_mul, one_mul]
  · intro u v huv x
    have h := alt (u+v) x
    simp only [add_mul, mul_add] at h
    rw [alt u x, alt v x] at h
    have hcross : (u*v)*x + (v*u)*x = 0 := by
      rw [← add_mul, huv, zero_mul]
    apply add_left_cancel (a := (u*u)*x + (v*v)*x)
    calc
      _ = (u*u)*x + v*(u*x) + (u*(v*x) + (v*v)*x) := by abel
      _ = _ := h
      _ = (u*u)*x + (v*v)*x + ((u*v)*x + (v*u)*x) := by abel
      _ = _ := by rw [hcross]
