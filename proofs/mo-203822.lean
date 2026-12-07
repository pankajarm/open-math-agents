import OMAStatements.S_mo_203822
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_203822.main := by
  intro E B R σ hR hσ
  have hI : (∫ x in (0 : ℝ)..1,
      (((1/2 : ℝ) * E ((x+B)/(Real.sqrt (2*(R-1))*σ)) +
         (1/2 : ℝ) * E ((x-B)/(Real.sqrt (2*(R-1))*σ)))^((1 : ℕ)-1)) * x) = 1/2 := by
    simp only [Nat.sub_self, pow_zero, one_mul]
    rw [integral_id]
    norm_num
  rw [hI]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  constructor
  · intro h
    have : (σ - Real.sqrt 2 / 2) * (σ + Real.sqrt 2 / 2) = 0 := by
      nlinarith
    rcases mul_eq_zero.mp this with h1 | h1
    · left; linarith
    · right; linarith
  · rintro (h | h) <;> subst h <;> nlinarith

