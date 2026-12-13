import OMAStatements.S_mo_247923
import Mathlib
-- Credit: @pankajarm

theorem OMA.bott_loop_mul_aux {A : Type} [Ring A] [Algebra ℂ A] (p : A) (hp : p * p = p)
    (a b : ℂ) : (1 + a • p) * (1 + b • p) = 1 + (a + b + a * b) • p := by
  rw [mul_add, add_mul, add_mul, one_mul, mul_one, smul_mul_smul_comm, hp, add_smul, add_smul, one_mul]
  abel

theorem OMA.solution : type_of% @OMA.S_mo_247923.main := by
  intro A _ _ _ _
  refine ⟨?_, ?_⟩
  · intro p hp hs
    intro f
    refine ⟨?_, ?_, ?_⟩
    · simp [f]
    · intro z w
      simp only [f]
      rw [OMA.bott_loop_mul_aux p hp]
      congr 2
      ring
    · intro z hz
      have hst : star (1 + (z - 1) • p) = 1 + (star z - 1) • p := by
        rw [star_add, star_one, star_smul, hs, star_sub, star_one]
      have hz' : z * star z = 1 := by rw [mul_comm]; exact hz
      simp only [f]
      rw [hst, OMA.bott_loop_mul_aux p hp, OMA.bott_loop_mul_aux p hp]
      constructor
      · have : star z - 1 + (z - 1) + (star z - 1) * (z - 1) = 0 := by
          linear_combination hz
        rw [this, zero_smul, add_zero]
      · have : z - 1 + (star z - 1) + (z - 1) * (star z - 1) = 0 := by
          linear_combination hz'
        rw [this, zero_smul, add_zero]
  · intro p q hp hq hpq hqp z
    rw [mul_add, add_mul, add_mul, one_mul, mul_one, smul_mul_smul_comm, hpq, smul_zero,
      add_zero, smul_add, add_assoc, one_mul]
