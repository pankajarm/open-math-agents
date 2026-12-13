import OMAStatements.S_mo_431801
import Mathlib
-- Credit: @pankajarm
open OMA.S_mo_431801

theorem x219w4_imQuat_re (v : Fin 3 → ℝ) : (imQuat v).re = 0 := rfl
theorem x219w4_imQuat_imI (v : Fin 3 → ℝ) : (imQuat v).imI = v 0 := rfl
theorem x219w4_imQuat_imJ (v : Fin 3 → ℝ) : (imQuat v).imJ = v 1 := rfl
theorem x219w4_imQuat_imK (v : Fin 3 → ℝ) : (imQuat v).imK = v 2 := rfl

theorem OMA.solution : type_of% @OMA.S_mo_431801.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p q
    rw [Quaternion.re_sub, Quaternion.re_mul, Quaternion.re_mul]
    ring
  · intro v
    refine ⟨rfl, ?_⟩
    funext i
    fin_cases i <;> rfl
  · intro q hq
    apply Quaternion.ext
    · exact hq.symm
    · rfl
    · rfl
    · rfl
  · intro c u v
    constructor
    · apply Quaternion.ext <;>
        simp only [Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
          x219w4_imQuat_re, x219w4_imQuat_imI, x219w4_imQuat_imJ, x219w4_imQuat_imK,
          Pi.add_apply] <;> ring
    · apply Quaternion.ext <;>
        simp only [Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul,
          Quaternion.imK_smul,
          x219w4_imQuat_re, x219w4_imQuat_imI, x219w4_imQuat_imJ, x219w4_imQuat_imK,
          Pi.smul_apply, smul_eq_mul, mul_zero]
  · intro u v
    apply Quaternion.ext <;>
      simp only [Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
        Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
        x219w4_imQuat_re, x219w4_imQuat_imI, x219w4_imQuat_imJ, x219w4_imQuat_imK,
        two_smul, Pi.add_apply, cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
      ring
