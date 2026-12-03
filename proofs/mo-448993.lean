import OMAStatements.S_mo_448993
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_448993.main := by
  refine ⟨0, by simp, ⟨fun inst => ?_⟩⟩
  let e : Matrix (Fin 2) (Fin 2) (ZMod 2) → ZMod 2 := fun a => (MulOpposite.op a) • (1 : ZMod 2)
  have hx : ∀ (a : Matrix (Fin 2) (Fin 2) (ZMod 2)) (x : ZMod 2), (MulOpposite.op a) • x = x * e a := by
    intro a x
    fin_cases x
    · exact (smul_zero (A := ZMod 2) _).trans (zero_mul _).symm
    · exact (one_mul _).symm
  have hmul : ∀ a b : Matrix (Fin 2) (Fin 2) (ZMod 2), e (b * a) = e b * e a := by
    intro a b
    show (MulOpposite.op (b * a)) • (1 : ZMod 2) = _
    rw [MulOpposite.op_mul, mul_smul, hx, hx, one_mul, mul_comm]
  have hadd : ∀ a b : Matrix (Fin 2) (Fin 2) (ZMod 2), e (a + b) = e a + e b := by
    intro a b
    show (MulOpposite.op (a + b)) • (1 : ZMod 2) = _
    rw [MulOpposite.op_add, add_smul]
  have h1 : e 1 = 1 := by
    show (MulOpposite.op (1 : Matrix (Fin 2) (Fin 2) (ZMod 2))) • (1 : ZMod 2) = 1
    rw [MulOpposite.op_one, one_smul]
  let E : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod 2) := fun i j => Matrix.single i j 1
  have k1 : E 0 1 * E 1 0 = E 0 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E, Matrix.mul_apply, Matrix.single]
  have k2 : E 1 0 * E 0 1 = E 1 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E, Matrix.mul_apply, Matrix.single]
  have k3 : E 0 0 + E 1 1 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E, Matrix.single]
  have q : e (E 0 0) = e (E 1 1) := by
    rw [← k1, ← k2, hmul, hmul, mul_comm]
  have := h1
  rw [← k3, hadd, q] at this
  revert this
  generalize e (E 1 1) = w
  fin_cases w <;> decide
