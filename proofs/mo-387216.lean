import OMAStatements.S_mo_387216
import Mathlib

open scoped Kronecker in
theorem OMA.solution : type_of% @OMA.S_mo_387216.main := by
  open OMA.S_mo_387216 in
  have hmul : ∀ A B C A' B' C' : Matrix (Fin 2) (Fin 2) ℂ,
      str3 A B C * str3 A' B' C' = str3 (A * A') (B * B') (C * C') := by
    intro A B C A' B' C'
    simp only [str3, ← Matrix.mul_kronecker_mul]
  open OMA.S_mo_387216 in
  refine ⟨?_, ?_, ?_⟩
  · rw [hmul]
    have e : str3 (PY * PX) (PX * PZ) (PZ * PZ) = str3 ((-Complex.I) • PZ) ((-Complex.I) • PY) PI := by
      congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [PX, PY, PZ, PI]
    rw [e]
    simp only [str3, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
    ext i j
    simp [Matrix.smul_apply]
  · rw [hmul]
    have e : str3 (PX * PY) (PY * PZ) (PZ * PZ) = str3 (Complex.I • PZ) (Complex.I • PX) PI := by
      congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [PX, PY, PZ, PI]
    rw [e]
    simp only [str3, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
    ext i j
    simp [Matrix.smul_apply]
  · rw [hmul]
    have e : str3 (PX * PY) (PX * PI) (PY * PY) = str3 (Complex.I • PZ) PX PI := by
      congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [PX, PY, PZ, PI]
    rw [e]
    simp only [str3, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
