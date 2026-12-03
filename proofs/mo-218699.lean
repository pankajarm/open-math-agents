import OMAStatements.S_mo_218699
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_218699.main := by
  intro Q
  refine ⟨?_, ?_⟩
  · intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul]
      have : Matrix.mulVec Q (fun _ => (1:ℝ)) = (1/2 : ℝ) • (fun _ => 1) := by
        ext i; fin_cases i <;> simp [Q, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [this, smul_smul, pow_succ]
  · intro k; ring
