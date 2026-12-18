import OMAStatements.S_mo_104023
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_104023 in
theorem OMA.S_mo_104023.iter_eq (m : Nat) : iterateDiff m = testPoint := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show inertiaDiff (iterateDiff m) = testPoint
    rw [ih]
    funext i
    cases i <;> decide

open OMA.S_mo_104023 in
theorem OMA.solution : type_of% @OMA.S_mo_104023.main := by
  refine ⟨by decide, by decide, ?_, ?_, by decide, by decide, by decide, ?_, OMA.S_mo_104023.iter_eq, by decide⟩
  · intro d h1 h2
    have e1 : c4 1 1 = -23 := by decide
    have e2 : discr 1 1 1 0 = -26 := by decide
    rw [e1] at h1
    rw [e2] at h2
    have h3 : d ∣ 8 * (-26) - 9 * (-23) := dvd_sub (dvd_mul_of_dvd_right h2 8) (dvd_mul_of_dvd_right h1 9)
    norm_num at h3
    exact h3
  · intro x; simp [equation]
  · intro i; cases i <;> rfl
