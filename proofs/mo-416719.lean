import OMAStatements.S_mo_416719
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_416719.main := by
  intro R _ q i j hij
  fin_cases i <;> fin_cases j <;>
    first
      | exact absurd rfl hij
      | (simp [Fin.sum_univ_five, OMA.S_mo_416719.a, OMA.S_mo_416719.T]; try ring)
