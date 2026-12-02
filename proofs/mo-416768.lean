import OMAStatements.S_mo_416768
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_416768.main) := by
  rintro ⟨G, A, _, _, _, hPI, u, hu⟩
  obtain ⟨φ, -⟩ := hu ℂ (1 : G →* unitary ℂ)
  exact hPI.1 ⟨φ⟩
