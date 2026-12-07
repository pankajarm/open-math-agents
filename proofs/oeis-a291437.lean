import OMAStatements.S_oeis_a291437
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a291437.main) := by
  intro h
  have h0 : (0 : ℕ) ∈ {k : ℕ | Even k ∧ OMA.S_oeis_a291437.NeverPrime k} := by
    refine ⟨⟨0, rfl⟩, fun m => ?_⟩
    simp [Nat.not_prime_one]
  have := h.2 h0
  omega
