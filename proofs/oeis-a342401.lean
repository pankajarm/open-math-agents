import OMAStatements.S_oeis_a342401
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a342401.main) := by
  intro h
  have h0 : (0 : ℕ) ∈ {k : ℕ | OMA.S_oeis_a342401.han k ∧ k ≠ 3 ∧ k ≠ 10} :=
    ⟨fun m _ hm => absurd hm (Nat.not_lt_zero m), by decide, by decide⟩
  rw [← h] at h0
  exact absurd h0.1 (by decide)
