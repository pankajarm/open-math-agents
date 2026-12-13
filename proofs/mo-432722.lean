import OMAStatements.S_mo_432722
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_432722.main := by
  have h1 : OMA.S_mo_432722.doubleTransposition ≠ 1 := by
    unfold OMA.S_mo_432722.doubleTransposition; decide
  have h2 : OMA.S_mo_432722.doubleTransposition * OMA.S_mo_432722.doubleTransposition = 1 := by
    unfold OMA.S_mo_432722.doubleTransposition; decide
  have h3 : orderOf OMA.S_mo_432722.doubleTransposition = 2 := by
    apply orderOf_eq_prime
    · rw [sq]; exact h2
    · exact h1
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · unfold OMA.S_mo_432722.doubleTransposition
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
    decide
  · rw [Nat.card_zpowers, h3]
