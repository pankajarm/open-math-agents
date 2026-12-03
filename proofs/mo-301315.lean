import OMAStatements.S_mo_301315
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_301315.main := by
  refine ⟨?_, ?_⟩
  · unfold OMA.S_mo_301315.psi
    have h1 : Nat.divisors 9 = {1, 3, 9} := by decide
    have h2 : Nat.primeFactors 9 = {3} := by
      rw [show (9:ℕ) = 3 ^ 2 by norm_num, Nat.primeFactors_prime_pow (by norm_num) Nat.prime_three]
    have j3 : jacobiSym 2 3 = -1 := by
      rw [jacobiSym.at_two (by decide)]; decide
    have j9 : jacobiSym 2 9 = 1 := by
      rw [jacobiSym.at_two (by decide)]; decide
    rw [h1, h2]
    simp [j3, j9]
  · rintro ⟨x, hx⟩
    revert x; decide

