import OMAStatements.S_oeis_a335139
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a335139.main) := by
  intro h
  have h1 := h.2.2 1 one_pos
  have hp : OMA.S_oeis_a335139.p 2 = 3 := by
    simp [OMA.S_oeis_a335139.p, Nat.nth_prime_one_eq_three]
  have ha : OMA.S_oeis_a335139.a 1 = 2 := by
    simp [OMA.S_oeis_a335139.a]
  have hs : OMA.S_oeis_a335139.partialSum 1 = 1 := by
    simp [OMA.S_oeis_a335139.partialSum, hp, ha]
  rw [hs] at h1
  norm_num at h1
