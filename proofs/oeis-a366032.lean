import OMAStatements.S_oeis_a366032
import Mathlib

namespace OMA.W283

open OMA.S_oeis_a366032 in
theorem rb3 (k : ℕ) : replacementBottom 3 k = Nat.dist 1 (Nat.dist 3 k) := by
  show bottom 2 ((([] ++ [Nat.nth Nat.Prime 0]) ++ [Nat.nth Nat.Prime 1]) ++ [k]) = _
  rw [Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three]
  rfl

end OMA.W283

open OMA.S_oeis_a366032 in
theorem OMA.solution : type_of% @OMA.S_oeis_a366032.main := by
  have p2 : primeAt 2 = 3 := Nat.nth_prime_one_eq_three
  have p3 : primeAt 3 = 5 := Nat.nth_prime_two_eq_five
  have hL : IsLeast (replacements 3) 7 := by
    refine ⟨⟨by rw [p2]; norm_num, by decide, ?_⟩, ?_⟩
    · rw [OMA.W283.rb3]; decide
    · rintro k ⟨hk1, hk2, hk3⟩
      rw [p2] at hk1
      rw [OMA.W283.rb3] at hk3
      by_contra h
      obtain ⟨m, rfl⟩ := hk2
      have : m = 2 := by omega
      subst this
      exact hk3 (by decide)
  refine ⟨?_, hL, ⟨7, hL, by rw [p3]; norm_num⟩⟩
  rintro n hn ⟨k, hk, hd⟩ hG
  have hk' : k = primeAt n := by omega
  subst hk'
  exact hk.1.2.2 (hG n (by omega))
