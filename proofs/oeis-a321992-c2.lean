import OMAStatements.S_oeis_a321992_c2
import Mathlib

namespace OrdowskiSeven

open OMA.S_oeis_a321992_c2

lemma equiv (n q : ℕ) : 2 ^ (q - 1) ≡ 1 [MOD prime n] ↔ A014664 n ∣ q - 1 := by
  rw [A014664, orderOf_dvd_iff_pow_eq_one, ← ZMod.natCast_eq_natCast_iff]
  push_cast
  rfl

lemma prime_four : prime 4 = 7 := by
  simp [prime, Nat.nth_prime_three_eq_seven]

lemma ord_seven : A014664 4 = 3 := by
  rw [A014664, prime_four]
  apply orderOf_eq_prime
  · decide
  · decide

lemma a_four : a 4 = 13 := by
  rw [a, prime_four]
  apply le_antisymm
  · apply Nat.sInf_le
    refine ⟨by norm_num, by norm_num, ?_⟩
    decide
  · refine le_csInf ⟨13, by norm_num, by norm_num, by decide⟩ ?_
    rintro q ⟨hq, hq7, hmod⟩
    by_contra hlt
    push Not at hlt
    unfold Nat.ModEq at hmod
    interval_cases q <;> revert hq hq7 hmod <;> decide

end OrdowskiSeven

theorem OMA.solution : type_of% @OMA.S_oeis_a321992_c2.main := by
  refine ⟨OrdowskiSeven.equiv, OrdowskiSeven.prime_four, OrdowskiSeven.ord_seven,
    OrdowskiSeven.a_four, ?_⟩
  rw [OrdowskiSeven.ord_seven, OrdowskiSeven.a_four]
  norm_num
