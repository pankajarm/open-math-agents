import OMAStatements.S_oeis_a324036_c2
import Mathlib

namespace OMA.P_oeis_a324036_c2

open OMA.S_oeis_a324036_c2

/-- The odd part of `2 ^ e * m` is `m` when `m` is odd. -/
lemma oddPart (e m : ℕ) (hm : m % 2 = 1) :
    (2 ^ e * m) / 2 ^ ((2 ^ e * m).factorization 2) = m := by
  have hm0 : m ≠ 0 := by omega
  have hnd : ¬ (2 ∣ m) := by omega
  have hfe : (2 ^ e * m).factorization 2 = e := by
    rw [Nat.factorization_mul (by positivity) hm0]
    simp [Nat.prime_two.factorization, Nat.factorization_eq_zero_of_not_dvd hnd]
  rw [hfe, Nat.mul_div_cancel_left _ (by positivity)]

lemma fs1 (k : ℕ) : fsMap (1 + 8 * k) = 1 + 6 * k := by
  have h : ¬ ((1 + 8 * k) % 8 = 5) := by omega
  rw [fsMap, if_neg h, show 3 * (1 + 8 * k) + 1 = 2 ^ 2 * (1 + 6 * k) by ring]
  exact oddPart 2 (1 + 6 * k) (by omega)

lemma fs3 (k : ℕ) : fsMap (3 + 8 * k) = 5 + 12 * k := by
  have h : ¬ ((3 + 8 * k) % 8 = 5) := by omega
  rw [fsMap, if_neg h, show 3 * (3 + 8 * k) + 1 = 2 ^ 1 * (5 + 12 * k) by ring]
  exact oddPart 1 (5 + 12 * k) (by omega)

lemma fs5 (k : ℕ) : fsMap (5 + 8 * k) = 1 + 2 * k := by
  have h : (5 + 8 * k) % 8 = 5 := by omega
  rw [fsMap, if_pos h]
  omega

lemma fs7 (k : ℕ) : fsMap (7 + 8 * k) = 11 + 12 * k := by
  have h : ¬ ((7 + 8 * k) % 8 = 5) := by omega
  rw [fsMap, if_neg h, show 3 * (7 + 8 * k) + 1 = 2 ^ 1 * (11 + 12 * k) by ring]
  exact oddPart 1 (11 + 12 * k) (by omega)

/-- The Formula line of the entry, now a theorem about `fsMap`. -/
lemma formula (n : ℕ) :
    aSeq n = if n % 4 = 0 then (2 + 3 * n) / 2 else if n % 4 = 2 then n / 2 else 2 + 3 * n := by
  have hr : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hr with h | h | h | h
  · have e : aSeq n = fsMap (1 + 8 * (n / 4)) := by unfold aSeq; congr 1; omega
    rw [e, fs1, if_pos h]
    omega
  · have e : aSeq n = fsMap (3 + 8 * (n / 4)) := by unfold aSeq; congr 1; omega
    rw [e, fs3, if_neg (by omega : ¬ (n % 4 = 0)), if_neg (by omega : ¬ (n % 4 = 2))]
    omega
  · have e : aSeq n = fsMap (5 + 8 * (n / 4)) := by unfold aSeq; congr 1; omega
    rw [e, fs5, if_neg (by omega : ¬ (n % 4 = 0)), if_pos h]
    omega
  · have e : aSeq n = fsMap (7 + 8 * (n / 4)) := by unfold aSeq; congr 1; omega
    rw [e, fs7, if_neg (by omega : ¬ (n % 4 = 0)), if_neg (by omega : ¬ (n % 4 = 2))]
    omega

/-- Barker's recurrence, as a consequence of the formula. -/
lemma barker (n : ℕ) (hn : 7 < n) :
    (aSeq n : ℤ) = 2 * (aSeq (n - 4) : ℤ) - (aSeq (n - 8) : ℤ) := by
  have h4 : (n - 4) % 4 = n % 4 := by omega
  have h8 : (n - 8) % 4 = n % 4 := by omega
  rw [formula n, formula (n - 4), formula (n - 8), h4, h8]
  split_ifs <;> omega

end OMA.P_oeis_a324036_c2

open OMA.P_oeis_a324036_c2 OMA.S_oeis_a324036_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a324036_c2.main :=
  ⟨fun k => ⟨fs1 k, fs3 k, fs5 k, fs7 k⟩, formula, barker⟩
