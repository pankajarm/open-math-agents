import OMAStatements.S_oeis_a059837_c2
import Mathlib

/-!
Proof outline. Split t into even and odd. With F = (2m)! the four terms involved are
diagonal (2m) = F * C(2m, m), diagonal (2m+1) = (2m+1) F * C(2m+1, m),
diagonal (2m+2) = (2m+2)(2m+1) F * C(2m+2, m+1) and
diagonal (2m+3) = (2m+3)(2m+2)(2m+1) F * C(2m+3, m+1) (dE, dO, dE2, dO3). The binomial
coefficients are related by (m+1) C(2m+1, m) = (2m+1) C(2m, m) (ch1),
C(2m+2, m+1) = 2 C(2m+1, m) (ch2) and (m+2) C(2m+3, m+1) = (2m+3) C(2m+2, m+1) (ch3), and
the recurrence is a linear combination of these relations in each case.
-/

namespace OMA.P_oeis_a059837_c2
open OMA.S_oeis_a059837_c2

lemma ch1 (m : ℕ) : ((m : ℤ) + 1) * ((2 * m + 1).choose m : ℤ) = (2 * (m : ℤ) + 1) * ((2 * m).choose m : ℤ) := by
  have h := Nat.add_one_mul_choose_eq (2 * m) m
  rw [Nat.choose_symm_half m] at h
  have h' : (((2 * m).succ * (2 * m).choose m : ℕ) : ℤ) = (((2 * m + 1).choose m * m.succ : ℕ) : ℤ) := by
    rw [h]
  push_cast at h'
  linarith

lemma ch2 (m : ℕ) : ((2 * m + 2).choose (m + 1) : ℤ) = 2 * ((2 * m + 1).choose m : ℤ) := by
  have h : (2 * m + 2).choose (m + 1) = (2 * m + 1).choose m + (2 * m + 1).choose (m + 1) :=
    Nat.choose_succ_succ (2 * m + 1) m
  rw [Nat.choose_symm_half m] at h
  rw [h]
  push_cast
  ring

lemma ch3 (m : ℕ) : ((m : ℤ) + 2) * ((2 * m + 3).choose (m + 1) : ℤ) =
    (2 * (m : ℤ) + 3) * ((2 * m + 2).choose (m + 1) : ℤ) := by
  have h := Nat.add_one_mul_choose_eq (2 * m + 2) (m + 1)
  have e : (2 * m + 2).succ.choose (m + 1).succ = (2 * m + 3).choose (m + 1) :=
    Nat.choose_symm_half (m + 1)
  rw [e] at h
  have h' : (((2 * m + 2).succ * (2 * m + 2).choose (m + 1) : ℕ) : ℤ) =
      (((2 * m + 3).choose (m + 1) * (m + 1).succ : ℕ) : ℤ) := by rw [h]
  push_cast at h'
  linarith

lemma dE (m : ℕ) : diagonal (2 * m) = ((2 * m).factorial : ℤ) * ((2 * m).choose m : ℤ) := by
  unfold diagonal
  rw [show 2 * m / 2 = m by omega]

lemma dO (m : ℕ) : diagonal (2 * m + 1) =
    (2 * (m : ℤ) + 1) * ((2 * m).factorial : ℤ) * ((2 * m + 1).choose m : ℤ) := by
  unfold diagonal
  rw [show (2 * m + 1) / 2 = m by omega, Nat.factorial_succ]
  push_cast
  ring

lemma dE2 (m : ℕ) : diagonal (2 * m + 2) =
    (2 * (m : ℤ) + 2) * (2 * (m : ℤ) + 1) * ((2 * m).factorial : ℤ) *
      ((2 * m + 2).choose (m + 1) : ℤ) := by
  unfold diagonal
  rw [show (2 * m + 2) / 2 = m + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  ring

lemma dO3 (m : ℕ) : diagonal (2 * m + 3) =
    (2 * (m : ℤ) + 3) * (2 * (m : ℤ) + 2) * (2 * (m : ℤ) + 1) * ((2 * m).factorial : ℤ) *
      ((2 * m + 3).choose (m + 1) : ℤ) := by
  unfold diagonal
  rw [show (2 * m + 3) / 2 = m + 1 by omega, Nat.factorial_succ, Nat.factorial_succ,
    Nat.factorial_succ]
  push_cast
  ring

theorem main' : ∀ t : ℕ, let n : ℤ := (t : ℤ)+2;
    (n+1)*diagonal (t+2) - 2*n*diagonal (t+1) - 4*n*(n-1)^2*diagonal t = 0 := by
  intro t n
  rcases Nat.even_or_odd' t with ⟨m, rfl | rfl⟩
  · have hn : n = 2 * (m : ℤ) + 2 := by show ((2 * m : ℕ) : ℤ) + 2 = _; push_cast; ring
    rw [hn, dE2, dO, dE, ch2]
    linear_combination 4 * (2 * (m : ℤ) + 2) * (2 * (m : ℤ) + 1) * ((2 * m).factorial : ℤ) * ch1 m
  · have hn : n = 2 * (m : ℤ) + 3 := by show ((2 * m + 1 : ℕ) : ℤ) + 2 = _; push_cast; ring
    rw [hn, show 2 * m + 1 + 2 = 2 * m + 3 from rfl, show 2 * m + 1 + 1 = 2 * m + 2 from rfl,
      dO3, dE2, dO]
    have h2 := ch2 m
    have h3 := ch3 m
    linear_combination 2 * ((2 * (m : ℤ) + 3) * (2 * (m : ℤ) + 2) * (2 * (m : ℤ) + 1) *
      ((2 * m).factorial : ℤ)) * h3 + (2 * (m : ℤ) + 3) * (2 * (m : ℤ) + 2) * (2 * (m : ℤ) + 1) *
      ((2 * m).factorial : ℤ) * (4 * (m : ℤ) + 4) * h2

end OMA.P_oeis_a059837_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a059837_c2.main :=
  OMA.P_oeis_a059837_c2.main'
