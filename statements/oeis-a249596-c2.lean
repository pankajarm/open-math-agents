-- corrects: oeis-a249596
import Mathlib

/-!
# A249596: moving the leading binary digit to the units place, with the index of A165781 corrected

A249596 (offset 1) is the binary analogue of A097717. A165781 (offset 0)
uses the multiplicative order of two modulo `2*k+1`.

The entry's comment: Conjecture: a(n) = n*A165781(n). - R. J. Mathar, Nov 11 2014

What changed. The former edition kept the indices as printed, a(n) = n*A165781(n). With the
offsets of the two entries (A249596 starts at n = 1, A165781 at n = 0) this is false at n = 2:
a(2) = 2, while 2*A165781(2) = 6. The data of both entries match a(n) = n*A165781(n - 1) for every
listed term (1 = 1*1, 2 = 2*1, 9 = 3*3, 4 = 4*1, 35 = 5*7, ...), so the printed index is a slip
by one. This edition states a(n) = n*A165781(n - 1) for n >= 1. All definitions are unchanged.

Sources: https://oeis.org/A249596, https://oeis.org/A097717,
https://oeis.org/A165781 and https://oeis.org/A002326
(OEIS Foundation, CC BY-SA 4.0).
Credit: corrected version by @pankajarm (former edition by @Solitude1312).
-/

namespace OMA.S_oeis_a249596_c2

/-- Remove the leading binary 1 from a positive integer and append it on the right. -/
def rotate (m : ℕ) : ℕ := 2 * (m - 2 ^ Nat.log 2 m) + 1

/-- The least positive integer whose exact quotient by n is its rotation. -/
noncomputable def a249596 (n : ℕ) : ℕ := sInf {m : ℕ | 0 < m ∧ m = n * rotate m}

/-- Least positive d with 2^d congruent to 1 modulo 2k+1, including d = 1 at k = 0. -/
noncomputable def period (k : ℕ) : ℕ :=
  sInf {d : ℕ | 0 < d ∧ 2 * k + 1 ∣ 2 ^ d - 1}

noncomputable def a165781 (k : ℕ) : ℕ := (2 ^ period k - 1) / (2 * k + 1)

theorem main : ∀ n : ℕ, 1 ≤ n → a249596 n = n * a165781 (n - 1) := by
  sorry

end OMA.S_oeis_a249596_c2
