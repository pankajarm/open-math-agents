-- corrects: oeis-a295687
import Mathlib

/-!
# A295687: Bala's series for a(2n+7)

Source: https://oeis.org/A295687
Credit: @pankajarm

A295687 is the sequence with a(0) = 1, a(1) = 2, a(2) = 2, a(3) = 1 and
a(n) = a(n-1) + a(n-3) + a(n-4) for n >= 4; its terms begin 1, 2, 2, 1, 4, 8, 11, 16, 28, 47.
The entry records a conjecture of Peter Bala (Nov 27 2021):

  a(2n+7) = Fibonacci(n)^3 * Sum_{k >= 1} k^2 * Fibonacci(n*k) / Fibonacci(n+2)^(k+1),  n >= 1.

The problem asks for a proof of this identity for every n >= 1.

The theorem below states exactly this: for every n >= 1 the series of the real numbers
k^2 F(nk) / F(n+2)^(k+1), k = 1, 2, 3, ..., converges, and F(n)^3 times its sum equals a(2n+7).

The former edition stated only the first two of Bala's formulas in the entry, the recurrences
a(2n) = 3 a(2n-2) - a(2n-4) - (-1)^n and a(2n+1) = 3 a(2n-1) - a(2n-3) + 7 (-1)^n for n >= 2:
`a (2 * n) = 3 * a (2 * n - 2) - a (2 * n - 4) - (-1) ^ n ∧
a (2 * n + 1) = 3 * a (2 * n - 1) - a (2 * n - 3) + 7 * (-1) ^ n`.
These are given in the entry as formulas, not as the conjecture. The series did not occur in the
former edition at all; its own header said that it does not formalize the series conjecture.

Conventions.
* F is the Fibonacci sequence with F(0) = 0 and F(1) = 1 (`Nat.fib`). Only the indices nk >= 1,
  n >= 1 and n + 2 >= 3 occur, so no extension to negative indices is needed. Since n >= 1 we have
  F(n+2) >= 2, so no denominator is zero.
* The sum runs over k >= 1. The Lean summation index `k : ℕ` starts at 0, and the term taken at
  the index `k` is the one for `k + 1`.
* Convergence is `Summable` in the real numbers and the sum is `∑'`. All terms are nonnegative, so
  this is the same as convergence of the partial sums.
-/

namespace OMA.S_oeis_a295687_c2

/-- A295687: `a(n) = a(n-1) + a(n-3) + a(n-4)` with `a(0) = 1`, `a(1) = 2`, `a(2) = 2`,
`a(3) = 1`. -/
def a : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 2
  | 3 => 1
  | (n + 4) => a (n + 3) + a (n + 1) + a n

/-- The term `k^2 F(nk) / F(n+2)^(k+1)` of the series, as a real number. -/
noncomputable def term (n k : ℕ) : ℝ :=
  (k : ℝ) ^ 2 * (Nat.fib (n * k) : ℝ) / (Nat.fib (n + 2) : ℝ) ^ (k + 1)

theorem main : ∀ n : ℕ, 1 ≤ n →
    Summable (fun k : ℕ => term n (k + 1)) ∧
      (a (2 * n + 7) : ℝ) = (Nat.fib n : ℝ) ^ 3 * ∑' k : ℕ, term n (k + 1) := by
  sorry

end OMA.S_oeis_a295687_c2
