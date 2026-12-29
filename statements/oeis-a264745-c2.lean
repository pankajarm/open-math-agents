-- corrects: oeis-a264745
import Mathlib

/-!
# A264745: array A(n,k) = Fibonacci(2^(n-1)*(2*k-1) + 1), row generating function with the index of A001566 corrected

Source: https://oeis.org/A264745 (entry by L. Edson Jeffery, Nov 23 2015); https://oeis.org/A001566
Credit: corrected version by @pankajarm.

Entry: rectangular array A read by upward antidiagonals in which the entry in row n and column k
is A(n,k) = Fibonacci(2^(n-1)*(2*k-1) + 1), n,k >= 1.
Formula section:
  Conjectured g.f. for row n: x*(A000045(2^(n-1)+1) - A000045(2^(n-1)-1)*x)/(1 - A001566(n)*x + x^2), n >= 1.
A000045 is the Fibonacci sequence, `Nat.fib` (F(0) = 0, F(1) = 1). A001566 is the sequence with
offset 0 given by a(0) = 3, a(n) = a(n-1)^2 - 2 (3, 7, 47, 2207, ...), as in its own entry;
a(n) = Lucas(2^(n+1)).

What changed. The former edition used A001566(n) exactly as printed. Because A001566 has
offset 0, that index is off by one: row 1 is F(2k) = 1, 3, 8, 21, ..., whose g.f. is
x/(1 - 3x + x^2), with middle coefficient 3 = A001566(0), while the printed line gives
A001566(1) = 7, and the former edition was refuted at the x^2 coefficient of row 1 (3 - 7 against
0). The coefficient that the rows satisfy is Lucas(2^n) = A001566(n-1). This edition replaces
A001566(n) by A001566(n-1); nothing else differs from the former edition.

The g.f. of row n is the power series of the row, sum_{k >= 1} A(n,k) x^k, written here as
X * sum_{j >= 0} A(n,j+1) X^j. The statement is, for every n >= 1, the identity of formal power
series over the rationals after multiplication by the denominator 1 - A001566(n-1) X + X^2
(whose constant term is 1):
  (X * sum_j A(n,j+1) X^j) * (1 - A001566(n-1) X + X^2) = X * (F(2^(n-1)+1) - F(2^(n-1)-1) X).
-/

namespace OMA.S_oeis_a264745_c2

/-- The array: A(n,k) = Fibonacci(2^(n-1)*(2*k-1) + 1). -/
def A (n k : ℕ) : ℕ := Nat.fib (2 ^ (n - 1) * (2 * k - 1) + 1)

/-- A001566: a(0) = 3, a(n) = a(n-1)^2 - 2. -/
def A001566 : ℕ → ℤ
  | 0 => 3
  | (n + 1) => A001566 n ^ 2 - 2

/-- The g.f. of row n of A264745, for every n >= 1, with A001566(n-1) in the denominator. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    PowerSeries.X * PowerSeries.mk (fun j => (A n (j + 1) : ℚ)) *
        (1 - (PowerSeries.C : ℚ →+* PowerSeries ℚ) (A001566 (n - 1) : ℚ) * PowerSeries.X +
          PowerSeries.X ^ 2) =
      PowerSeries.X * ((PowerSeries.C : ℚ →+* PowerSeries ℚ) (Nat.fib (2 ^ (n - 1) + 1) : ℚ) -
        (PowerSeries.C : ℚ →+* PowerSeries ℚ) (Nat.fib (2 ^ (n - 1) - 1) : ℚ) *
          PowerSeries.X) := by
  sorry

end OMA.S_oeis_a264745_c2
