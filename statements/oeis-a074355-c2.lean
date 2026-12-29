-- corrects: oeis-a074355
import Mathlib

/-!
# A074355: Coefficient of q^1 in nu(n), with (b, lambda) = (1, 3); Stephan's g.f. with the denominator corrected

Source: https://oeis.org/A074355 (conjecture by Ralf Stephan, May 09 2004)
Credit: corrected version by @pankajarm.

Definition (offset 0): nu(0) = 1, nu(1) = b and, for n >= 2,
nu(n) = b*nu(n-1) + lambda*(1+q+q^2+...+q^(n-2))*nu(n-2), with (b, lambda) = (1, 3);
a(n) is the coefficient of q^1 in nu(n). Data: 0, 0, 0, 3, 15, 45, 147, ...
Until Dec 01 2026 the entry had the formula line
G.f.: (9x^4+3x^3)/(1-3x-3x^2)^2 (conjectured). - Ralf Stephan, May 09 2004
The entry now reads
G.f.: (9x^4+3x^3)/(1-x-3x^2)^2 - conjectured by Ralf Stephan, May 09 2004; corrected by
Max Alekseyev, Dec 01 2026

What changed. The former edition stated the earlier line exactly as written. As written it is a slip:
its expansion is 3x^3 + 27x^4 + 153x^5 + ..., while a(4) = 15 (the entry's example gives
nu(4) = 19 + 15q + 12q^2), and the former edition was refuted at the coefficient of x^4.
With b = 1 the denominator that belongs to this recurrence is (1-x-3x^2)^2: the coefficients of
q^0 are A006130, with g.f. 1/(1-x-3x^2), and (3x^3+9x^4)/(1-x-3x^2)^2 = 3x^3 + 15x^4 + 45x^5 +
147x^6 + ... reproduces the data. This edition replaces the factor 1-3x-3x^2 by 1-x-3x^2;
the numerator, the definitions and everything else are those of the former edition.

Conventions:
* `nu b lam n` is a polynomial in `q` over `ℤ` (`Polynomial ℤ`, with `q = Polynomial.X`).
  For `n + 2` the sum `1 + q + ... + q^n` is `∑ i ∈ Finset.range (n + 1), q ^ i`.
* The g.f. is `A = Sum_{n ≥ 0} a(n) x^n` in `PowerSeries ℤ`, and the statement has the
  denominator cleared: `A * (1 - x - 3x^2)^2 = 9x^4 + 3x^3`. The denominator has constant
  term `1`, so it is a unit and this is equivalent to the quotient form.
-/

namespace OMA.S_oeis_a074355_c2

/-- `nu(0) = 1`, `nu(1) = b`, `nu(n) = b*nu(n-1) + lambda*(1+q+...+q^(n-2))*nu(n-2)`. -/
noncomputable def nu (b lam : ℤ) : ℕ → Polynomial ℤ
  | 0 => 1
  | 1 => Polynomial.C b
  | n + 2 => Polynomial.C b * nu b lam (n + 1) +
      Polynomial.C lam * (∑ i ∈ Finset.range (n + 1), Polynomial.X ^ i) * nu b lam n

/-- `a(n)` is the coefficient of `q^1` in `nu(n)` for `(b, lambda) = (1, 3)`. -/
noncomputable def a (n : ℕ) : ℤ := (nu 1 3 n).coeff 1

/-- The g.f. `(9x^4+3x^3)/(1-x-3x^2)^2`, denominator cleared. -/
theorem main :
    PowerSeries.mk a * (1 - (PowerSeries.X : PowerSeries ℤ) - 3 * PowerSeries.X ^ 2) ^ 2 =
      9 * PowerSeries.X ^ 4 + 3 * PowerSeries.X ^ 3 := by
  sorry

end OMA.S_oeis_a074355_c2
