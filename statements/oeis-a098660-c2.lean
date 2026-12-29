-- corrects: oeis-a098660
import Mathlib

/-!
# A098660: E.g.f. BesselI(0,2*sqrt(2)*x) + BesselI(1,2*sqrt(2)*x)/sqrt(2), the recurrence with its coefficients corrected

Source: https://oeis.org/A098660 (read on 2026-12-29)
Credit: corrected version by @pankajarm (former edition by @ivillar).

The sequence (offset 0) begins 1, 1, 4, 6, 24, 40, 160, 280, 1120, ...
The entry gives the generating function
  (1+4*x-sqrt(1-8*x^2))/(4*x*sqrt(1-8*x^2))
It is used here as the definition, exactly as in the former edition: a(n) is the
coefficient of x^n of that series, where the square root is the power series with
constant term 1 (the binomial series (1 + X)^(1/2) evaluated at the radicand minus 1),
with R = 1-8*X^2 the radicand. Multiplying numerator and denominator by sqrt(1-8x^2)
gives the form used below. The series is written as (G) / (C * x^1) with C of nonzero
constant term; the division by x^1 is the shift of the index by 1.

What changed. The former edition stated the line of the entry as it stood then
(R. J. Mathar, Nov 15 2011),
  Conjecture: (n+1)*a(n) + (n-1)*a(n-1) - n*a(n-2) + (2-n)*a(n-3) = 0,
which fails at n = 3 on the first data terms (4*6 + 2*4 - 3*1 - 1*1 = 28) and was
disproved in that way. The coefficients were misprinted: the powers of the constant 8
of the radicand were lost. The entry now has the line
  D-finite with recurrence (n+1)*a(n) +4*(n-1)*a(n-1) -8*n*a(n-2) +32*(-n+2)*a(n-3)=0.
  - R. J. Mathar, Dec 14 2026
and that recurrence is the statement here. It involves a(n-3) and the offset is 0, so
it is stated for n >= 3. Only the coefficients of the recurrence changed; the
definitions are those of the former edition.

Earlier work. According to the site's review of the former edition, the failure of the old
line and the corrected recurrence were already published in Blanco Gomez's Zenodo paper
(https://zenodo.org/records/23112421, Prop. 6.6, 2026-10-02). The live entry lists the
corrected line as D-finite with recurrence, no longer as a conjecture. The Lean proof of
this edition was written on its own, from the generating function.
-/

namespace OMA.S_oeis_a098660_c2

open PowerSeries

/-- The radicand of the generating function. -/
noncomputable def R : PowerSeries ℚ := 1 - 8 * X ^ 2

/-- The square root of the radicand with constant term 1: (1 + X)^(1/2) evaluated at R - 1. -/
noncomputable def S : PowerSeries ℚ := (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)

/-- A098660: the coefficient of x^n in the generating function of the entry. -/
noncomputable def a (n : ℕ) : ℚ :=
  coeff (n + 1)
    ((-1 + 8 * X ^ 2 + (1 + 4 * X) * S)
      * (4 - 32 * X ^ 2 : PowerSeries ℚ)⁻¹)

/-- The recurrence for A098660 with the corrected coefficients. -/
theorem main : ∀ n : ℕ, 3 ≤ n →
    ((n : ℚ) + 1) * a n + 4 * ((n : ℚ) - 1) * a (n - 1) + (-(8 * (n : ℚ))) * a (n - 2)
      + 32 * (-(n : ℚ) + 2) * a (n - 3) = 0 := by
  sorry

end OMA.S_oeis_a098660_c2
