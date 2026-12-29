-- corrects: oeis-a052130
import Mathlib

/-!
# OEIS A052130: when is `m` 'sufficiently large'? (corrected edition)

Source: https://oeis.org/A052130
Credit: corrected version by @pankajarm (former edition by @Dugongue).

Let `N(m, n)` be the number of integers in `[1, 2^m]` with exactly `m - n` prime factors (with
multiplicity); for fixed `n` it is constant for `m` sufficiently large, and A052130 lists the
limits. The entry's comment (David A. Corneth, Apr 09 2015) reads:
  m is sufficiently large precisely when 2^m > 3^(m-n), i.e., when
  m >= floor(n*log(3)/log(1.5)) = A117630(n+1) = A126281(n) for n > 1. (Robert G. Wilson v asks
  if this conjecture holds in a comment to A126281.)

What changed. The two conditions in the comment are not the same. The printed inequality
`2^m > 3^(m-n)` points the wrong way: it holds for the small `m` and fails for the large ones
(for `n = 2` it holds at `m = 2, 3, 4, 5` and fails from `m = 6` on, while `N(m, 2)` takes the
values 1, 2, 5, 6, 7, 7, 7, ... for `m = 2, 3, 4, ...`, so it is constant exactly from `m = 5`
on). The former edition stated the printed inequality. This edition states the threshold that
the comment gives after 'i.e.', `m >= floor(n*log(3)/log(1.5))`, which is 5 for `n = 2`. The
definition of `N`, the range `n ≥ 2`, `m ≥ n` and the meaning of 'sufficiently large' are those
of the former edition, unchanged. The identification of the threshold with the terms of A117630
and A126281 is not part of the statement.

Conventions:
* '`m` is sufficiently large' means `N(m', n) = N(m, n)` for every `m' ≥ m`. `m ≥ n` (so that
  `m - n` is a genuine count), `n ≥ 2`.
* The floor is the natural-number floor of the real number `n * log 3 / log (3/2)`.
-/

namespace OMA.S_oeis_a052130_c2

/-- `N(m, n) = #{k ∈ [1, 2^m] | Ω(k) = m - n}`. -/
def N (m n : ℕ) : ℕ :=
  ((Finset.Icc 1 (2 ^ m)).filter fun k => ArithmeticFunction.cardFactors k = m - n).card

/-- For `n ≥ 2` and `m ≥ n`: `N(·, n)` is constant from `m` on iff
`m ≥ floor(n * log 3 / log (3/2))`. -/
theorem main : ∀ n m : ℕ, 2 ≤ n → n ≤ m →
    ((∀ m' : ℕ, m ≤ m' → N m' n = N m n) ↔
      ⌊(n : ℝ) * Real.log 3 / Real.log (3 / 2)⌋₊ ≤ m) := by
  sorry

end OMA.S_oeis_a052130_c2
