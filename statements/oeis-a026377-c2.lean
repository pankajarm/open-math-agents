-- corrects: oeis-a026377
import Mathlib

/-!
# A026377: a(n) = number of integer strings s(0),...,s(n) counted by array T in A026374 that have s(n)=4; also a(n) = T(2n,n-2).

Source: https://oeis.org/A026377
Credit: corrected version by @pankajarm (former edition by @vivanpoddar).

The sequence (offset 2) begins 1, 9, 58, 330, 1770, 9198, 46928, 236736, ...
It is defined as in the name of the entry, a(n) = T(2n,n-2), where T is the triangular array of
A026374: T(n,0) = T(n,n) = 1 for all n >= 0, T(n,k) = T(n-1,k-1) + T(n-1,k) for odd n and
1 <= k <= n-1, T(n,k) = T(n-1,k-1) + T(n-1,k) + T(n-2,k-1) for even n and 1 <= k <= n-1.

The entry (read on 2026-12-29) has the formula line
Conjecture: n*(n+4)*a(n) - 3*(n+2)*(2*n+3)*a(n-1) + 5*(n+2)*(n+1)*a(n-2) = 0.
 - R. J. Mathar, Nov 24 2012

What changed. The former edition kept the printed form with the entry's offset 2, and that form
fails at once: at n = 4 the left side is 4*8*58 - 3*6*11*9 + 5*6*5*1 = 224. The printed
coefficients fit the terms indexed from 0, that is, the relation
n*(n+4)*b(n) - 3*(n+2)*(2*n+3)*b(n-1) + 5*(n+2)*(n+1)*b(n-2) = 0 for b(n) = a(n+2), as the
former edition's own remark says. This edition states that relation for the entry's offset:
replacing n by n-2 in the coefficients gives
(n-2)*(n+2)*a(n) - 3*n*(2*n-1)*a(n-1) + 5*n*(n-1)*a(n-2) = 0 for all n >= 4,
which covers every index where the three terms are terms of the sequence. The definitions of T
and a are the former edition's, unchanged.
-/

namespace OMA.S_oeis_a026377_c2

/-- The triangular array of A026374 (0 outside the triangle). -/
def T : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | 1, k => if k ≤ 1 then 1 else 0
  | (n + 2), k =>
    if k = 0 ∨ k = n + 2 then 1
    else if n + 2 < k then 0
    else if n % 2 = 1 then T (n + 1) (k - 1) + T (n + 1) k
    else T (n + 1) (k - 1) + T (n + 1) k + T n (k - 1)

/-- A026377: a(n) = T(2n, n-2). -/
def a (n : ℕ) : ℕ := T (2 * n) (n - 2)

/-- Mathar's recurrence for A026377 with the terms indexed from 0, written for the entry's
offset 2. -/
theorem main : ∀ n : ℕ, 4 ≤ n →
    ((n : ℤ) - 2) * (n + 2) * a n - 3 * (n : ℤ) * (2 * n - 1) * a (n - 1)
      + 5 * (n : ℤ) * (n - 1) * a (n - 2) = 0 := by
  sorry

end OMA.S_oeis_a026377_c2
