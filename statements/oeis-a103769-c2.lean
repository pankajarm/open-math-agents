-- corrects: oeis-a103769
import Mathlib

/-!
# A103769: Trinomial transform of central binomial coefficients A001405.

Source: https://oeis.org/A103769
Credit: @pankajarm (former edition by @vivanpoddar).

A103769 (offset 0) begins 1, 4, 21, 123, 757, 4788, 30817, 200784, 1320093, ...
As in the former edition, the sequence is defined by the explicit double sum of the entry,
a(n) = sum_{k=0..n} sum_{j=0..n} C(n,j)*C(j,k)*C(j+k,floor((j+k)/2)).
The definition `a` below is the former edition's, unchanged.

The entry (read on 2026-12-29) has the formula line
Conjecture: n*(2n+1)*a(n) +2(-61n^2+57n-20)*a(n-1) +3*(205n^2-523*n+346) * a(n-2)
-72*(n-2)*(16n-33)*a(n-3) +567*(n-2)*(n-3)*a(n-4)=0. - R. J. Mathar, Dec 14 2011

What changed. The former edition kept the printed coefficients, and with them the relation fails:
at n = 4 the left side is 27252 - 188928 + 96642 - 17856 + 1134 = -81756 on the data
1, 4, 21, 123, 757 (the former edition is a disproof at n = 4). The printed leading coefficient
n*(2n+1) is short by a factor 4: the data satisfy the relation with 4*n*(2n+1) in its place, as
the former edition's own remark says (at n = 4: 109008 - 188928 + 96642 - 17856 + 1134 = 0).
This edition states the relation with that one coefficient corrected, 4*n*(2n+1)*a(n) in place
of n*(2n+1)*a(n), for all n >= 4 (the relation involves a(n-4) and the offset is 0). The other
four coefficients and the range are the former edition's.

The corrected form also fits the g.f. line of the entry (Mark van Hoeij, Nov 16 2011), whose
singularities are x = 0, 4/3, 1/3 and 1/7: the leading terms of the five coefficients give
567 x^4 - 1152 x^3 + 615 x^2 - 122 x + 8 = (3x-4)*(3x-1)*(7x-1)*(9x-2) with the corrected 8,
while with the printed 2 in place of 8 that quartic has no rational root. No proof of the
conjecture is recorded in the entry.

Earlier work. The same corrected recurrence, with leading coefficient 4*n*(2n+1), is in the public
repository github.com/falker47/oeis-recurrences (MIT; pushed once, 2026-12-24 08:45 UTC), listed in
its congetture_errate.csv and proved in Lean in lean/Prove/A103769_319_corretta.lean for the
coefficients of a power series assumed to satisfy the algebraic equations of the closed g.f.
(van Hoeij's form). The correction is not ours. What this edition adds is the recurrence for the
entry's double sum itself, with no generating function assumed.
-/

namespace OMA.S_oeis_a103769_c2

/-- A103769, by the double sum of the entry. -/
def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
    n.choose j * j.choose k * (j + k).choose ((j + k) / 2)

/-- Mathar's recurrence for A103769 with the leading coefficient corrected to 4*n*(2n+1),
for all n ≥ 4. -/
theorem main : ∀ n : ℕ, 4 ≤ n →
    4 * (n : ℤ) * (2 * n + 1) * a n + 2 * (-61 * (n : ℤ) ^ 2 + 57 * n - 20) * a (n - 1)
      + 3 * (205 * (n : ℤ) ^ 2 - 523 * n + 346) * a (n - 2)
      - 72 * ((n : ℤ) - 2) * (16 * n - 33) * a (n - 3)
      + 567 * ((n : ℤ) - 2) * ((n : ℤ) - 3) * a (n - 4) = 0 := by
  sorry

end OMA.S_oeis_a103769_c2
