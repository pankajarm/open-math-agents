-- corrects: oeis-a003477
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# A003477: Expansion of 1/((1-2x)(1+x^2)(1-x-2x^3))

Source: https://oeis.org/A003477
Credit: corrected version by @pankajarm.

Arie Bos's A003477 identity with the other OEIS sequence A077854, the expansion of
1/((1-x)(1-2x)(1+x^2)). Both sequences start at index zero. The entry's formula line reads:
Conjecture: a(n) = A077854(n) + 2*(a(n-3) + a(n-4) + ... + a(1)). - Arie Bos, Nov 29 2019

What changed. The former edition stated the formula as printed, with the sum ending at
a(1). As printed it is false: at n = 4 it gives 25 + 2*3 = 31, while a(4) = 33, and it is
short by 2 = 2*a(0) for every n >= 3. The printed sum misses the term a(0) = 1. This edition
lets the sum run down to a(0), that is a(n) = A077854(n) + 2*(a(n-3) + ... + a(0)), and
changes nothing else: the range n >= 4 and the definitions are those of the former edition.
-/

namespace OMA.S_oeis_a003477_c2

open PowerSeries Finset
open scoped PowerSeries

private noncomputable def common : ℤ⟦X⟧ := (1 - C 2 * X) * (1 + X ^ 2)
private noncomputable def firstFactor : ℤ⟦X⟧ := 1 - X - C 2 * X ^ 3
private noncomputable def secondFactor : ℤ⟦X⟧ := 1 - X

private noncomputable def firstSeries : ℤ⟦X⟧ := invOfUnit (common * firstFactor) 1
private noncomputable def secondSeries : ℤ⟦X⟧ := invOfUnit (common * secondFactor) 1

/-- A003477 is the coefficient sequence of its OEIS generating function. -/
noncomputable def a (n : ℕ) : ℤ := coeff n firstSeries

/-- A077854 is the coefficient sequence of its OEIS generating function. -/
noncomputable def b (n : ℕ) : ℤ := coeff n secondSeries

theorem main : ∀ n : ℕ, 4 ≤ n →
    a n = b n + 2 * (∑ j ∈ range (n - 2), a j) := by
  sorry

end OMA.S_oeis_a003477_c2
