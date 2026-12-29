-- corrects: oeis-a377111
import Mathlib

/-!
# A377111: coefficient of sqrt(3) in (2 + sqrt(2) + sqrt(3))^n

Source: https://oeis.org/A377111
Credit: corrected version by @pankajarm (former edition by @xor2k).

OEIS conjecture (offset 0): every prime divides a(n) for infinitely many n, and if
K(p) = (k(1), k(2), ...) is the maximal subsequence of indices n such that p divides a(n), then
the difference sequence of K(p) is eventually periodic; indeed, K(p) is purely periodic for the
first 7 primes, with respective period lengths 6, 8, 7, 28, 16, 14, 50:
p = 2: (3,3,1,2,2,1); p = 3: (6,1,1,3,1,4,2,6); p = 5: (32,21,20,10,20,9,8);
p = 7, 11, 13, 17: blocks of lengths 28, 16, 14, 50.

Conventions:
* The ordered basis is 1, sqrt 2, sqrt 3, sqrt 6; multiplication by 2 + sqrt 2 + sqrt 3 in this
  basis gives the four-coordinate recurrence, starting from the power 1 at n = 0. `a n` is the
  third coordinate (the coefficient of sqrt 3); the indices start at 0 as in the entry.
* K(p) is an increasing enumeration `k` of all hit indices (including n = 0, where a(0) = 0),
  so infinitude of hits is encoded by `k` being defined on all of ℕ. The gap sequence uses
  consecutive hits.

What changed. The former edition conjoined the general claim with the seven printed gap
blocks, read as exact least periods for the primes they are printed with. The printed blocks
do not fit those primes: a(n) is even exactly when n is even, so the gaps for p = 2 are all
2, against the printed (3,3,1,2,2,1). The blocks are numerical data that came out wrong in the
entry, not part of the general conjecture. This edition states the general claim only, word
for word as in the former edition (the enumeration `k` of the indices, its infinitude and
the eventual period of its gaps), and leaves the seven blocks out; the list `displayed` and
the helper `purePeriod`, which only the blocks used, are dropped with them. The other
definitions are those of the former edition.
-/

namespace OMA.S_oeis_a377111_c2

/-- Coordinates of `(2 + √2 + √3)^n` in the basis `1, √2, √3, √6`. -/
def coords : ℕ → ℕ × ℕ × ℕ × ℕ
  | 0 => (1, 0, 0, 0)
  | n+1 =>
    let (a, b, c, d) := coords n
    (2*a + 2*b + 3*c, a + 2*b + 3*d, a + 2*c + 2*d, b + c + 2*d)

/-- A377111: the coefficient of `√3`. -/
def a (n : ℕ) : ℕ := (coords n).2.2.1

def gap (k : ℕ → ℕ) (j : ℕ) : ℕ := k (j+1) - k j

/-- Kimberling's general claim: every prime divides infinitely many terms, and the gaps
between consecutive such indices are eventually periodic. -/
theorem main : ∀ p : ℕ, Nat.Prime p → ∃ k : ℕ → ℕ,
    StrictMono k ∧ (∀ n : ℕ, p ∣ a n ↔ ∃ j : ℕ, k j = n) ∧
    (∃ N d : ℕ, 0 < d ∧ ∀ j : ℕ, N ≤ j → gap k (j+d) = gap k j) := by
  sorry

end OMA.S_oeis_a377111_c2
