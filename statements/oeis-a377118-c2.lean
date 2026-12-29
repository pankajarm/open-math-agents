-- corrects: oeis-a377118
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Basic

/-!
# Prime divisibility in OEIS A377118

Clark Kimberling, October 2024. Source: https://oeis.org/A377118
Credit: corrected version by @pankajarm (former edition by @thomasfredrickson).

a(n) is the coefficient of 2^(1/3) in the expansion of (2^(1/3) + 2^(2/3))^n. The OEIS
offset is zero. The entry's comment reads: Conjecture: every prime divides a(n) for
infinitely many n, and if K(p) = (k(1), k(2),...) is the maximal subsequence of indices n
such that p divides a(n), then the difference sequence of K(p) is eventually periodic;
indeed, K(p) is purely periodic for the first 6 primes, with respective period lengths
1,5,4,17,1,13 and these periods: p = 2: (1); p = 3: (9, 4, 1, 2, 8); p = 5: (7, 6, 5, 22);
p = 7: a block of length 17; p = 11: (30); p = 13: a block of length 13.

What changed. The former edition conjoined the general claim with the six printed gap
blocks, read as exact least periods for the primes they are printed with. The printed
blocks do not fit those primes: the terms are 0, 1, 2, 6, 18, 48, 144, ... and every term
from a(3) on is divisible by 6, so for p = 3 the indices are 0, 3, 4, 5, ... and the gaps
are 3, 1, 1, 1, ..., against the printed (9, 4, 1, 2, 8); for p = 2 the gaps are
2, 1, 1, 1, ..., which is not purely periodic. The blocks are numerical data that came out
wrong in the entry, not part of the general conjecture. This edition states the general
claim only, word for word as in the former edition (`generalClaim`), and leaves the six
blocks out; the list `displayed` and the helper `purePeriod`, which only the blocks used,
are dropped with them. The other definitions are those of the former edition.
-/

namespace OMA.S_oeis_a377118_c2

/-- The coefficients of 1, t, t² in (t + t²)^n, using t³ = 2. -/
def coefficients : ℕ → ℕ × ℕ × ℕ
  | 0 => (1, 0, 0)
  | n + 1 =>
    let (u, v, w) := coefficients n
    (2 * v + 2 * w, u + 2 * w, u + v)

def a (n : ℕ) : ℕ := (coefficients n).2.1

/-- Distance from the j-th to the next index at which p divides the term. -/
noncomputable def gap (p j : ℕ) : ℕ :=
  Nat.nth (fun n => p ∣ a n) (j + 1) - Nat.nth (fun n => p ∣ a n) j

def generalClaim (p : ℕ) : Prop :=
    {n : ℕ | p ∣ a n}.Infinite ∧
      ∃ d > 0, ∃ N : ℕ, ∀ j ≥ N, gap p (j + d) = gap p j

/-- Kimberling's general claim: every prime divides infinitely many terms, and the gaps
between consecutive such indices are eventually periodic. -/
theorem main : ∀ p : ℕ, p.Prime → generalClaim p := by
  sorry

end OMA.S_oeis_a377118_c2
