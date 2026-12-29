-- corrects: oeis-a089655
import Mathlib

/-!
# A089655: the least multiplier that makes (n^(2k) - 1) B(2k) an integer for every k

Source: https://oeis.org/A089655
Credit: corrected version by @pankajarm (former edition by @Dugongue).

**The entry.** Benoit Cloitre (Jan 03 2004): for n ≥ 2, A(n) is the least rational value > 1 such
that A(n)*(n^(2k)-1)*B(2k) is an integer for k = 1 up to 200, B(2k) the Bernoulli numbers; a(n) is
the denominator of A(n), and it appears that the numerators are A007947(n), the product rad(n) of
the primes dividing n. Conjecture: A(n)*(n^(2k)-1)*B(2k) is an integer for all k > 0. Formula line
(Oct 26 2004): a(n) = (n^2-1)/rad(n^2-1).

**Two slips.** The words > 1 contradict the data of the entry: the terms belong to the least
positive rational. For n = 7 that is 7/8, numerator rad(7) and denominator a(7) = 8, whereas the
least one above 1 is 7/4. And the bound 200 for k stands for a computation; with it the conjecture
is false for some n beyond the listed terms, as the merged disproof by @npnelson shows at n = 419.

**What is stated.** For every n ≥ 2, with A(n) = rad(n) rad(n^2-1)/(n^2-1):
1. a rational r makes r (n^(2k)-1) B(2k) an integer for all k ≥ 1 if and only if r is an integer
   multiple of A(n); so A(n) is the least positive one, and the conjecture holds for it;
2. A(n) has numerator rad(n) and denominator (n^2-1)/rad(n^2-1), the two observations of the entry;
3. there is a least positive rational q that works for k = 1 up to 200, as in the entry, and q
   works for all k ≥ 1 if and only if no prime above 401 divides n (n^2-1). This decides the
   conjecture with the bound 200 for every n.

**What changed.** The former edition states the comment literally, with > 1 and the bound 200, and
is refuted by a merged proof at n = 419 (a prime above 401). The predicate `isIntTerm` is the one
of the former edition.

**Earlier work.** The disproof of the former edition at n = 419 is by @npnelson (November 2026) and
was shortened by @artnoage. It uses the theorem of von Staudt and Clausen; the same theorem, which
Mathlib has, is the chief tool here.
-/

namespace OMA.S_oeis_a089655_c2

/-- Predicate that q * (n^(2k) - 1) * B_{2k} is an integer. -/
def isIntTerm (n k : ℕ) (q : ℚ) : Prop :=
  ∃ z : ℤ, q * ((n : ℚ) ^ (2 * k) - 1) * bernoulli (2 * k) = (z : ℚ)

/-- The product of the primes dividing m (A007947). -/
def rad (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

/-- The least positive multiplier: rad(n) rad(n^2-1)/(n^2-1). -/
def A (n : ℕ) : ℚ := (rad n : ℚ) * (rad (n ^ 2 - 1) : ℚ) / ((n : ℚ) ^ 2 - 1)

theorem main : ∀ n : ℕ, 2 ≤ n →
    (∀ r : ℚ, (∀ k : ℕ, 1 ≤ k → isIntTerm n k r) ↔ ∃ z : ℤ, r = z * A n) ∧
    ((A n).num = rad n ∧ (A n).den = (n ^ 2 - 1) / rad (n ^ 2 - 1)) ∧
    (∃ q : ℚ, IsLeast {r : ℚ | 0 < r ∧ ∀ k ∈ Finset.Icc 1 200, isIntTerm n k r} q ∧
      ((∀ k : ℕ, 1 ≤ k → isIntTerm n k q) ↔
        ∀ p : ℕ, p.Prime → p ∣ n * (n ^ 2 - 1) → p ≤ 401)) := by
  sorry

end OMA.S_oeis_a089655_c2
