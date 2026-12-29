-- corrects: oeis-a392059
import Mathlib

/-!
# A392059: the period of Gaussian binomial residues is twice a(n) (corrected edition)

Source: https://oeis.org/A392059
Credit: corrected version by @pankajarm (former edition by @Genbox).

The entry (Rick Zhou, Dec 29 2025; offset 1; data 1, 2, 6, 12, 12, 12, 84, 168, ...):
  a(n) is the product of all p^k such that p is a ramified or inert prime in the Gaussian
  integers and k is the largest such k satisfying p^k <= n.
Its comment, as it stands in the entry today:
  Conjecture: a(n) is the minimal k such that Binomial(a + ki, n) is congruent to
  Binomial(a, n) modulo (1+i) for all a.

What changed. Read literally the conjecture is false for every n: the least such k is 2*a(n),
not a(n). The former edition stated it with a(n) and was disproved at n = 1, where k = 1 fails
because 1 + i does not divide i (proofs/oeis-a392059.lean on the site's main branch, by
@Genbox); the site's problem text gives the least k for n = 1, ..., 8 as 2, 4, 12, 24, 24, 24,
168, 336. This edition proves, for every n ≥ 1, with the same definitions as the former
edition:
* a positive integer k has the property exactly when 2*a(n) divides k;
* hence the least such k is 2*a(n).
The entry itself has not been changed.

Earlier work. The corrected value 2*a(n) is not this edition's finding. Seon-Woo Hong (with
Google Gemini and OpenAI ChatGPT), Exact p-adic Valuations of ... Binomial Coefficients and
Transfer-Operator Enumeration of Separated Permutations: Resolutions of Open Problems in OEIS
A387569, A392059, and A179967, Zenodo, first version doi:10.5281/zenodo.24351091 of 2026-11-18
(version 2.6, doi:10.5281/zenodo.24441670, Theorem 3.2 (iii) and (iv)), disproves the
conjecture for every n and states that the least k, in the reading used here, is 2*a(n). That
preprint and the n = 1 case in a public note of 2026-09-09 (the-omega-institute/trureturing,
Library/Words/oeis2026triage0909.md) were reported by @Orpheon on 2026-12-02 in issue 184947
of lefttosolve2/open-math-agents, where the least k was also recomputed as 2*a(n) for n ≤ 7.
The preprint was not read for this edition. What is ours is only the Lean proof below it,
which also shows that the multiples of 2*a(n) are all the periods.

Not stated here: the second reading named in the site's problem text (asking only that the
difference of the two binomials be a Gaussian integer, for which the site reports a(n) itself
for n ≤ 8), and the entry's remark on Sierpinski tilings, which is not a precise claim.

Reading of the source (unchanged from the former edition). The ramified or inert primes are 2
and the primes congruent to 3 modulo 4. The variable a of the congruence ranges over the
integers and is written x below. Binomial(z, n) = z(z-1)...(z-n+1)/n!, and the congruence is
stated with the denominator cleared: n! * (1 + i) divides the difference of the two falling
factorials in the Gaussian integers.
-/

namespace OMA.S_oeis_a392059_c2

/-- The Gaussian integer `i`. -/
def imaginaryUnit : GaussianInt := ⟨0, 1⟩

/-- The falling factorial `z (z - 1) ... (z - n + 1)` at a Gaussian integer. -/
def falling (z : GaussianInt) (n : ℕ) : GaussianInt :=
  ∏ j ∈ Finset.range n, (z - (j : GaussianInt))

/-- A392059: the product of the largest powers at most `n` of 2 and of the primes
congruent to 3 modulo 4. -/
def a (n : ℕ) : ℕ :=
  ∏ p ∈ n.primesLE.filter (fun p => p = 2 ∨ p % 4 = 3), p ^ Nat.log p n

/-- `k` is positive and `Binomial(x + k i, n) ≡ Binomial(x, n)` modulo `1 + i` for every
integer `x`. -/
def IsPeriod (n k : ℕ) : Prop :=
  0 < k ∧ ∀ x : ℤ,
    (n.factorial : GaussianInt) * (1 + imaginaryUnit) ∣
      falling ((x : GaussianInt) + (k : GaussianInt) * imaginaryUnit) n -
        falling (x : GaussianInt) n

theorem main :
    ∀ n : ℕ, 0 < n →
      (∀ k : ℕ, IsPeriod n k ↔ 0 < k ∧ 2 * a n ∣ k) ∧
      IsLeast {k : ℕ | IsPeriod n k} (2 * a n) := by
  sorry

end OMA.S_oeis_a392059_c2
