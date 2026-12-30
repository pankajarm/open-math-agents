-- corrects: oeis-a077026
import Mathlib

/-!
# A077026: a(n) = Sum_{k=1..n} floor(n/k + 1)-floor(n/k + 1/2); Irwin's formula with the missing k = n term restored

Source: https://oeis.org/A077026 (conjecture by Benedict W. J. Irwin, Sep 22 2016)
Credit: @pankajarm

Entry (offset 1): a(n) = Sum_{k=1..n} floor(n/k + 1)-floor(n/k + 1/2).
Formula section:
Conjecture: Let f(a,b)=1, if (a+b) mod |a-b| != (a mod |a-b|)+(b mod |a-b|), and 0 otherwise.
a(n) = Sum_{k=1..n-1} 1-f(n,k). - Benedict W. J. Irwin, Sep 22 2016

What changed. The former edition stated the formula exactly as written. As written it is off by
one for every n: the k = n term of a(n) is floor(2) - floor(3/2) = 1, while the conjectured sum
stops at k = n-1, where f is last defined with a nonzero modulus; the former edition was refuted
at n = 1 (a(1) = 1 against the empty sum 0). This edition adds that term back:
  a(n) = 1 + Sum_{k=1..n-1} (1 - f(n,k)) for every n >= 1.
The definitions of a and f are those of the former edition; nothing else differs.

Earlier work. The same corrected identity, a(n) = 1 + Sum_{k=1..n-1} (1 - f(n,k)) for every n >= 1,
was published with a written proof (summand-by-summand comparison after k = n - d) by kolinhuang0427 on
2026-11-27 (github.com/kolinhuang0427/open-math-results, commit 5697c5af6a42,
targets/oeis-A077026/COUNTEREXAMPLE.md). The correction is theirs; only the Lean proof is ours.

Conventions: offset 1 as in OEIS, so `n ≥ 1`. The summand of `a(n)` is
`floor(n/k + 1) - floor(n/k + 1/2)` with `n/k` real division and `Int.floor`, summed over
`k = 1..n` in `ℤ`. `f` takes integer arguments, `|a-b|` is the integer absolute value and
`mod` is `Int.emod`, which for a positive modulus is the usual nonnegative remainder; in the
statement `|n-k| = n-k > 0` for `1 ≤ k ≤ n-1`. For `n = 1` the sum `Sum_{k=1..n-1}` is
empty (`Finset.Icc 1 0`).
-/

namespace OMA.S_oeis_a077026_c2

/-- `a(n) = Sum_{k=1..n} (floor(n/k + 1) - floor(n/k + 1/2))`. -/
noncomputable def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc 1 n, (⌊(n : ℝ) / k + 1⌋ - ⌊(n : ℝ) / k + 1 / 2⌋)

/-- `f(a,b) = 1` if `(a+b) mod |a-b| ≠ (a mod |a-b|) + (b mod |a-b|)`, and `0` otherwise. -/
def f (x y : ℤ) : ℤ :=
  if (x + y) % |x - y| ≠ x % |x - y| + y % |x - y| then 1 else 0

/-- For every `n ≥ 1`, `a(n) = 1 + Sum_{k=1..n-1} (1 - f(n,k))`. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n → a n = 1 + ∑ k ∈ Finset.Icc 1 (n - 1), (1 - f (n : ℤ) (k : ℤ)) := by
  sorry

end OMA.S_oeis_a077026_c2
