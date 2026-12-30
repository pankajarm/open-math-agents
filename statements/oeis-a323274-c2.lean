-- corrects: oeis-a323274
import Mathlib

/-!
# A323274: Kimberling's bounds for the ratios of consecutive terms

Source: https://oeis.org/A323274
Credit: corrected version by @pankajarm (former edition by @ivillar).

**The entry.** a(n) = ceiling(1/(e - 1/0! - 1/1! - ... - 1/n!)), offset 0, data 1, 2, 5, 20, 101,
620, 4420, 35894, ... Clark Kimberling (Jan 11 2019) writes in a comment: let b(n) = a(n)/a(n+1);
conjectures: if n > 3, then n+1 < b(n) < n+2 and 0 < b(n+1)-b(n) < 1.

**The misprint.** The terms increase, so a(n)/a(n+1) is at most 1 and the bounds cannot refer to
it. They refer to the ratio of a term to the one before it; the entry does not fix the index, as
the problem text of the site says too.

**What is stated.** With r(n) = a(n+1)/a(n), indexed by the offset of the entry:
1. n+2 < r(n) < n+3 for all n ≥ 3;
2. 0 < r(n+1) - r(n) < 1 for all n ≥ 4;
3. r(4) - r(3) > 1, so n ≥ 4 cannot be replaced by n ≥ 3 in 2 (r(3) = 101/20, r(4) = 620/101).

**What this says about the conjectures.** If b(n) = a(n)/a(n-1) = r(n-1), the first conjecture is
true for every n > 3, exactly as printed, and the second is true for every n > 4 and false at
n = 4 only. If b(n) = a(n+1)/a(n) = r(n), the second conjecture is true for every n > 3, exactly
as printed, and the bounds in the first have to read n+2 and n+3.

**What changed.** The former edition states the comment literally, with b(n) = a(n)/a(n+1), and
its merged disproof uses that this ratio is at most 1. Its docstring already notes the values
620/101 > 6 and 620/101 - 101/20 > 1. The definition of a(n) is unchanged.

**Earlier work.** Hirofumi Nakano's repository github.com/nakanoh/oeis-lean4-disproofs (created on
GitHub 2026-12-24, last pushed 2026-12-25; file A323274_Disproof.lean) proves in Lean, from exact
rational bounds on the remainder e - (1/0! + ... + 1/n!), that a(4) = 101 and a(5) = 620, and so
that the first conjecture fails at n = 4 both as printed (101/620 < 5) and with the ratio read as
a(n+1)/a(n) (620/101 > 6). That covers the case n = 4 only. This edition claims only the statement
and proof of items 1 to 3 for all n; the values a(4), a(5) and the failure at n = 4 are in his file.
-/

namespace OMA.S_oeis_a323274_c2

/-- A323274(n) = ceiling(1/(e - 1/0! - 1/1! - ... - 1/n!)). -/
noncomputable def a (n : ℕ) : ℤ :=
  ⌈1 / (Real.exp 1 - ∑ k ∈ Finset.range (n + 1), 1 / (k.factorial : ℝ))⌉

/-- The ratio of a term to the one before it: r(n) = a(n+1)/a(n). -/
noncomputable def r (n : ℕ) : ℝ := (a (n + 1) : ℝ) / (a n : ℝ)

theorem main :
    (∀ n : ℕ, 3 ≤ n → (n : ℝ) + 2 < r n ∧ r n < (n : ℝ) + 3) ∧
    (∀ n : ℕ, 4 ≤ n → 0 < r (n + 1) - r n ∧ r (n + 1) - r n < 1) ∧
    1 < r 4 - r 3 := by
  sorry

end OMA.S_oeis_a323274_c2
