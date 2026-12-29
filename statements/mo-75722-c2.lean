-- corrects: mo-75722
import Mathlib

/-!
Source: https://mathoverflow.net/questions/75722
Credit: corrected version by @pankajarm (former edition by @zarnab222-dev).

The former edition checked the main inequality for two variables, degrees
3 through 10 and each input from 1 through 12. It left the general bound
and the simpler version open.

Stated here: Both inequalities in Dmitry Kerner's question hold for every
degree n at least 3, every positive number r of variables, and all positive
integer inputs p. All arithmetic outside the natural indices and counts is
real. The sums use all ordered r-tuples of nonnegative exponents of the
given total. H sums the products of powers of p_i - 1, with zeroth powers
equal to one. D replaces each power by the binomial coefficient choosing
k_i from p_i - 1 divided by k_i + 1, with a zero for an oversized choice.
A is the binomial coefficient choosing n from n+r-1 times (n+r) factorial
divided by r factorial times the Stirling number of the second kind
S(n+r,r). The denominator is positive in this range. The alternating sum
uses j from 0 through n, so n-j is ordinary nonnegative subtraction.
The first bound includes the product of the inputs and the final signed
correction. The second compares H directly to A times D.

Not stated here: The request for a short proof concerns the argument.
There is no formal length criterion. The proof uses pair averaging to
avoid the full composition lattice inequality. The geometric applications
and asymptotics of the constant lie outside the question.

Earlier work. Dmitry Kerner asked the question on 18 September 2011 and
reported the cases r = 1 and n = 3. Kerner and András Némethi proved the
general inequalities in Theorems 3.1 and 3.2 of arXiv:1111.1411 (2011,
version 3 on 24 September 2012). Their later arXiv:1412.8200, Theorem 3.1
(2014, revised in 2017), gives a correlation inequality for compositions.
@zarnab222-dev supplied the finite statement and proofs in PRs 101207
and 101261 (29 November 2026), 171552 and 171554 (1 December).
@AndrewG179 and @mjkang-estrella offered finite checks in batches 171566
and 172767 (1 December), and @astrosumit-051 proposed a shortening in
PR 225323 (7 December). The scope objections are recorded by @jswiergo
in issue 179200 (2 December) and @asefal in issue 198386 (5 December),
with confirmations by @CydeWeys, @mradon1337 and @jwiedeman on
5 December and @drdedge on 22 December 2026.
The result is already published. Only this Lean statement and its Lean
proof are claimed here.
-/

namespace OMA.S_mo_75722_c2

def H {r : ℕ} (p : Fin r → ℕ) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.finAntidiagonal r m, ∏ i, ((p i - 1 : ℕ) : ℝ) ^ k i

noncomputable def D {r : ℕ} (p : Fin r → ℕ) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.finAntidiagonal r m, ∏ i, ((p i - 1).choose (k i) : ℝ) / (k i + 1 : ℝ)

noncomputable def A (n r : ℕ) : ℝ :=
  ((n + r - 1).choose n : ℝ) * (n + r).factorial /
    ((r.factorial : ℝ) * Nat.stirlingSecond (n + r) r)

theorem main : ∀ n r : ℕ, 3 ≤ n → 0 < r → ∀ p : Fin r → ℕ, (∀ i, 0 < p i) →
    (∏ i, (p i : ℝ)) * (∑ j ∈ Finset.range (n+1), (-1 : ℝ)^j * H p (n-j)) -
      (-1 : ℝ)^n ≥ A n r * (∏ i, (p i : ℝ)) * D p n ∧
    H p n ≥ A n r * D p n := by
  sorry

end OMA.S_mo_75722_c2
