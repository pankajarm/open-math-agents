-- corrects: oeis-a129454
import Mathlib

/-!
# Valuations of the triple gcd product A129454, with the index of the formula corrected

Source: https://oeis.org/A129454
Credit: corrected version by @pankajarm (former edition by @Iraeeee).

The entry (offset 0, terms 1, 1, 1, 2, 6, 1536, 7680, ...) is
a(n) = Product{i=1..n-1} Product{j=1..n-1} Product{k=1..n-1} gcd(i,j,k), and has the comment:
  Conjecture: Let p be a prime and let ordp(n,p) denote the largest power of p which divides n.
  For example, ordp(48,2)=4 since 48 = 3*(2^4). Then we conjecture that the prime factorization
  of a(n) is given by ordp(a(n),p)=(floor(n/p))^3 + (floor(n/p^2))^3 + (floor(n/p^3))^3 + . . ..
  Compare with the comments in A092287.

What changed. The former edition stated the formula as printed, with floor(n/p^i). That fails
at n = 2, p = 2: a(2) = 1, while floor(2/2)^3 = 1. The product in a(n) runs over 1, ..., n-1, so
the formula that fits is ordp(a(n),p) = Sum_i floor((n-1)/p^i)^3 (for a(5) = 1536 = 2^9 * 3:
8 + 1 = 9 and 1). This edition replaces n by n-1 in the numerator of the formula and changes
nothing else; the definitions are those of the former edition.

Earlier work. According to the site's review entry for the former edition, this corrected
form (stated there as v_p(a(n+1)) = Sum_t floor(n/p^t)^3) is already proved in
thatnealpatel/proofs, which also records the failure of the printed form. The proof filed
with this edition was written independently of it.
-/

namespace OMA.S_oeis_a129454_c2

/-- Each coordinate encodes one of the integers 1,...,n. -/
def tupleGCD {r n : ℕ} (v : Fin r → Fin n) : ℕ :=
  Finset.univ.gcd (fun i => (v i).val+1)

def table (r n : ℕ) : ℕ := ∏ v : Fin r → Fin n, tupleGCD v

/- A129454 at index n is the three-dimensional table on the integers 1,...,n−1.
The corrected formula uses n−1 in its numerator. Terms with i>n vanish, so the displayed finite sum equals the series. -/
theorem main : ∀ n p : ℕ, p.Prime →
    (table 3 (n-1)).factorization p = ∑ i ∈ Finset.Ico 1 (n+1), ((n-1)/p^i)^3 := by
  sorry

end OMA.S_oeis_a129454_c2
