-- corrects: oeis-a188572
import Mathlib

/-!
# A188572: Coefficient of sqrt(3) in (1 + sqrt(2) + sqrt(3))^n

Source: https://oeis.org/A188572
Credit: corrected version by @pankajarm.

Conjecture (Clark Kimberling, Oct 23 2024), as printed in the entry:
every prime divides a(n) for infinitely many n, and if K(p) = (k(1), k(2),...) is the maximal
subsequence of indices n such that p divides a(n), then the difference sequence of K(p) is
eventually periodic.

What changed. The former edition stated only the first of the two claims (every prime `p`
divides `a(n)` for infinitely many `n`) and left out the second. This edition states both.
The second claim is written as in the companion statement oeis-a188573: once K(p) is infinite,
its difference sequence is eventually periodic exactly when the indicator of K(p) is eventually
periodic, so the added clause says that there are N and T > 0 with p ∣ a(n + T) ↔ p ∣ a(n) for
all n ≥ N. The first claim and the definitions are those of the former edition. The periods
that the entry lists for the first six primes are data and are not part of the general claim.

Earlier work. The companion entry oeis-a188573 (coefficient of sqrt(6)) states both claims and
has a proof on the site. The proof filed with this edition was written independently of it.

Conventions:
- Offset: `0`, with `a 0 = 0`, `a 1 = 1`, `a 2 = 2`, `a 3 = 12`, `a 4 = 40`, ...
- We represent elements of `ℤ[√2, √3]` computably in the basis `(1, √2, √3, √6)` as tuples
  `(c1, c2, c3, c6) : ℤ × ℤ × ℤ × ℤ`.
-/

namespace OMA.S_oeis_a188572_c2

/-- Multiplication by `1 + √2 + √3` in the basis `(1, √2, √3, √6)` of `ℤ[√2, √3]`. -/
def quadStep (v : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  let (c1, c2, c3, c6) := v
  (c1 + 2 * c2 + 3 * c3, c1 + c2 + 3 * c6, c1 + c3 + 2 * c6, c2 + c3 + c6)

/-- Coordinates of `(1 + √2 + √3)^n` in the basis `(1, √2, √3, √6)`. -/
def quadPow : ℕ → ℤ × ℤ × ℤ × ℤ
  | 0 => (1, 0, 0, 0)
  | n + 1 => quadStep (quadPow n)

/-- The sequence A188572: coefficient of `√3` in `(1 + √2 + √3)^n`. -/
def a (n : ℕ) : ℤ := (quadPow n).2.2.1

/-- Conjecture (Clark Kimberling): every prime divides `a n` for infinitely many `n`, and the
set of such `n` is eventually periodic. -/
theorem main :
    ∀ p : ℕ, Nat.Prime p → (∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ (p : ℤ) ∣ a n) ∧
      ∃ N T : ℕ, 0 < T ∧ ∀ n : ℕ, N ≤ n → ((p : ℤ) ∣ a (n + T) ↔ (p : ℤ) ∣ a n) := by
  sorry

end OMA.S_oeis_a188572_c2
