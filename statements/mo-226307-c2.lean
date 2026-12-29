-- corrects: mo-226307
import Mathlib

/-!
# $(n+1)!_\mathbb{P}$ and the Euler-Mascheroni constant

Source: https://mathoverflow.net/questions/226307
Credit: @pankajarm

The source studies the limit of `I_n = (1/n) ln((n+1)!_ℙ / n^n)`, where
`(n+1)!_ℙ = ∏_{p prime} p ^ ω_p(n)` and `ω_p(n) = ∑_{k ≥ 0} ⌊n / ((p-1) p^k)⌋`. With
`⌊x⌋ + ⌊y⌋ ≤ ⌊x + y⌋` and `⌊t⌋ ≤ t` it derives `lim I_n ≤ C - γ + lim S_n`, where
`C = ∑_p ln p / (p-1)²`, `γ` is the Euler-Mascheroni constant and
`S_n = (1/n) ∑_{p > n} ln p ⌊n/(p-1) + n/(p-1)²⌋`, and suggests `(n+1)!_ℙ ≈ e^{n(C-γ)} n^n`. It asks
(1) whether `S_n → 0` and (2) whether the sum over all primes of `ln p ⌊n/(p-1) + n/(p-1)²⌋` may be split
into the parts `p ≤ n` and `p > n`. The problem text asks for the exact value of the limit and, in
particular, whether it equals `C - γ`.

The theorem below states the full answer.

* The series `C` converges, the limit of `I_n` exists and it equals `C - 1`.
* `C - 1 < C - γ`. So the value `C - γ` is not the limit. (The answer posted at the source concludes
  `(n+1)!_ℙ ≈ e^{n(C-γ)} n^n` from `S_n → 0`. The source's chain of inequalities bounds `I_n` only from
  above, and by this theorem that bound is not sharp.)
* Question (2): for each `n` only finitely many primes give a nonzero term `ln p ⌊n/(p-1) + n/(p-1)²⌋`,
  so the sum over all primes is a finite sum, and it equals the sum over the primes `p ≤ n` plus the sum
  over the primes `p > n`.
* Question (1): `S_n → 0`.

The former edition stated only the last two points (`S_n → 0` and the splitting of the sum). The limit of
`I_n`, which is what the problem asks to determine, did not occur in it, and neither did `(n+1)!_ℙ`,
`ω_p(n)`, `C` or `γ`.

Why `C - 1`: by Legendre's formula `ln n! = ∑_p ln p ∑_{k ≥ 0} ⌊n / p^(k+1)⌋`, so
`ln (n+1)!_ℙ - ln n! = ∑_p ln p ∑_{k ≥ 0} (⌊n / ((p-1) p^k)⌋ - ⌊n / p^(k+1)⌋)`, which is `C n + o(n)`
because `∑_{k ≥ 0} (1/((p-1) p^k) - 1/p^(k+1)) = 1/(p-1)²`, and `ln n! = n ln n - n + o(n)`.

Conventions. `ln` is `Real.log`. Division of natural numbers is the floor of the quotient. In `ω_p(n)` (for
a prime `p`) and in `(n+1)!_ℙ` all but finitely many terms are `0`, respectively `1`, as the source says, so
these are written with `∑ᶠ` and `∏ᶠ`, Mathlib's sum and product of a family with finite support. In `S_n`
only the prime `p = n + 1` can contribute, so `∑ᶠ` is used there as well. `C` is an infinite series of
positive terms, written with `∑'`; its convergence is part of the theorem. The values of `I_n` and `S_n`
at `n = 0` play no role for the limits.
-/

namespace OMA.S_mo_226307_c2

open Filter Topology

/-- `ω_p(n) = ∑_{k ≥ 0} ⌊n / ((p - 1) p ^ k)⌋`. It is used for primes `p` only; then `p - 1 ≥ 1` and the
terms with `(p - 1) p ^ k > n` are zero. -/
noncomputable def omega (p n : ℕ) : ℕ := ∑ᶠ k : ℕ, n / ((p - 1) * p ^ k)

/-- `(n + 1)!_ℙ = ∏_{p prime} p ^ ω_p(n)`. The factors with `p > n + 1` are `1`. -/
noncomputable def primeFactorial (n : ℕ) : ℕ := ∏ᶠ p : Nat.Primes, (p : ℕ) ^ omega p n

/-- `I_n = (1/n) ln((n + 1)!_ℙ / n ^ n)`, the sequence whose limit the source studies. -/
noncomputable def I (n : ℕ) : ℝ := 1 / (n : ℝ) * Real.log ((primeFactorial n : ℝ) / (n : ℝ) ^ n)

/-- The term `ln p / (p - 1)²` of the series `C`. -/
noncomputable def cTerm (p : Nat.Primes) : ℝ := Real.log ((p : ℕ) : ℝ) / (((p : ℕ) : ℝ) - 1) ^ 2

/-- `C = ∑_p ln p / (p - 1)²`, the sum over all primes. -/
noncomputable def C : ℝ := ∑' p : Nat.Primes, cTerm p

/-- The term `ln p ⌊n/(p-1) + n/(p-1)²⌋` of the source's upper bound. -/
noncomputable def hTerm (n : ℕ) (p : Nat.Primes) : ℝ :=
  Real.log ((p : ℕ) : ℝ) *
    ((⌊(n : ℝ) / (((p : ℕ) : ℝ) - 1) + (n : ℝ) / (((p : ℕ) : ℝ) - 1) ^ 2⌋ : ℤ) : ℝ)

/-- `S_n = (1/n) ∑_{p > n} ln p ⌊n/(p-1) + n/(p-1)²⌋`. -/
noncomputable def S (n : ℕ) : ℝ :=
  1 / (n : ℝ) * ∑ᶠ p : Nat.Primes, if n < (p : ℕ) then hTerm n p else 0

theorem main :
    Summable cTerm ∧
    Tendsto I atTop (𝓝 (C - 1)) ∧
    C - 1 < C - Real.eulerMascheroniConstant ∧
    (∀ n : ℕ, (Function.support (hTerm n)).Finite ∧
      ∑ᶠ p : Nat.Primes, hTerm n p =
        (∑ᶠ p : Nat.Primes, if (p : ℕ) ≤ n then hTerm n p else 0) +
          ∑ᶠ p : Nat.Primes, if n < (p : ℕ) then hTerm n p else 0) ∧
    Tendsto S atTop (𝓝 0) := by
  sorry

end OMA.S_mo_226307_c2
