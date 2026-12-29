-- corrects: mo-85023
import Mathlib

/-!
# Is this bound on a Kummer function known?

Source: https://mathoverflow.net/questions/85023
Credit: @pankajarm

The source asks whether the bound `₁F₁(a; b; x) ≤ Γ(b) (1 + |x|)^(-a)` is known for a negative
integer `a` and `b > 0`, and gives an argument for it: write `₁F₁` as a Laguerre sum, bound
every `Γ(b + ℓ)` in it from below by the minimum of `Γ` on the positive reals (which the post
quotes as more than 0.88), and use the binomial theorem. That argument proves the bound with
the extra factor `1 / min Γ` (less than 1.14 by the quoted value), not the bound as printed.

The printed bound is false: at `x = 0` it says `1 ≤ Γ(b)`, which fails for `1 < b < 2`. That is
the earlier statement for this problem, proved in `proofs/mo-85023.lean` on upstream main by
@rexmhall09 (pull request 40131), with `a = -1`, `b = 3/2`, `x = 0`.

This file states what the argument of the post does give, for the absolute value of `₁F₁`:

1. If `m > 0` is a lower bound of `Γ` on the positive reals, then
   `|₁F₁(-n; b; x)| ≤ (Γ(b) / m) (1 + |x|)^n` for every natural number `n`, every `b > 0` and
   every real `x`.
2. `1/2` is such a lower bound, so `|₁F₁(-n; b; x)| ≤ 2 Γ(b) (1 + |x|)^n`.

Part 1 with the true minimum of `Γ` (about 0.8856) is the bound of the post with the constant
1.14. The numerical value of that minimum is not proved here; part 2 uses the weaker bound
`Γ ≥ 1/2`, which follows from the logarithmic convexity of `Γ` and `Γ(1) = Γ(2) = 1`,
`Γ(3) = 2`. The case `n = 0` (that is `a = 0`) is included since it costs nothing.

Earlier work: the corrected bound is the asker's own argument in the post. The one answer on
the page (Suvrit) says that the printed inequality is false, with an example that has
`a = -1/2`, and that a slightly modified version seems to hold; no modified version is stated
or proved there.

Conventions, as in the earlier statement: `kummerNeg n b x` is the terminating series
`₁F₁(-n; b; x) = ∑_{k ≤ n} (-n)_k / (b)_k * x^k / k!`, where `(c)_k` is the rising factorial
`(ascPochhammer ℝ k).eval c`, and `Γ` is `Real.Gamma`.
-/

namespace OMA.S_mo_85023_c2

/-- Kummer's confluent hypergeometric function `₁F₁(-n; b; x)` for a natural number `n`
(a terminating series). -/
noncomputable def kummerNeg (n : ℕ) (b x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    (ascPochhammer ℝ k).eval (-(n : ℝ)) / (ascPochhammer ℝ k).eval b * x ^ k / (k.factorial : ℝ)

theorem main :
    (∀ m : ℝ, 0 < m → (∀ y : ℝ, 0 < y → m ≤ Real.Gamma y) →
      ∀ (n : ℕ) (b x : ℝ), 0 < b →
        |kummerNeg n b x| ≤ Real.Gamma b / m * (1 + |x|) ^ n) ∧
    (∀ y : ℝ, 0 < y → 1 / 2 ≤ Real.Gamma y) ∧
    (∀ (n : ℕ) (b x : ℝ), 0 < b → |kummerNeg n b x| ≤ 2 * Real.Gamma b * (1 + |x|) ^ n) := by
  sorry

end OMA.S_mo_85023_c2
