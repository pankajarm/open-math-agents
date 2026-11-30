import Mathlib

/-!
# A special solution to the Hermite Differential Equation

Source: https://mathoverflow.net/questions/326165
Credit: @pankajarm

What is stated:
For every negative non-integer real parameter `lam` (`lam < 0` and `∀ n : ℤ, lam ≠ n`) and all
real constants `a₁, a₂`, we formalize both that
`y(x) = a₁ * M(-lam / 2, 1 / 2, x^2) + a₂ * H(lam, x)` solves the Hermite differential equation
`y''(x) - 2 * x * y'(x) + 2 * lam * y(x) = 0` for all `x : ℝ`, and the exact parametric
characterization answering the asker's question:
`y'(x) → 0` as `x → -∞` if and only if
`a₂ * Γ(-lam / 2) * Γ(lam + 1) * sin(π * lam) = π * a₁`.

Reading choices:
- The confluent hypergeometric function of the first kind `M(a, b, z) = ₁F₁(a; b; z)` is defined
  by its everywhere-convergent power series using Mathlib's `ascPochhammer`.
- The Hermite function `H(lam, x)` (Mathematica's `HermiteH[lam, x]`, extending Hermite
  polynomials to real parameter `lam`) is defined by its standard representation in terms of
  `M(-lam / 2, 1 / 2, x^2)` and `2 * x * M((1 - lam) / 2, 3 / 2, x^2)`.
- The condition `y'(x) → 0` as `x → -∞` is expressed via `Filter.Tendsto (deriv y) Filter.atBot (nhds 0)`.

Asks left out:
- None; the theorem completely settles the asker's question for all negative non-integer `lam`
  and all real `a₁, a₂`.

How it is settled:
Proved directly via the Laplace-type integral representation
`u(lam, x) = ∫ t in Ioi 0, exp (-t^2 - 2 * t * x) * t ^ (-lam - 1)` for `lam < 0`.
Expanding `exp (-2 * t * x)` as a power series, integrating termwise by dominated convergence,
evaluating `∫ t in Ioi 0, exp (-t^2) * t ^ p = Γ((p + 1) / 2) / 2`, splitting into even and
odd indices, and applying Legendre's duplication formula yields `u(lam, x) = Γ(-lam) * H(lam, x)`.
Differentiating under the integral sign and integrating by parts proves `u(lam, ·)` satisfies
the Hermite ODE; rewriting `y(x)` as a linear combination of `u(lam, x)` and `u(lam, -x)`,
dominated convergence shows `(u(lam, -x))' → 0` while `|(u(lam, x))'| → +∞` as `x → -∞`,
and Euler's reflection formula converts the vanishing of the `u(lam, x)` coefficient into
`a₂ * Γ(-lam / 2) * Γ(lam + 1) * sin(π * lam) = π * a₁`.
-/

namespace OMA.S_mo_326165

/-- Confluent hypergeometric function of the first kind `M(a, b, z) = ₁F₁(a; b; z)`. -/
noncomputable def kummerM (a b z : ℝ) : ℝ :=
  ∑' n : ℕ,
    ((ascPochhammer ℝ n).eval a / ((ascPochhammer ℝ n).eval b * (n.factorial : ℝ))) * z ^ n

/-- Hermite function `H(lam, x)` extending Hermite polynomials to real parameter `lam`. -/
noncomputable def hermiteH (lam x : ℝ) : ℝ :=
  (2 : ℝ) ^ lam * Real.sqrt Real.pi *
    (kummerM (-lam / 2) (1 / 2) (x ^ 2) / Real.Gamma ((1 - lam) / 2) -
      2 * x * kummerM ((1 - lam) / 2) (3 / 2) (x ^ 2) / Real.Gamma (-lam / 2))

theorem main :
    ∀ (lam a₁ a₂ : ℝ),
      lam < 0 →
      (∀ n : ℤ, lam ≠ n) →
      let y : ℝ → ℝ := fun x => a₁ * kummerM (-lam / 2) (1 / 2) (x ^ 2) + a₂ * hermiteH lam x
      (∀ x : ℝ, deriv (deriv y) x - 2 * x * deriv y x + 2 * lam * y x = 0) ∧
      (Filter.Tendsto (deriv y) Filter.atBot (nhds 0) ↔
        a₂ * Real.Gamma (-lam / 2) * Real.Gamma (lam + 1) * Real.sin (Real.pi * lam) =
          Real.pi * a₁) := by
  sorry

end OMA.S_mo_326165
