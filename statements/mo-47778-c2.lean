-- corrects: mo-47778
import Mathlib

/-!
# Nonexistence of nontrivial solutions to the functional equation `u(f(x, y)) = u(x) Ψ(w(x, y) / u(x))`

Source: https://mathoverflow.net/questions/47778
Credit: @pankajarm

Following MO 47557 (where the restricted version `w(x, y) = w(y)` had a negative answer), MO 47778
asks whether every `C^1` function `f : ℝ × ℝ → ℝ` admits `C^1` functions `Ψ, u : ℝ → ℝ` and
`w : ℝ × ℝ → ℝ` satisfying `u (f (x, y)) = u x * Ψ (w (x, y) / u x)` with `u' ≥ 0` and
`∂w/∂y ≥ 0`. Comments on the page note the degenerate constant witness `u = 0` (to which the
author asked for nontrivial solutions) and ask whether `f(x, y) = sin(x + y) sin(x - y)` is a
counterexample; the only posted answer is the author's own unfinished rewrite.

This edition resolves the question in the negative for all non-degenerate (nonconstant) `u`,
even without requiring `Ψ` to be continuous or `u` to be nowhere zero:

1. **Universal disproof for nonconstant `u`**: there exists a smooth (`C^∞`, hence `C^1`) function
   `f : ℝ × ℝ → ℝ` for which no `C^1` functions `u : ℝ → ℝ` and `w : ℝ × ℝ → ℝ` and arbitrary
   `Ψ : ℝ → ℝ` satisfy `∃ x₁ x₂, u x₁ ≠ u x₂`, `∀ x, 0 ≤ deriv u x`,
   `∀ x y, 0 ≤ deriv (fun z => w (x, z)) y`, and
   `∀ x y, u x ≠ 0 → u (f (x, y)) = u x * Ψ (w (x, y) / u x)`.
2. **Explicit counterexample `f(x, y) = sin(x + y) sin(x - y)` for strictly increasing `u`**:
   directly answering the comment on MO 47778, `f(x, y) = Real.sin (x + y) * Real.sin (x - y)`
   admits no `C^1` functions `u, w` and arbitrary `Ψ` with `StrictMono u`,
   `∀ x y, 0 ≤ deriv (fun z => w (x, z)) y`, and
   `∀ x y, u x ≠ 0 → u (f (x, y)) = u x * Ψ (w (x, y) / u x)`.

Because the equation is required only when `u x ≠ 0` and no regularity is assumed on `Ψ`, both
parts immediately rule out all `C^1` triples `(Ψ, w, u)` satisfying the equation everywhere with
nontrivial `u`.

Earlier work: `statements/mo-47778.lean` (PR #111820, @jaredwilder; proof in PR #168653, @faddat)
omitted any non-constancy condition on `u`, allowing the trivial constant witness `u = 1, Ψ = 1,
w = 0` for every `f`. This defect was flagged in `content/open_review.json` (2026-12-13; see also
issue #196386, @Tachy and @CydeWeys, 2026-12-05).
-/

namespace OMA.S_mo_47778_c2

theorem main :
    (∃ f : ℝ × ℝ → ℝ, ContDiff ℝ ⊤ f ∧
      ¬ ∃ (Ψ : ℝ → ℝ) (w : ℝ × ℝ → ℝ) (u : ℝ → ℝ),
        ContDiff ℝ 1 w ∧
        ContDiff ℝ 1 u ∧
        (∃ x₁ x₂ : ℝ, u x₁ ≠ u x₂) ∧
        (∀ x : ℝ, 0 ≤ deriv u x) ∧
        (∀ x y : ℝ, 0 ≤ deriv (fun z : ℝ => w (x, z)) y) ∧
        (∀ x y : ℝ, u x ≠ 0 → u (f (x, y)) = u x * Ψ (w (x, y) / u x))) ∧
    (¬ ∃ (Ψ : ℝ → ℝ) (w : ℝ × ℝ → ℝ) (u : ℝ → ℝ),
      ContDiff ℝ 1 w ∧
      ContDiff ℝ 1 u ∧
      StrictMono u ∧
      (∀ x y : ℝ, 0 ≤ deriv (fun z : ℝ => w (x, z)) y) ∧
      (∀ x y : ℝ, u x ≠ 0 →
        u (Real.sin (x + y) * Real.sin (x - y)) = u x * Ψ (w (x, y) / u x))) := by
  sorry

end OMA.S_mo_47778_c2
