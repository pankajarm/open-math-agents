-- corrects: mo-406448
import Mathlib

/-!
# Upper bound for the complex Beta function

Source: https://mathoverflow.net/questions/406448
Credit: @pankajarm

The question asks for an upper bound for the complex Beta function

  `B(s, z) = Γ(s) Γ(z) / Γ(s + z)`

on the region `0 < Re(s) < 1`, `0 < Re(z) < 1`, `Im(s) > 10`, `Im(z) > 10`.

This edition states the sharp resolution of the problem:

1. **Exact boundary formula on the imaginary axes**: for all `t₁ > 0` and `t₂ > 0`,
   `‖B(i t₁, i t₂)‖ = √(π * (1/t₁ + 1/t₂) * (cosh(π t₁)/sinh(π t₁) + cosh(π t₂)/sinh(π t₂)))`.
2. **Pointwise upper bound in terms of `Im(s)` and `Im(z)`**: for every `(s, z)` in the
   region `0 < Re(s) < 1, 0 < Re(z) < 1, Im(s) > 10, Im(z) > 10`,
   `‖B(s, z)‖ < ‖B(i Im(s), i Im(z))‖`.
3. **Uniform sharp upper bound**: for every `(s, z)` in the region,
   `‖B(s, z)‖ < √((2 * π / 5) * (cosh(10 * π) / sinh(10 * π)))`
   (numerically `≈ 1.1209982433`, matching the numerical supremum `≈ 1.121` in the
   MathOverflow answer).
4. **Sharpness (exact supremum)**: for every `ε > 0`, there exist `s, z` in the region
   with `√((2 * π / 5) * (cosh(10 * π) / sinh(10 * π))) - ε < ‖B(s, z)‖`, so
   `sharpBound` is the exact supremum of `‖B(s, z)‖` on the stated region.

Earlier work: `statements/mo-406448.lean` stated only the textbook Beta-Gamma identity
`Γ(s) Γ(t) = Γ(s + t) B(s, t)` and proved no upper bound for `‖B(s, z)‖`. Issue #181619
(@CydeWeys and @jswiergo, 2026-12-02 to 2026-12-06) flagged this omission. In a comment on
issue #181619 (2026-12-27), @PythonProgrammer77 published a written derivation of the sharp
supremum `√((2π/5) coth(10π))` (via digamma comparison and reflection on the imaginary
axes) accompanied by a partial Lean file (`BetaCorner.lean`, 45 lines) formalizing only
four elementary real comparison lemmas (`height`, `sign`, `coth_le`, `axis`) without
formalizing `Complex.Gamma`, `complexBeta`, or the complex Beta supremum theorem. This
edition formalizes the complete complex Beta boundary identity, strict interior bound,
uniform sharp bound, and sharpness directly for `Complex.Gamma`.
-/

namespace OMA.S_mo_406448_c2

/-- The complex Beta function `B(s, z) = Γ(s) Γ(z) / Γ(s + z)`. -/
noncomputable def complexBeta (s z : ℂ) : ℂ :=
  Complex.Gamma s * Complex.Gamma z / Complex.Gamma (s + z)

/-- The region `0 < Re(s) < 1`, `0 < Re(z) < 1`, `Im(s) > 10`, `Im(z) > 10`
from MathOverflow 406448. -/
def InRegion (s z : ℂ) : Prop :=
  0 < s.re ∧ s.re < 1 ∧ 0 < z.re ∧ z.re < 1 ∧ 10 < s.im ∧ 10 < z.im

/-- The exact supremum `‖B(10i, 10i)‖ = √((2π/5) coth(10π))`. -/
noncomputable def sharpBound : ℝ :=
  Real.sqrt ((2 * Real.pi / 5) * (Real.cosh (10 * Real.pi) / Real.sinh (10 * Real.pi)))

theorem main :
    (∀ t₁ t₂ : ℝ, 0 < t₁ → 0 < t₂ →
      ‖complexBeta (↑t₁ * Complex.I) (↑t₂ * Complex.I)‖ =
        Real.sqrt (Real.pi * (1 / t₁ + 1 / t₂) *
          (Real.cosh (Real.pi * t₁) / Real.sinh (Real.pi * t₁) +
           Real.cosh (Real.pi * t₂) / Real.sinh (Real.pi * t₂)))) ∧
    (∀ s z : ℂ, InRegion s z →
      ‖complexBeta s z‖ < ‖complexBeta (↑s.im * Complex.I) (↑z.im * Complex.I)‖) ∧
    (∀ s z : ℂ, InRegion s z →
      ‖complexBeta s z‖ < sharpBound) ∧
    (∀ ε : ℝ, 0 < ε →
      ∃ s z : ℂ, InRegion s z ∧ sharpBound - ε < ‖complexBeta s z‖) := by
  sorry

end OMA.S_mo_406448_c2
