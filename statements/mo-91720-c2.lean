-- corrects: mo-91720
import Mathlib

/-!
# Weak maximum principle with Neumann conditions on an infinite cylinder

Source: https://mathoverflow.net/questions/91720
Credit: corrected version by @pankajarm (former edition by @AndrewG179).

The question. Laurent (MathOverflow 91720, 2012-03-20) has a parabolic equation
u_t - L u = 0 for (t, x, y) in R x R x omega, omega a bounded domain, where L has a
zeroth-order term of unknown sign. For a function U that is C^1 in time and C^2 in space on
the closed cylinder with

  U_t - L U >= 0,   the normal derivative of U zero on the boundary of omega,   U(0, x, y) >= 0,

the asker wants to conclude U >= 0, and asks for a precise statement, because the maximum
principles the asker knows need a sign condition on the whole lateral boundary.

What is stated. The comparison principle on the strip with section omega = (0, 1), the case
chosen by the former edition, for

  L u = u_xx + u_yy - q_1 u_x - q_2 u_y + k u,

with the hypotheses under which it is true: the drift q is continuous and bounded, the
zeroth-order coefficient k is continuous and bounded above (no sign condition), and on every
finite time interval [0, T] the function u is bounded below on the closed strip. If
u_t - L u >= 0 for t > 0 inside the strip, u_y = 0 on both sides of the strip and
u(0, ., .) >= 0, then u >= 0 for all t >= 0.

Reading choices. As in the former edition, a point is (t, x, y), the partial derivatives dt,
dx, dy are derivatives of the one-variable restrictions, u is C^1 on the whole space, every
time slice is C^2, and the second partial derivatives are continuous; these functions are
defined on all of R^3, which expresses regularity up to the boundary of the closed strip.
The Neumann condition and the initial condition are those of the former edition.

What changed. The former edition has no bound on q and k and no growth condition on u, and
it is false: u = 1 - t x with q = (-x^2, 0) and k = -x satisfies every hypothesis and is
negative at t = 1, x = 2 (this is the merged disproof). Added here: q bounded, k bounded
above, u bounded below on finite time intervals. Weakened here, which makes the theorem
stronger: q and k need only be continuous (the former edition asks for ContDiff of order
top), and the differential inequality is assumed only for t > 0.

Earlier work. Review issue 186026 of the upstream repository (CydeWeys, 2026-12-03) points
out the missing hypotheses and records that the answers on the page refer to Friedman,
Partial Differential Equations of Parabolic Type (1964), Chapter 2, and to Lieberman, Second
Order Parabolic Differential Equations, p. 13, and that the asker notes that Lieberman's
theorem needs the zeroth-order term bounded above. The result is classical (maximum
principles of Phragmen-Lindelof type); only the Lean statement and proof are claimed here.
Not stated: general sections omega in higher dimension, the oblique or mixed boundary
conditions and the nonlinear terms of the comparison principle in Smoller's book that the
question mentions, and the sharp growth condition (growth of order exp(c x^2) is enough in
the classical theorem; boundedness below is assumed here).
-/

namespace OMA.S_mo_91720_c2

/-- Points (t, x, y). -/
abbrev P := ℝ × ℝ × ℝ

/-- Partial derivative in x. -/
noncomputable def dx (u : P → ℝ) (p : P) := deriv (fun x => u (p.1, x, p.2.2)) p.2.1

/-- Partial derivative in y. -/
noncomputable def dy (u : P → ℝ) (p : P) := deriv (fun y => u (p.1, p.2.1, y)) p.2.2

/-- Partial derivative in t. -/
noncomputable def dt (u : P → ℝ) (p : P) := deriv (fun t => u (t, p.2)) p.1

theorem main : ∀ (q : ℝ × ℝ → ℝ × ℝ) (k u : P → ℝ),
    Continuous q → Continuous k →
    (∃ C : ℝ, ∀ z : ℝ × ℝ, ‖q z‖ ≤ C) →
    (∃ K : ℝ, ∀ p : P, k p ≤ K) →
    ContDiff ℝ 1 u →
    (∀ t : ℝ, ContDiff ℝ 2 (fun xy : ℝ × ℝ => u (t, xy))) →
    Continuous (dx (dx u)) → Continuous (dx (dy u)) →
    Continuous (dy (dx u)) → Continuous (dy (dy u)) →
    (∀ T : ℝ, ∃ M : ℝ, ∀ t x y : ℝ, t ∈ Set.Icc 0 T → y ∈ Set.Icc 0 1 → -M ≤ u (t, x, y)) →
    (∀ t x y : ℝ, 0 < t → y ∈ Set.Ioo 0 1 → let p : P := (t, x, y);
      0 ≤ dt u p - dx (dx u) p - dy (dy u) p +
        (q (x, y)).1 * dx u p + (q (x, y)).2 * dy u p - k p * u p) →
    (∀ t x : ℝ, dy u (t, x, 0) = 0 ∧ dy u (t, x, 1) = 0) →
    (∀ x y : ℝ, y ∈ Set.Icc 0 1 → 0 ≤ u (0, x, y)) →
    ∀ t x y : ℝ, 0 ≤ t → y ∈ Set.Icc 0 1 → 0 ≤ u (t, x, y) := by
  sorry

end OMA.S_mo_91720_c2
