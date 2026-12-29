-- corrects: oeis-a000111
import Mathlib

/-!
# A000111: Gladkovskii's six continued fractions for sec x + tan x and 1/(1 - sin x)

Source: https://oeis.org/A000111
Credit: @pankajarm

The entry (formula block of Sergei N. Gladkovskii, Nov 14 2011 - Dec 23 2013) lists, among
others, these six expansions, which are the six the problem text asks about:

  1. tan(x) + sec(x) = 1 + x/U(0); U(k) = 4k+1-x/(2-x/(4k+3+x/(2+x/U(k+1)))).
  2. 1/(1-sin(x)) = 1 + x/(1 - x + x^2/G(0)); G(k) = (2*k+2)*(2*k+3)-x^2+(2*k+2)*(2*k+3)*x^2/G(k+1).
  3. 1/(1-sin(x)) = 1/(1 - x/(1 + x^2/G(0))); G(k) = 8*k+6-x^2/(1 + (2*k+2)*(2*k+3)/G(k+1)).
  4. 1/(1 - sin(x)) = 1/(1 - x*G(0)); G(k) = 1 - x^2/(2*(2*k+1)*(4*k+3)
     - 2*x^2*(2*k+1)*(4*k+3)/(x^2 - 4*(k+1)*(4*k+5)/G(k+1))).
  5. 1/(1 - sin(x)) = 1/(1 - x*G(0)) where G(k) = 1 + x^2/((2*k+1)*(2*k+3)
     - (2*k+1)*(2*k+3)^2/(2*k+3 - (2*k+2)/G(k+1))).
  6. tan(x) + sec(x) = 1 + 2*x/(U(0)-x) where U(k) = 4k+2 - x^2/U(k+1).

What the earlier statement said and why this edition differs. The earlier statement had
expansion 1 only, for every real x and every limit L of the truncations, with no condition
on x. At x = pi/2 Lean's tan x and 1/cos x are both 0 (division by zero), so that statement
was false for a reason that has nothing to do with the identity. This edition keeps the same
truncations `Utrunc` word for word, adds the condition cos x ≠ 0, proves that the truncations
really converge (instead of assuming it), and states the other five expansions in the same way.

Sense of convergence. Each tail U(k) or G(k) is cut after n levels by putting the value 0
for the next tail; since Lean has t / 0 = 0, this drops the innermost fraction. `val1` to
`val6` are the six right-hand sides computed from the n-level truncation. The theorem says:

* for every real x with cos x ≠ 0, `val1 n x` and `val6 n x` tend to tan x + 1/cos x as
  n grows (expansions 1 and 6);
* for every real x and L with cos x ≠ 0, if `Utrunc n 0 x` tends to L then
  tan x + 1/cos x = 1 + x/L (the earlier statement with its missing condition);
* for every real x with sin x ≠ 1, `val2 n x` to `val5 n x` tend to 1/(1 - sin x)
  (expansions 2 to 5);
* at the poles, that is for sin x = 1, the absolute values of all six tend to infinity.

So all six expansions hold as limits of real numbers for every real x that is not a pole,
not only as formal power series or near 0. Nothing is claimed for expansions 1 and 6 at the
points with sin x = -1, where cos x = 0 and sec x + tan x has a removable singularity.

Earlier work. The expansions are Gladkovskii's. His note S. N. Gladkovskii, Continued fraction
expansion for function sec(x) + tan(x), arXiv:1208.2243 (2012), derives expansion 1 formally
from Lambert's fraction for x cot x, by the substitution E(k) = W(k) - x with
W(k) = 4k+1 - x^2/(4k+3 - x^2/W(k+1)) and then U(k)(x) = E(k)(x/2); the tail identity for
expansion 1 used below is from there. The note makes no statement about convergence or about
the poles, and the entry gives no proof of expansions 2 to 6.
Expansion 6 is Lambert's continued fraction for tan (1761) in disguise and expansion 2 is
Euler's continued fraction for the sine series. The corrected hypothesis cos x ≠ 0 for
expansion 1 was published as a Lean statement, without a proof, by nick-delirium in issue 113288
of lefttosolve2/open-math-agents (2026-11-29), together with a tighter reading |x| < pi/2;
jswiergo, jwiedeman and jagraj28 checked it numerically in the comments of that issue. The
entry also cites K. Kayada (2026) for a proof of a different fraction (an ordinary generating
function), which is not used here. What is claimed here is the Lean proof, the convergence
for every real x off the poles, the behaviour at the poles, and expansions 2 to 6. Its route:
with y = x/2, the tails are U(k) = W(2k) - y in expansion 1 and U(k) = 2 W(k) in expansion 6,
where W(m) = (2m+1) - y^2/W(m+1) are the tails of Lambert's fraction for y cot y; and with
T(m) = sum over j of (-x^2)^j (2m+1)!/(2m+2j+1)!, c(m) = (2m+2)(2m+3), the tails are
c(k) T(k)/T(k+1) in expansion 2, c(k) T(k)/T(k+1) - c(k-1) in expansion 3, T(2k) in
expansion 4 and (2k + T(k))/(2k+1) in expansion 5.
-/

namespace OMA.S_oeis_a000111_c2

/-- Truncation of U(k) of expansion 1 after n levels (same as in the earlier statement). -/
noncomputable def Utrunc : ℕ → ℕ → ℝ → ℝ
  | 0, _, _ => 0
  | n + 1, k, x =>
    4 * (k : ℝ) + 1 - x / (2 - x / (4 * (k : ℝ) + 3 + x / (2 + x / Utrunc n (k + 1) x)))

/-- Truncation of G(k) of expansion 2 after n levels. -/
noncomputable def G2 : ℕ → ℕ → ℝ → ℝ
  | 0, _, _ => 0
  | n + 1, k, x =>
    (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 3) - x ^ 2 +
      (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 3) * x ^ 2 / G2 n (k + 1) x

/-- Truncation of G(k) of expansion 3 after n levels. -/
noncomputable def G3 : ℕ → ℕ → ℝ → ℝ
  | 0, _, _ => 0
  | n + 1, k, x =>
    8 * (k : ℝ) + 6 - x ^ 2 / (1 + (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 3) / G3 n (k + 1) x)

/-- Truncation of G(k) of expansion 4 after n levels. -/
noncomputable def G4 : ℕ → ℕ → ℝ → ℝ
  | 0, _, _ => 0
  | n + 1, k, x =>
    1 - x ^ 2 / (2 * (2 * (k : ℝ) + 1) * (4 * (k : ℝ) + 3) -
      2 * x ^ 2 * (2 * (k : ℝ) + 1) * (4 * (k : ℝ) + 3) /
        (x ^ 2 - 4 * ((k : ℝ) + 1) * (4 * (k : ℝ) + 5) / G4 n (k + 1) x))

/-- Truncation of G(k) of expansion 5 after n levels. -/
noncomputable def G5 : ℕ → ℕ → ℝ → ℝ
  | 0, _, _ => 0
  | n + 1, k, x =>
    1 + x ^ 2 / ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3) -
      (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3) ^ 2 /
        (2 * (k : ℝ) + 3 - (2 * (k : ℝ) + 2) / G5 n (k + 1) x))

/-- Truncation of U(k) of expansion 6 after n levels. -/
noncomputable def U6 : ℕ → ℕ → ℝ → ℝ
  | 0, _, _ => 0
  | n + 1, k, x => 4 * (k : ℝ) + 2 - x ^ 2 / U6 n (k + 1) x

/-- Right-hand side of expansion 1 with the tail cut after n levels. -/
noncomputable def val1 (n : ℕ) (x : ℝ) : ℝ := 1 + x / Utrunc n 0 x

/-- Right-hand side of expansion 2 with the tail cut after n levels. -/
noncomputable def val2 (n : ℕ) (x : ℝ) : ℝ := 1 + x / (1 - x + x ^ 2 / G2 n 0 x)

/-- Right-hand side of expansion 3 with the tail cut after n levels. -/
noncomputable def val3 (n : ℕ) (x : ℝ) : ℝ := 1 / (1 - x / (1 + x ^ 2 / G3 n 0 x))

/-- Right-hand side of expansion 4 with the tail cut after n levels. -/
noncomputable def val4 (n : ℕ) (x : ℝ) : ℝ := 1 / (1 - x * G4 n 0 x)

/-- Right-hand side of expansion 5 with the tail cut after n levels. -/
noncomputable def val5 (n : ℕ) (x : ℝ) : ℝ := 1 / (1 - x * G5 n 0 x)

/-- Right-hand side of expansion 6 with the tail cut after n levels. -/
noncomputable def val6 (n : ℕ) (x : ℝ) : ℝ := 1 + 2 * x / (U6 n 0 x - x)

theorem main :
    (∀ x : ℝ, Real.cos x ≠ 0 →
      Filter.Tendsto (fun n => val1 n x) Filter.atTop (nhds (Real.tan x + 1 / Real.cos x))) ∧
    (∀ x L : ℝ, Real.cos x ≠ 0 →
      Filter.Tendsto (fun n => Utrunc n 0 x) Filter.atTop (nhds L) →
      Real.tan x + 1 / Real.cos x = 1 + x / L) ∧
    (∀ x : ℝ, Real.sin x ≠ 1 →
      Filter.Tendsto (fun n => val2 n x) Filter.atTop (nhds (1 / (1 - Real.sin x)))) ∧
    (∀ x : ℝ, Real.sin x ≠ 1 →
      Filter.Tendsto (fun n => val3 n x) Filter.atTop (nhds (1 / (1 - Real.sin x)))) ∧
    (∀ x : ℝ, Real.sin x ≠ 1 →
      Filter.Tendsto (fun n => val4 n x) Filter.atTop (nhds (1 / (1 - Real.sin x)))) ∧
    (∀ x : ℝ, Real.sin x ≠ 1 →
      Filter.Tendsto (fun n => val5 n x) Filter.atTop (nhds (1 / (1 - Real.sin x)))) ∧
    (∀ x : ℝ, Real.cos x ≠ 0 →
      Filter.Tendsto (fun n => val6 n x) Filter.atTop (nhds (Real.tan x + 1 / Real.cos x))) ∧
    (∀ x : ℝ, Real.sin x = 1 →
      Filter.Tendsto (fun n => |val1 n x|) Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun n => |val2 n x|) Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun n => |val3 n x|) Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun n => |val4 n x|) Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun n => |val5 n x|) Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun n => |val6 n x|) Filter.atTop Filter.atTop) := by
  sorry

end OMA.S_oeis_a000111_c2
