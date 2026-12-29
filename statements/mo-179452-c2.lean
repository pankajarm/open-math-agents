-- corrects: mo-179452
import Mathlib

/-!
# Brouwer fixed points via flow: is the solution unique, and must it converge?

Source: https://mathoverflow.net/questions/179452
Credit: @pankajarm

What the source asks. Let B be a closed ball in n-dimensional space, f a sufficiently smooth map
from B to B and p a point on the boundary of B. The question has three parts about the
differential equation x'(t) = f(x(t)) - x(t), x(0) = p:
(Q1) is it correct that there is a unique maximally defined solution;
(Q2) must this solution have a limiting value which is a fixed point of f;
(Q3) is there any way to argue for Brouwer's fixed point theorem in general along these lines.

What is stated here, for B the closed unit ball of Euclidean n-space:
* Part 1 (answer to Q1: yes). For every n, every continuously differentiable f that maps B into
  B and every p in B (not only on the boundary), there is a solution defined for all t ≥ 0 that
  stays in B, and for every T > 0 every solution on [0, T] that stays in B agrees with it on
  [0, T]. So the maximally defined solution is defined on all of [0, ∞) and is unique there.
* Part 2 (answer to Q2 in dimension 1: yes). For n = 1 every solution converges, and its limit
  is a fixed point of f.
* Part 3 (answer to Q2 in every dimension n ≥ 2: no). There are a real analytic f mapping B into
  B, a boundary point p and a solution from p that has no limit at all as t → ∞. By Part 1 this
  solution is the only one.

Conventions and reading choices.
* Time is forward only, t ≥ 0, and solutions are required to stay in B, because the source
  gives f only on B. Nothing is claimed about negative times or about two-sided maximal
  solutions. Lean functions are total, so f is a map of the whole space; only its values on B
  matter for solutions inside B, and the smoothness hypothesis on the whole space is how
  smoothness on the closed ball is expressed.
* A solution is a curve x with x 0 = p, continuous on [0, ∞), with derivative
  f (x t) - x t at every t > 0 (two-sided derivative), and with x t in B for t ≥ 0. A solution
  up to T is the same on [0, T], with the derivative required on the open interval (0, T).
* Sufficiently smooth is read as continuously differentiable in the positive Parts 1 and 2
  (the weakest reading, so the strongest claim) and as real analytic in Part 3 (the strongest
  reading, so the strongest counterexample).

Not stated: Q3. It is a soft question. Part 3 only shows that convergence of the flow cannot be
the argument in dimension 2 and up; it does not rule out other flow arguments.

Earlier work. The former edition mo-179452 (statement and merged disproof by @xor2k, upstream
pull requests 75690 and 75719, 2026-11-29) is the case n = 2 of Part 3: it shows that
f(z) = z + (1/4 - |z|^2) z + (i/10) z on the unit disc has a solution from p = 1 that spirals to
the circle of radius 1/2. The dimension 2 case of Part 3 is that result and is credited to
@xor2k; the proof here reuses that example and its explicit solution, placed in a coordinate
plane for n > 2, which is routine. On the page (no answer; comments of 2014-08-26 to 2014-08-28)
the asker, Sridhar Ramesh, gives the reasoning for Q1 in reply to Vidit Nanda's remark that
Picard-Lindelöf is only local: uniqueness lets the local solutions be joined to a unique solution
on a maximal open interval, not necessarily the whole line; global existence is not settled
there. The asker also gives a planar limit cycle example for Q2, f(x) = (1 + (1/2) e^(iπ|x|²)) x
on the unit disc, with the stated belief that the flow from the boundary cycles around the circle of
squared radius 1/2. Christian Remling remarks that dimension 2 is the setting of
Poincaré-Bendixson. So the negative answer to Q2 in the plane is the asker's own, with a
different example from the one used here.
Parts 1 and 2 are textbook facts (Picard-Lindelöf, forward invariance of the ball,
monotone scalar flows); they are asked by the source, were left out of the former edition, and
as far as our search of upstream main, pull requests and issues found (2026-12-29) had not been
formalised there. Only their Lean proofs are claimed.

Former edition: mo-179452 stated only Q2, only for n = 2, as a positive claim, and was disproved.
-/

namespace OMA.S_mo_179452_c2

open Set Metric Filter Topology
open scoped ContDiff

/-- Euclidean `n`-space. -/
abbrev Sp (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- The closed unit ball `B`. -/
def unitBall (n : ℕ) : Set (Sp n) := closedBall 0 1

/-- `x` is a solution of `x' = f x - x`, `x 0 = p`, for all `t ≥ 0`, inside `B`. -/
def IsSolution {n : ℕ} (f : Sp n → Sp n) (p : Sp n) (x : ℝ → Sp n) : Prop :=
  x 0 = p ∧ ContinuousOn x (Ici 0) ∧
    (∀ t : ℝ, 0 < t → HasDerivAt x (f (x t) - x t) t) ∧
    ∀ t : ℝ, 0 ≤ t → x t ∈ unitBall n

/-- `y` is a solution of `y' = f y - y`, `y 0 = p`, on `[0, T]`, inside `B`. -/
def IsSolutionUpTo {n : ℕ} (f : Sp n → Sp n) (p : Sp n) (T : ℝ) (y : ℝ → Sp n) : Prop :=
  y 0 = p ∧ ContinuousOn y (Icc 0 T) ∧
    (∀ t ∈ Ioo 0 T, HasDerivAt y (f (y t) - y t) t) ∧
    ∀ t ∈ Icc 0 T, y t ∈ unitBall n

theorem main :
    (∀ (n : ℕ) (f : Sp n → Sp n), ContDiff ℝ 1 f → MapsTo f (unitBall n) (unitBall n) →
      ∀ p ∈ unitBall n, ∃ x : ℝ → Sp n, IsSolution f p x ∧
        ∀ T : ℝ, 0 < T → ∀ y : ℝ → Sp n, IsSolutionUpTo f p T y → ∀ t ∈ Icc 0 T, y t = x t) ∧
    (∀ f : Sp 1 → Sp 1, ContDiff ℝ 1 f → MapsTo f (unitBall 1) (unitBall 1) →
      ∀ p ∈ unitBall 1, ∀ x : ℝ → Sp 1, IsSolution f p x →
        ∃ q : Sp 1, f q = q ∧ Tendsto x atTop (𝓝 q)) ∧
    (∀ n : ℕ, 2 ≤ n → ∃ f : Sp n → Sp n, ContDiff ℝ ω f ∧
      MapsTo f (unitBall n) (unitBall n) ∧
      ∃ p : Sp n, ‖p‖ = 1 ∧ ∃ x : ℝ → Sp n, IsSolution f p x ∧
        ¬ ∃ q : Sp n, Tendsto x atTop (𝓝 q)) := by
  sorry

end OMA.S_mo_179452_c2
