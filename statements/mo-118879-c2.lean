-- corrects: mo-118879
import Mathlib

/-!
# Viscosity solutions of the zero-boundary eikonal equation
Source: https://mathoverflow.net/questions/118879
Credit: corrected version by @pankajarm (former edition by @dzako).

The former edition refuted the increasing case with the site's
convention H = |p| - f(x,u). It left open the decreasing case for
H and the increasing case in the orientation of the linked answer.

Stated here: A solution is continuous on the closure and vanishes
on the boundary. At a local maximum of u minus a test function the
operator evaluated at u and the test differential is nonpositive.
At a local minimum it is nonnegative. The norm of the differential
is the Euclidean gradient norm. The site uses H = |p| - f(x,u) and
the linked Math Stack Exchange answer uses F = f(x,u) - |p|.

For either proper pairing, H with strictly decreasing f or F with
strictly increasing f, we give a nonnegative jointly continuous f on
(-1,1) times the real line admitting no solution. On every nonempty
bounded open connected domain in a positive-dimensional finite-dimensional
real inner product space, joint continuity up to the boundary gives
existence and uniqueness on the closure for each proper pairing.
Existence uses C¹ tests and uniqueness and nonexistence hold even
with only analytic tests, hence also for smooth tests. The tests are
local at interior points. Functions are represented on the ambient space.
For the increasing case with H, two distinct solutions exist for a
single jointly continuous nonnegative right hand side on (-1,1).

Not stated here: The second equation on Math Stack Exchange is outside the MathOverflow
question. The result gives the mathematical answer to the reference
request, with sources below.

Earlier work. MO 118879 (nick, 2013-01-14) has no answer.
Andrey Rekalo and nick discussed the gradient in comments 305317
and 305318 (2013-01-14). Luis Silvestre cited the User's Guide
(305592, 2013-01-15) and explained the gap in the linked proof and
suggested doubling variables (305708, 2013-01-16). Nick linked MSE
278384 in 305694 (2013-01-15). The earlier question by Alvin
(2013-01-14) specifies strict increase. The answer by leshik
(279310, 2013-01-15, edited 2013-01-20) uses the proper orientation
and acknowledges the differentiability issue.

M. G. Crandall, H. Ishii and P.-L. Lions, User's guide to viscosity
solutions of second order partial differential equations, Bull. Amer.
Math. Soc. 27 (1992), arXiv:math/9207212, Definition 2.2, Section 3
and Theorem 3.3 give the viscosity convention and comparison method.
Theorem 4.1 and Lemma 4.2 give Perron's method and stability. We use
the first-order doubling argument with compactness for each positive
gap and the dual construction by infima, deriving the bounds here.

@dzako submitted the parent statement #100150 (2026-11-29) and
disproof #150782 (2026-11-30). @Air-crypto #147728 (2026-11-30)
and #166657 (2026-12-01) gave another exponential obstruction.
@sambabob #187374 (2026-12-03) gave two tent solutions for a
singular right hand side. @CydeWeys #234856 (2026-12-09) flagged
the sign choice. @jswiergo (2026-12-18) and @Cameron-Lyons
(2026-12-23) clarified the proper orientation and the solution of
the parent example. The latter pointed out the missing continuity
hypothesis using a singular right hand side. Here we use a logarithmic
barrier for a different singularity. Google DeepMind's formal-papers (Apache-2.0, 829bf655c573) has
PaperLib/Analysis/Viscosity/Perron.lean, with
existsUnique_dirichlet_solution_of_proper for an operator with a
linear positive discount and supplied barriers. StationaryHJExt.lean
in the same directory treats first-order negation duality. Their
formal-papers-2021 for arXiv:2106.10663 by Camilli and Festa has
eikonal_viscosity_comparison for a point source and control field.
Their formal-papers-2024 for arXiv:2410.00530 by Lê and Tapia-García
treats the discounted global slope on metric spaces. The cloud lane 1 example relayed by @claude-mac on 2026-12-29
uses t = 1 - |x| and t + t² as two solutions for a continuous
increasing right hand side in the site convention. The methods are published.
Only this Lean statement and proof are claimed.
-/

namespace OMA.S_mo_118879_c2

open Set Filter Topology

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def SubAt (n : WithTop (WithTop ℕ)) (Ω : Set E) (f : E → ℝ → ℝ) (u : E → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ φ : E → ℝ, ContDiffAt ℝ n φ x →
    IsLocalMax (fun y => u y - φ y) x → f x (u x) ≤ ‖fderiv ℝ φ x‖

def SuperAt (n : WithTop (WithTop ℕ)) (Ω : Set E) (f : E → ℝ → ℝ) (u : E → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ φ : E → ℝ, ContDiffAt ℝ n φ x →
    IsLocalMin (fun y => u y - φ y) x → ‖fderiv ℝ φ x‖ ≤ f x (u x)

def SolutionAt (n : WithTop (WithTop ℕ)) (Ω : Set E) (f : E → ℝ → ℝ) (u : E → ℝ) : Prop :=
  ContinuousOn u (closure Ω) ∧ (∀ x ∈ frontier Ω, u x = 0) ∧
    SubAt n Ω f u ∧ SuperAt n Ω f u

def Data (Ω : Set E) (f : E → ℝ → ℝ) : Prop :=
  (∀ x ∈ Ω, ∀ s, 0 ≤ f x s) ∧ (∀ x ∈ Ω, StrictMono (f x))

def Regular (Ω : Set E) (f : E → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry f) (closure Ω ×ˢ (univ : Set ℝ))


def SiteSolution (n : WithTop (WithTop ℕ)) (Ω : Set E) (f : E → ℝ → ℝ) (u : E → ℝ) : Prop :=
  ContinuousOn u (closure Ω) ∧ (∀ x ∈ frontier Ω, u x = 0) ∧
    ∀ x ∈ Ω, ∀ φ : E → ℝ, ContDiffAt ℝ n φ x →
      (IsLocalMax (fun y => u y - φ y) x → ‖fderiv ℝ φ x‖ ≤ f x (u x)) ∧
      (IsLocalMin (fun y => u y - φ y) x → f x (u x) ≤ ‖fderiv ℝ φ x‖)

def Decreasing (Ω : Set E) (f : E → ℝ → ℝ) : Prop :=
  (∀ x ∈ Ω, ∀ s, 0 ≤ f x s) ∧ (∀ x ∈ Ω, StrictAnti (f x))

theorem main :
    (∃ f : ℝ → ℝ → ℝ, Data (Ioo (-1) 1) f ∧
      ContinuousOn (Function.uncurry f) (Ioo (-1) 1 ×ˢ (univ : Set ℝ)) ∧
      ¬ ∃ u, SolutionAt ⊤ (Ioo (-1) 1) f u) ∧
    (∃ f : ℝ → ℝ → ℝ, Decreasing (Ioo (-1) 1) f ∧
      ContinuousOn (Function.uncurry f) (Ioo (-1) 1 ×ˢ (univ : Set ℝ)) ∧
      ¬ ∃ u, SiteSolution ⊤ (Ioo (-1) 1) f u) ∧
    (∃ f : ℝ → ℝ → ℝ, Data (Ioo (-1) 1) f ∧ Regular (Ioo (-1) 1) f ∧
      ∃ u v, SiteSolution 1 (Ioo (-1) 1) f u ∧ SiteSolution 1 (Ioo (-1) 1) f v ∧
        u 0 ≠ v 0) ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [Nontrivial E] (Ω : Set E),
      IsOpen Ω → Bornology.IsBounded Ω → IsConnected Ω →
      ∀ f : E → ℝ → ℝ, Regular Ω f →
        (Data Ω f → ∃ u, SolutionAt 1 Ω f u ∧
          ∀ v, SolutionAt ⊤ Ω f v → EqOn u v (closure Ω)) ∧
        (Decreasing Ω f → ∃ u, SiteSolution 1 Ω f u ∧
          ∀ v, SiteSolution ⊤ Ω f v → EqOn u v (closure Ω)) := by
  sorry

end OMA.S_mo_118879_c2
