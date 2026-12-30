-- corrects: mo-12900
import Mathlib

/-!
# Surjectivity of the normal exponential map

Source: https://mathoverflow.net/questions/12900
Credit: @pankajarm

The source takes an isometric immersion `f : N → M` between complete smooth Riemannian manifolds
and asks for conditions on `M`, `N`, `f` under which the normal exponential map from the normal
bundle of `N` to `M` is surjective. It gives the logarithmic spiral in the plane as an example
where the map is not surjective (it misses the origin). The asker says the case of interest is
`f` not closed, and writes in a comment that the clear condition is `f` closed.

The theorem below gives two conditions, for every smooth map `f : N → M` into a complete
Riemannian manifold `M` of finite dimension.

1. A criterion for a single point, which does not need a closed image: if the distance from `y`
   to `f x'` has a local minimum at `x' = x`, then `y` is the value of the normal exponential map
   at a normal vector over `x`. This is a sufficient condition found by the first variation of
   the distance. It is not a classification of the maps with surjective normal exponential map,
   and it does not settle the case of a leaf of a Riemannian foliation, which the asker describes
   in the comments.
2. If the image of `f` is closed, the normal exponential map is surjective. This is the condition
   the asker calls clear. The answer on the page, by Peter Michor (not accepted), proves it for a
   proper map `f`, following a suggestion by Will Jagy in the comments; a proper map has a closed
   image. Part 2 follows from part 1, since a closed set has a nearest point to `y`.

How the terms are stated. Mathlib has no geodesics and no exponential map, so both are written
out. A geodesic on `[0, 1]` is a continuous curve whose coordinate curve `c` in every chart is
differentiable and satisfies the geodesic equation in Euler-Lagrange form,
`d/dt g_c(c', w) = (1/2) (D_w g)_c(c', c')` for every coordinate vector `w`, where `g` is the
Riemannian metric read in the chart (`IsGeodesicOn01`); this is the usual equation
`c'' + Γ(c', c') = 0` with the Christoffel symbols written through the derivative of `g`. The
value of the exponential map at a tangent vector `v` at `f x` is the point at time `1` of the
geodesic with initial point `f x` and initial velocity `v`; `v` is normal when it is orthogonal
to the image of the differential of `f` at `x` (`NormalExpReaches`).

Conventions and what is not assumed. `M` is a Riemannian manifold in the sense of Mathlib's
`IsRiemannianManifold`: its distance is the infimum of the lengths of curves, so the distance is
finite and `M` is connected. Completeness of `M` is metric completeness. `f` is only assumed
smooth: that `f` is an isometric immersion and that `N` is complete are not used, and `N` may
have any dimension. The normal vectors are taken at points of `N`, so for an immersion they are
the vectors of the normal bundle.

The former edition (statement by AndrewG179, proof by faddat, pull request 205660) treated only
unit-speed curves with a double point in a Euclidean space, by Rolle's theorem.

Earlier work. Issue #313156 of this project (chalu72, 18 December 2026; branch `mo-12900-corrected`
of that author's copy of the project, commit f2b3ca706b) has a corrected statement of that edition
with a complete Lean proof: for every smooth, not only analytic, unit-speed curve with a double
point in a finite-dimensional Euclidean space, the normal exponential map is surjective. That is
a case of the source's question in a flat space, and it is not restated here. The two conditions
below, for maps into a complete Riemannian manifold, are not part of that work.
-/
namespace OMA.S_mo_12900_c2

open Bundle Manifold
open scoped ContDiff Topology

section Defs

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type} [MetricSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]

/-- The Riemannian metric of `M` read in the chart at `p`: for a point `e` of the model space
and coordinate vectors `u w`, the inner product at the point `(extChartAt 𝓘(ℝ, E) p).symm e`
of the tangent vectors with coordinates `u` and `w`. -/
noncomputable def chartMetric (p : M) (e u w : E) : ℝ :=
  @inner ℝ (TangentSpace 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) p).symm e)) _
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm e u)
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm e w)

/-- `γ` restricted to `[0, 1]` is a geodesic: it is continuous there, and in the chart at any `p` whose domain contains
`γ t`, the coordinate curve `c` is differentiable and satisfies the geodesic equation in
Euler-Lagrange form, `d/dt g_c(c', w) = (1/2) (D_w g)_c(c', c')` for every coordinate vector `w`
(derivatives one-sided at `0` and `1`). -/
def IsGeodesicOn01 (γ : ℝ → M) : Prop :=
  ContinuousOn γ (Set.Icc 0 1) ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p : M, γ t ∈ (chartAt E p).source →
    DifferentiableWithinAt ℝ (fun τ => extChartAt 𝓘(ℝ, E) p (γ τ)) (Set.Icc 0 1) t ∧
    ∀ w : E, HasDerivWithinAt
      (fun τ => chartMetric p (extChartAt 𝓘(ℝ, E) p (γ τ))
        (derivWithin (fun σ => extChartAt 𝓘(ℝ, E) p (γ σ)) (Set.Icc 0 1) τ) w)
      (1 / 2 * deriv (fun s : ℝ => chartMetric p (extChartAt 𝓘(ℝ, E) p (γ t) + s • w)
        (derivWithin (fun σ => extChartAt 𝓘(ℝ, E) p (γ σ)) (Set.Icc 0 1) t)
        (derivWithin (fun σ => extChartAt 𝓘(ℝ, E) p (γ σ)) (Set.Icc 0 1) t)) 0)
      (Set.Icc 0 1) t

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {N : Type} [TopologicalSpace N] [ChartedSpace E' N]

/-- `y` is the value of the normal exponential map of `f` at a normal vector `v` over `x`:
`v` is orthogonal to the image of `df_x`, and the geodesic with initial point `f x` and initial
velocity `v` is at `y` at time `1`. -/
def NormalExpReaches (f : N → M) (x : N) (y : M) : Prop :=
  ∃ v : TangentSpace 𝓘(ℝ, E) (f x),
    (∀ w : TangentSpace 𝓘(ℝ, E') x, inner ℝ v (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) f x w) = 0) ∧
    ∃ γ : ℝ → M, IsGeodesicOn01 (E := E) γ ∧ γ 0 = f x ∧ γ 1 = y ∧
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Set.Icc 0 1) 0
        (ContinuousLinearMap.toSpanSingleton ℝ (v : E))

end Defs

theorem main : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
    [IsRiemannianManifold 𝓘(ℝ, E) M] [CompleteSpace M]
    {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {N : Type} [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℝ, E') ∞ N] [Nonempty N]
    (f : N → M), ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ f →
    (∀ (x : N) (y : M), (∀ᶠ x' in 𝓝 x, dist y (f x) ≤ dist y (f x')) →
      NormalExpReaches (E := E) (E' := E') f x y) ∧
    (IsClosed (Set.range f) → ∀ y : M, ∃ x : N, NormalExpReaches (E := E) (E' := E') f x y) := by
  sorry

end OMA.S_mo_12900_c2
