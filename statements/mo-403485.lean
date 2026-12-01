import Mathlib

/-!
# Curves of constant width that contain triangles

Source: https://mathoverflow.net/questions/403485
Credit: @pankajarm

What is stated:
We formalize the solution to the first question asked by the author (finding and characterizing
the smallest convex curves of constant width containing a given triangle under the least-perimeter
reading explicitly highlighted in the question, together with the circle case from the answer).
For any triangle with vertices A, B, C in the Euclidean plane and longest side length
d = max(dist A B, dist B C, dist C A):
1. Every compact convex body K of constant width w containing the triangle conv{A, B, C} satisfies
   w >= d and has Cauchy perimeter >= pi * d.
2. This minimum is attained: there exists a compact convex body K of constant width d containing
   conv{A, B, C} whose Cauchy perimeter equals pi * d (constructed via a Reuleaux triangle on the
   longest edge).
3. Moreover, a closed disk of constant width d contains conv{A, B, C} if and only if the triangle
   is right or obtuse (its largest angle is >= pi / 2, i.e., a^2 + b^2 <= c^2 for some side
   ordering).

Reading choices:
- Planar points are represented as Fin 2 -> R with the standard Euclidean inner product dot2 and
  Euclidean distance dist2.
- A convex curve of constant width w is formalized as its enclosed compact convex body K (nonempty,
  compact, convex) satisfying supportFun K theta + supportFun K (theta + pi) = w for all angles
  theta in R, where supportFun K theta = sSup { dot2 x (cos theta, sin theta) | x in K }.
- Perimeter is formalized via Cauchy's surface area formula
  cauchyPerimeter K = integral_0^{2*pi} supportFun K theta dtheta, which equals the boundary
  perimeter of every compact convex planar body (and gives Barbier's theorem pi * w for bodies of
  constant width w).
- The answer writes less or equal pi / 2 (the obtuse case), a clear slip for >= pi / 2; we state
  the mathematically exact condition a^2 + b^2 <= c^2 (right or obtuse), which holds iff a disk
  of diameter d contains the triangle.

Asks left out:
- The least-area variant (for which the Blaschke-Lebesgue theorem applies to general bodies of
  width d, though area minimization among bodies containing a given acute triangle is more subtle),
  the second bullet (largest constant-width curve contained in a triangle), and the inside-out
  questions added later are not formalized, as the source answer only settles the least-perimeter
  containing curve and its circle case.

How the source settles it:
Proved in the affirmative. For any body K of constant width w containing {A, B, C}, projecting
onto the direction of the longest side gives w >= d, and Cauchy's formula gives
cauchyPerimeter K = pi * w >= pi * d. Equality is achieved by the Reuleaux triangle formed by the
intersection of the three closed disks of radius d centered at the endpoints of the longest edge
and the apex of the equilateral triangle erected on the same side as the third vertex. Finally, a
closed disk of diameter d contains {A, B, C} iff its center is the midpoint of the longest edge
and the third vertex lies within distance d / 2 of that midpoint, which by the parallelogram law
is equivalent to the triangle being right or obtuse.
-/

namespace OMA.S_mo_403485

/-- Standard Euclidean inner product on `ℝ^2`. -/
def dot2 (u v : Fin 2 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1

/-- Standard Euclidean norm on `ℝ^2`. -/
noncomputable def norm2 (u : Fin 2 → ℝ) : ℝ :=
  Real.sqrt (dot2 u u)

/-- Standard Euclidean distance on `ℝ^2`. -/
noncomputable def dist2 (u v : Fin 2 → ℝ) : ℝ :=
  norm2 (u - v)

/-- Unit vector in `ℝ^2` at angle `θ`. -/
noncomputable def unitVec (θ : ℝ) : Fin 2 → ℝ
  | 0 => Real.cos θ
  | 1 => Real.sin θ

/-- Support function of a planar set `K` in direction `θ`. -/
noncomputable def supportFun (K : Set (Fin 2 → ℝ)) (θ : ℝ) : ℝ :=
  sSup ((fun x => dot2 x (unitVec θ)) '' K)

/-- A nonempty compact convex planar body of constant width `w`. -/
def IsConstantWidthBody (K : Set (Fin 2 → ℝ)) (w : ℝ) : Prop :=
  K.Nonempty ∧ IsCompact K ∧ Convex ℝ K ∧
    ∀ θ : ℝ, supportFun K θ + supportFun K (θ + Real.pi) = w

/-- Cauchy perimeter of a compact convex planar body `K`. -/
noncomputable def cauchyPerimeter (K : Set (Fin 2 → ℝ)) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), supportFun K θ

/-- Longest side length of the triangle with vertices `A`, `B`, `C`. -/
noncomputable def longestSide (A B C : Fin 2 → ℝ) : ℝ :=
  max (dist2 A B) (max (dist2 B C) (dist2 C A))

/-- Closed Euclidean disk with center `O` and diameter (width) `w`. -/
def closedDisk (O : Fin 2 → ℝ) (w : ℝ) : Set (Fin 2 → ℝ) :=
  { x | dist2 x O ≤ w / 2 }

/-- A triangle `A B C` is right or obtuse (some angle is `≥ π / 2`). -/
def IsRightOrObtuse (A B C : Fin 2 → ℝ) : Prop :=
  dist2 A B ^ 2 + dist2 A C ^ 2 ≤ dist2 B C ^ 2 ∨
  dist2 B A ^ 2 + dist2 B C ^ 2 ≤ dist2 A C ^ 2 ∨
  dist2 C A ^ 2 + dist2 C B ^ 2 ≤ dist2 A B ^ 2

theorem main :
    ∀ (A B C : Fin 2 → ℝ),
      let d := longestSide A B C;
      (∀ (K : Set (Fin 2 → ℝ)) (w : ℝ),
        IsConstantWidthBody K w →
        convexHull ℝ ({A, B, C} : Set (Fin 2 → ℝ)) ⊆ K →
        d ≤ w ∧ Real.pi * d ≤ cauchyPerimeter K) ∧
      (∃ (K : Set (Fin 2 → ℝ)),
        IsConstantWidthBody K d ∧
        convexHull ℝ ({A, B, C} : Set (Fin 2 → ℝ)) ⊆ K ∧
        cauchyPerimeter K = Real.pi * d) ∧
      ((∃ (O : Fin 2 → ℝ),
        IsConstantWidthBody (closedDisk O d) d ∧
        convexHull ℝ ({A, B, C} : Set (Fin 2 → ℝ)) ⊆ closedDisk O d) ↔
        IsRightOrObtuse A B C) := by
  sorry

end OMA.S_mo_403485
