-- corrects: mo-78205
import Mathlib

/-!
# Axis-parallel ellipsoids through points on the axes with given outer normals

Source: https://mathoverflow.net/questions/78205
Credit: @pankajarm

What the source asks. Take `x, y > 0`, a unit vector `u = (u₁, u₂)` attached to the point
`(x, 0)` and a unit vector `v = (v₁, v₂)` attached to `(0, y)`. If `u` and `v` are "nice" (`v`
lies "between" `(u₁, u₂)` and `(-u₁, u₂)` "in the appropriate sense": in their convex hull if
`u₂ > 0`, outside of it if `u₂ < 0`, and `v₁ > 0` if `u₂ = 0`), then there is a unique ellipse
with axes parallel to the coordinate axes that passes through the two points and has `u` and
`v` as outer unit normals there. The poster adds "(I think.)" and asks for a generalization to
higher dimensions.

What is stated here.
1. The planar claim is false as it stands: there are `x, y > 0` and nice unit vectors `u, v`
   for which no such ellipse exists. (The proof uses `x = y = 1`, `u = (3/5, 4/5)`,
   `v = (0, 1)`, where `v` lies strictly between `(3/5, 4/5)` and `(-3/5, 4/5)`. The right
   condition has to involve `x` and `y`.)
2. The correct planar condition. There is a unique such ellipse if and only if, with
   `α = x u₁ - y u₂` and `β = y v₂ - x v₁`, one has `α > 0`, `β > 0`, `α v₁ < β u₁` and
   `β u₂ < α v₂`.
3. Every dimension `n ≥ 2`. Given `x₁, ..., xₙ > 0` and unit vectors `u¹, ..., uⁿ`, there is an
   axis-parallel ellipsoid through the points `xᵢ eᵢ` with outer unit normal `uⁱ` at `xᵢ eᵢ` if
   and only if `Compatible x u` holds, a finite list of polynomial equations and strict
   inequalities in the data.
4. In every dimension `n ≥ 2` there is at most one such ellipsoid, for any data. So the
   condition of 3 is also the condition for a unique ellipsoid.

Why an edition. The former edition states that the ellipsoid exists exactly when a linear system
in further unknowns is solvable, which only completes the square. It gives no condition on the
points and normals, does not mention uniqueness and does not decide the planar claim (review
issue 224226 by CydeWeys, 2026-12-07, which reports the defect and gives no corrected answer).

Conventions and reading choices.
* An axis-parallel ellipsoid is given by its semi-axes `a j > 0` and its centre `c`, as the set
  of `z` with `∑ j, (z j - c j) ^ 2 / a j ^ 2 = 1`. The centre is free, as in the source. The
  pair `(a, c)` is determined by the set, and uniqueness here is uniqueness of the pair.
* The gradient of the left side at `p` is `2 (p j - c j) / a j ^ 2`, so the outer unit normal at
  `p` is the unit vector that is a positive multiple of `(p j - c j) / a j ^ 2`.
* "In the convex hull" of two unit vectors is read, for a unit vector `v`, as "in the cone they
  span"; the hull itself is a segment and contains no other unit vector. The three clauses of
  `Nice` are otherwise the source's words. The data of the proof of 1 fall under the first
  clause, so the wording of the other two plays no role.
* In dimension 1 the "ellipsoid" is a pair of points and uniqueness fails, so `n ≥ 2`.

Earlier work. The question has no answer on MathOverflow, and its two comments ask for the
motivation and link to the related question 78204. Earlier edition by @AndrewG179: upstream batch
PR 172384 (opened 2026-12-01, merged 2026-12-02; its mo-78205 files did not land on main) has a Lean
statement with proof of an if-and-only-if condition for a unique axis-parallel ellipsoid through two
points `p, q` of `ℝⁿ` with `p i ≠ q i` for every `i` and with given outer unit normals there. For
`n = 2`, `p = (x, 0)` and `q = (0, y)` it gives the planar condition of 2, which is therefore theirs.
What this edition adds is the counterexample of 1, and the condition of 3 and the uniqueness of 4
for `n` points on the `n` axes.
-/

namespace OMA.S_mo_78205_c2

open Finset

/-- The point `x i • e i` on the `i`-th coordinate axis. -/
def axisPoint {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : Fin n → ℝ := Pi.single i (x i)

/-- `p` lies on the axis-parallel ellipsoid with semi-axes `a` and centre `c`. -/
def OnEllipsoid {n : ℕ} (a c p : Fin n → ℝ) : Prop :=
  ∑ j, (p j - c j) ^ 2 / a j ^ 2 = 1

/-- `w` is the outer unit normal at the point `p` of the ellipsoid with semi-axes `a` and
centre `c`: a unit vector that is a positive multiple of the gradient. -/
def IsOuterUnitNormal {n : ℕ} (a c p w : Fin n → ℝ) : Prop :=
  ∑ j, w j ^ 2 = 1 ∧ ∃ t : ℝ, 0 < t ∧ ∀ j, t * w j = (p j - c j) / a j ^ 2

/-- `E = (a, c)` is an axis-parallel ellipsoid that passes through every point `x i • e i` and
has the outer unit normal `u i` there. -/
def Fits {n : ℕ} (x : Fin n → ℝ) (u : Fin n → Fin n → ℝ)
    (E : (Fin n → ℝ) × (Fin n → ℝ)) : Prop :=
  (∀ j, 0 < E.1 j) ∧
    ∀ i, OnEllipsoid E.1 E.2 (axisPoint x i) ∧ IsOuterUnitNormal E.1 E.2 (axisPoint x i) (u i)

/-- The source's condition on the two normals in the plane. -/
def Nice (u v : Fin 2 → ℝ) : Prop :=
  (0 < u 1 → ∃ p q : ℝ, 0 ≤ p ∧ 0 ≤ q ∧ v = p • u + q • ![-u 0, u 1]) ∧
  (u 1 < 0 → ¬ ∃ p q : ℝ, 0 ≤ p ∧ 0 ≤ q ∧ v = p • u + q • ![-u 0, u 1]) ∧
  (u 1 = 0 → 0 < v 0)

/-- The inner product of `u i` with `x i • e i - x k • e k`. It is positive when the `k`-th point
lies strictly on the inner side of the prescribed tangent hyperplane at the `i`-th point. -/
def gap {n : ℕ} (x : Fin n → ℝ) (u : Fin n → Fin n → ℝ) (i k : Fin n) : ℝ :=
  x i * u i i - x k * u i k

/-- The compatibility condition on the points and normals in dimension `n`:
* every prescribed tangent hyperplane has the other points strictly on its inner side;
* a strict inequality for every ordered pair of indices (it makes the semi-axes real);
* the `j`-th components of the normals at all points off the `j`-th axis agree after the
  rescaling given by the gaps;
* these rescalings are consistent on triples.
For `n = 2` the last two clauses hold for all data. -/
def Compatible {n : ℕ} (x : Fin n → ℝ) (u : Fin n → Fin n → ℝ) : Prop :=
  (∀ i k, i ≠ k → 0 < gap x u i k) ∧
  (∀ i k, i ≠ k → gap x u i k * u k i < gap x u k i * u i i) ∧
  (∀ i j k, i ≠ j → k ≠ j → gap x u k i * u i j = gap x u i k * u k j) ∧
  (∀ i j k, gap x u i j * gap x u j k * gap x u k i = gap x u j i * gap x u k j * gap x u i k)

/-- The planar claim of the source fails, the exact planar condition, the exact condition in
every dimension `n ≥ 2`, and uniqueness in every dimension `n ≥ 2`. -/
theorem main :
    (∃ x y : ℝ, ∃ u v : Fin 2 → ℝ, 0 < x ∧ 0 < y ∧ ∑ j, u j ^ 2 = 1 ∧ ∑ j, v j ^ 2 = 1 ∧
      Nice u v ∧ ¬ ∃ E, Fits ![x, y] ![u, v] E) ∧
    (∀ x y : ℝ, ∀ u v : Fin 2 → ℝ, 0 < x → 0 < y → ∑ j, u j ^ 2 = 1 → ∑ j, v j ^ 2 = 1 →
      ((∃! E, Fits ![x, y] ![u, v] E) ↔
        0 < x * u 0 - y * u 1 ∧ 0 < y * v 1 - x * v 0 ∧
        (x * u 0 - y * u 1) * v 0 < (y * v 1 - x * v 0) * u 0 ∧
        (y * v 1 - x * v 0) * u 1 < (x * u 0 - y * u 1) * v 1)) ∧
    (∀ n : ℕ, 2 ≤ n → ∀ (x : Fin n → ℝ) (u : Fin n → Fin n → ℝ),
      (∀ i, 0 < x i) → (∀ i, ∑ j, u i j ^ 2 = 1) →
      ((∃ E, Fits x u E) ↔ Compatible x u)) ∧
    (∀ n : ℕ, 2 ≤ n → ∀ (x : Fin n → ℝ) (u : Fin n → Fin n → ℝ),
      (∀ i, 0 < x i) → ∀ E E', Fits x u E → Fits x u E' → E = E') := by sorry

end OMA.S_mo_78205_c2
