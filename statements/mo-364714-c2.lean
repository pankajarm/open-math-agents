-- corrects: mo-364714
import Mathlib

/-!
# Dimensions of the intersection of 8 quadrics

Source: https://mathoverflow.net/questions/364714
Credit: @pankajarm

The source fixes unit vectors e_1, e_2, e_3 in real three-space, lets P_i = I - e_i e_i^T be the
projection onto the plane orthogonal to e_i, and considers, for given q_1, q_2, q_3, the system in
the unknowns k (a real number) and u, v (vectors), subject to e_i ⋅ u ≠ 0 for i = 1, 2, 3:

  u ⋅ v = 0,   ‖u‖ = 1,   k (e_i × u) + (e_i ⋅ u) P_i v - (e_i ⋅ u) q_i = 0  for i = 1, 2, 3.

It asks whether some choice of the q_i gives the system more than one solution (k, u, v), or, in
its other wording, whether the map (k, u, v) ↦ (q_1, q_2, q_3), q_i = k (e_i × u)/(e_i ⋅ u) + P_i v,
is injective.

The answer is yes, the map is never injective, and not only because of a sign. The theorem below
says: for every choice of the three unit vectors there are q_1, q_2, q_3 for which
* infinitely many vectors u occur in a solution (k, u, v) of the system, and
* there are two solutions (k, u, v) and (k', u', v') with u' ≠ u and u' ≠ -u.
(The proof takes q_i = 0, where (0, u, 0) is a solution for every unit vector u with e_i ⋅ u ≠ 0.)

What the former edition got wrong. It asked only for two distinct triples that solve the system.
Every equation of the system is unchanged when u is replaced by -u (both e_i × u and e_i ⋅ u change
sign), so whenever (k, u, v) is a solution, (k, -u, v) is a different one. The former statement is
therefore true for a reason that says nothing about the system: it holds for every q that admits a
solution at all, and it leaves open whether the solution is unique up to that sign, which is what
the count of 8 equations in 7 unknowns in the source is about. This edition rules that out too.

Conventions. Vectors are functions Fin 3 → ℝ, the dot product is `dotProduct` (written ⬝ᵥ), the
cross product is `crossProduct` (written ⨯₃). ‖e_i‖ = 1 and ‖u‖ = 1 are written e_i ⬝ᵥ e_i = 1 and
u ⬝ᵥ u = 1, which is the same for real vectors. P_i v is written v - (e_i ⬝ᵥ v) • e_i. The side
condition e_i ⋅ u ≠ 0 is part of `IsSolution`.

Scope. The theorem holds for all unit vectors e_1, e_2, e_3, with no condition on their position
(they may be dependent or equal; the source imposes none). The solutions exhibited have k = 0, the
degenerate case in which v = 0 gives zero data for every admissible u. The case k ≠ 0 is not part
of this theorem; it has a written answer by PythonProgrammer77, described below. The source's
remarks that the system has no solution when e_i ⋅ q_i ≠ 0 and that the equations amount to 8
quadrics are background and are not restated.

Earlier work. PythonProgrammer77 answered the question in a comment on upstream review issue
#197651 (2026-12-27, 12:50 UTC), with files in research/mo-364714 of
github.com/PythonProgrammer77/open-math-agents (commit a919076cd6a2, "When three projected
measurements determine the direction"). That answer already names both the sign change u ↦ -u and
the k = 0 degeneracy used in this edition, and gives a written classification for k ≠ 0 up to sign:
the map is injective exactly when the three lines ℝ e_i are distinct and lie in one plane, and
otherwise there are collisions at the same positive k. Its Lean file ProjectedDirections.lean
checks the identity (e ⋅ w)(e × u) - (e ⋅ u)(e × w) = -P_e (u × w) for unit e and two solutions of
an explicit rational example with k > 0 on the coordinate axes; the classification itself is a
written proof there. That Lean example already answers the displayed question (explicit data
with two solutions), with k > 0. This edition claims only the Lean statement and proof of non-injectivity
through the k = 0 degeneracy for every choice of e_1, e_2, e_3; the observation of that
degeneracy is his.
-/

namespace OMA.S_mo_364714_c2

open scoped Matrix

/-- Vectors of real three-space. -/
abbrev Vec := Fin 3 → ℝ

/-- `(k, u, v)` solves the system of the source for the data `e`, `q`: `u ⋅ v = 0`, `‖u‖ = 1`, and
for each `i` both `e_i ⋅ u ≠ 0` and
`k (e_i × u) + (e_i ⋅ u) P_i v - (e_i ⋅ u) q_i = 0`, where `P_i v = v - (e_i ⋅ v) e_i`. -/
def IsSolution (e q : Fin 3 → Vec) (k : ℝ) (u v : Vec) : Prop :=
  u ⬝ᵥ v = 0 ∧ u ⬝ᵥ u = 1 ∧
    ∀ i, e i ⬝ᵥ u ≠ 0 ∧
      k • (e i ⨯₃ u) + (e i ⬝ᵥ u) • (v - (e i ⬝ᵥ v) • e i) - (e i ⬝ᵥ u) • q i = 0

theorem main : ∀ e : Fin 3 → Vec, (∀ i, e i ⬝ᵥ e i = 1) →
    ∃ q : Fin 3 → Vec,
      {u : Vec | ∃ (k : ℝ) (v : Vec), IsSolution e q k u v}.Infinite ∧
      ∃ (k k' : ℝ) (u u' v v' : Vec),
        IsSolution e q k u v ∧ IsSolution e q k' u' v' ∧ u' ≠ u ∧ u' ≠ -u := by
  sorry

end OMA.S_mo_364714_c2
