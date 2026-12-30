-- corrects: mo-472185
import Mathlib

/-!
Source: https://mathoverflow.net/questions/472185
Credit: corrected version by @pankajarm (former edition by @Toolbloxindex).

The former edition established an example with two congruent polyhedral solids
and no congruent convex cut. It omitted connectedness. In its pyramid the
pieces meet along an axis within each piece, with disconnected interiors.

Stated here: a convex polyhedral solid in Euclidean three-space admits a cut
into two congruent nonconvex polyhedral solids, each connected with connected
interior, and admits no cut into two congruent convex sets with nonempty
interiors. A convex polytope is a bounded intersection of finitely many closed
half-spaces having nonempty interior. A polyhedral solid is a finite union of
these. A cut covers the solid with disjoint interiors, allowing shared boundary.
Congruence uses an ambient isometry, including reflections.

Not stated here: the optional variants on higher dimensions and more than two
pieces, a classification of the examples, or the planar question on the number
of sides. The existence question for two pieces in three dimensions is the target.

Earlier work. Nandakumar R asked the question on MathOverflow. Wolfgang
(comment 1241189) suggested a truncated prism and the author replied in comment
1241302. Noam D. Elkies gave a planar example in answer 370565 to MO 370302.
@journeyseeker29-dotcom gave the earlier statement in PRs #131022 and #147225
on 2026-11-30. @Toolbloxindex gave the pyramid and the convex-cut obstruction
in PR #190075 on 2026-12-04. @CydeWeys reported the omission in issue #235446
on 2026-12-09. @Cameron-Lyons on 2026-12-17 explained the connectedness of
the original pieces and published the modification using a central prism and
two rotated cuts to connect the interiors. @eltociear confirmed the omission
on 2026-12-25. The geometric construction is already published there. Only
the corrected Lean statement and its Lean proof are claimed here.
-/

namespace OMA.S_mo_472185_c2

abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- A bounded intersection of finitely many closed half-spaces, with interior. -/
def Polytope (P : Set Space) : Prop :=
  Bornology.IsBounded P ∧ (interior P).Nonempty ∧
    ∃ (ι : Type) (_ : Finite ι) (f : ι → Space →L[ℝ] ℝ) (b : ι → ℝ),
      P = {p | ∀ i, f i p ≤ b i}

/-- A finite union of full dimensional convex polytopes. -/
def Solid (P : Set Space) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (C : ι → Set Space), (∀ i, Polytope (C i)) ∧ P = ⋃ i, C i

def Cut (P A B : Set Space) : Prop :=
  P = A ∪ B ∧ Disjoint (interior A) (interior B) ∧
    ∃ e : Space ≃ᵢ Space, e '' A = B

theorem main : ∃ P : Set Space, Polytope P ∧
    (∃ A B : Set Space, Solid A ∧ Solid B ∧ IsConnected A ∧ IsConnected B ∧
      IsConnected (interior A) ∧ IsConnected (interior B) ∧
      ¬ Convex ℝ A ∧ ¬ Convex ℝ B ∧ Cut P A B) ∧
    ¬ ∃ A B : Set Space, Convex ℝ A ∧ Convex ℝ B ∧
      (interior A).Nonempty ∧ (interior B).Nonempty ∧ Cut P A B := by
  sorry

end OMA.S_mo_472185_c2
