-- corrects: mo-281844
import Mathlib

/-!
Source: https://mathoverflow.net/questions/281844
Credit: corrected version by @pankajarm (former edition by @AndrewG179).

The earlier statement asked whether every continuous lift starting at the identity on
a trivial real line bundle induces a homeomorphism. The disproof collapses the fibres
at time one. The question asks for a bundle lift that gives homotopy invariance.

Stated here: let p : E → B be a continuous projection with local trivializations
of typical fibre F and a locally finite partition of unity on B subordinate to
their base sets. For arbitrary X and a homotopy H from f to g, the pullback PB p f
has the subspace topology on the pairs (x,e) with p(e) = f(x). There is a continuous
lift L on PB p f × [0,1] starting at e and projecting to H(x,t). The induced map
((x,e),t) ↦ ((x,t),L((x,e),t)) is a homeomorphism onto PB p H. At time one the
same lift gives a homeomorphism from PB p f to PB p g over X.

Not stated here: the assertion that an arbitrarily chosen continuous lift is
invertible. The construction chooses the lift and supplies its continuous inverse.
The question concerns plain topological bundles, so no structure group is fixed.

Earlier work. Albrecht Dold, Partitions of unity in the theory of fibrations,
Annals of Mathematics 78 (1963), 223–255, Theorem 7.8 and Corollary 7.10,
gives covering homotopy and invariance for numerable principal bundles.
Tammo tom Dieck, Algebraic Topology (2008), Theorems 14.3.1–14.3.2,
gives the product and endpoint isomorphisms for numerable locally trivial bundles.
@AndrewG179 #175279 (2026-12-01) supplied the parent statement and collapse
disproof. @nlhoahiep #239590 (2026-12-09) shortened the disproof.
@adamwoodland-personal #333705 (2026-12-22) included the same parent argument
in a batch. @Tachy #197334 (2026-12-05) reported the missing bundle condition,
confirmed by @sassmama27 and @CydeWeys. The maintainer review of 2026-12-13
identifies the missing homotopy invariance theorem.
In Lean, the TauCeti library (github.com/TauCetiProject/TauCeti, commit f21b3a6cc6d7,
2026-11-05, TauCeti/Topology/Homotopy/HurewiczFibration/LocallyTrivial.lean) proves
`isHurewiczFibration_of_partitionOfUnity_trivialization`: a projection with local trivializations
and a subordinate partition of unity is a Hurewicz fibration, which gives a continuous lift of the
homotopy. The homeomorphism onto PB p H and the homeomorphism from PB p f to PB p g, with a lift
chosen so that the inverse is continuous, are not stated there.
The mathematics is published. Only this Lean statement and its Lean proof are claimed.
-/

namespace OMA.S_mo_281844_c2

abbrev PB {X B E : Type*} (p : E → B) (f : X → B) :=
  {z : X × E // p z.2 = f z.1}

theorem main : ∀ (X B E F ι : Type)
    [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace E] [TopologicalSpace F]
    (p : C(E, B)) (chart : ι → Bundle.Trivialization F p) (u : PartitionOfUnity ι B)
    (_ : u.IsSubordinate fun i => (chart i).baseSet)
    (f g : C(X, B)) (H : C(X × unitInterval, B)),
    (∀ x, H (x, 0) = f x) → (∀ x, H (x, 1) = g x) →
    ∃ (L : C(PB p f × unitInterval, E))
      (θ : PB p f × unitInterval ≃ₜ PB p H)
      (φ : PB p f ≃ₜ PB p g),
      (∀ z, L (z, 0) = z.val.2) ∧
      (∀ z, p (L z) = H (z.1.val.1, z.2)) ∧
      (∀ z, (θ z).val = ((z.1.val.1, z.2), L z)) ∧
      (∀ z, (φ z).val = (z.val.1, L (z, 1))) := by
  sorry

end OMA.S_mo_281844_c2
