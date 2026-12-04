import OMAStatements.S_mo_507140
import Mathlib

namespace OMA.W236

open OMA.S_mo_507140

instance uniqE0 : Unique (E 0) where
  default := 0
  uniq x := by
    ext i
    exact Fin.elim0 i

end OMA.W236

open Manifold in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_507140.main) := by
  intro h
  letI cs : ChartedSpace (OMA.S_mo_507140.E 0) (Fin 2) := ChartedSpace.ofDiscreteTopology
  haveI im : IsManifold 𝓘(ℝ, OMA.S_mo_507140.E 0) ⊤ (Fin 2) :=
    IsManifold.of_discreteTopology _
  have hsm : OMA.S_mo_507140.SmoothAction (Equiv.Perm (Fin 2)) 0 (Fin 2) :=
    fun g => contMDiff_of_discreteTopology
  have fr : Nonempty (OMA.S_mo_507140.EquivStableFraming (Equiv.Perm (Fin 2)) 0 (Fin 2)
      (OMA.S_mo_507140.E 0 × OMA.S_mo_507140.E 0) (OMA.S_mo_507140.E 0) 1 1) :=
    ⟨{ e := fun x => ContinuousLinearEquiv.refl ℝ _
       smooth := contMDiff_of_subsingleton
       equivariant := fun g x v w => Subsingleton.elim _ _ }⟩
  obtain ⟨n, f, hf, heq⟩ := h (Equiv.Perm (Fin 2)) 0 (Fin 2) hsm
    (OMA.S_mo_507140.E 0 × OMA.S_mo_507140.E 0) (OMA.S_mo_507140.E 0) 1 1 fr
  have h1 := heq (Equiv.swap 0 1) 0
  have h2 : f 1 = f 0 := by
    have : (Equiv.swap (0 : Fin 2) 1) • (0 : Fin 2) = 1 := by decide
    rw [← this, h1]
    simp
  have := hf.isEmbedding.injective h2
  exact absurd this (by decide)
