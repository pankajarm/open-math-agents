import OMAStatements.S_mo_135308
import Mathlib

namespace OMA.W248

open scoped ContDiff

abbrev GG := Equiv.Perm (Fin 3)

instance instTopGG : TopologicalSpace GG := ⊥
instance instDiscGG : DiscreteTopology GG := ⟨rfl⟩

noncomputable instance instChGG : ChartedSpace (Fin 0 → ℝ) GG := ChartedSpace.ofDiscreteTopology
noncomputable instance instChM : ChartedSpace (Fin 0 → ℝ) (Fin 3) := ChartedSpace.ofDiscreteTopology

instance instManGG : IsManifold (modelWithCornersSelf ℝ (Fin 0 → ℝ)) ∞ GG :=
  IsManifold.of_discreteTopology _
instance instManM : IsManifold (modelWithCornersSelf ℝ (Fin 0 → ℝ)) ∞ (Fin 3) :=
  IsManifold.of_discreteTopology _

instance instLieGG : LieGroup (modelWithCornersSelf ℝ (Fin 0 → ℝ)) ∞ GG where
  contMDiff_mul := contMDiff_of_discreteTopology
  contMDiff_inv := contMDiff_of_discreteTopology

end OMA.W248

open OMA.W248 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_135308.main) := by
  intro h
  have key := h 0 0 GG (Fin 3) contMDiff_of_discreteTopology ?_
    (MulAction.stabilizer GG (2 : Fin 3)) (isClosed_discrete _) ?_ 2 ?_
  · simp at key
  · refine ⟨fun x => chartAt (Fin 0 → ℝ) x, fun x => ⟨mem_chart_source _ x, ?_⟩, ?_⟩
    · exact IsManifold.chart_mem_maximalAtlas x
    · intro g x y z _ _
      have : (fderiv ℝ (fun u => chartAt (Fin 0 → ℝ) y (g • (chartAt (Fin 0 → ℝ) x).symm u))
          (chartAt (Fin 0 → ℝ) x z)).toLinearMap = LinearMap.id := Subsingleton.elim _ _
      rw [this, LinearMap.det_id]
      exact one_pos
  · intro hb
    have hs : Equiv.swap (0 : Fin 3) 1 ∈ MulAction.stabilizer GG (2 : Fin 3) := by
      rw [MulAction.mem_stabilizer_iff]; decide
    rw [hb, Subgroup.mem_bot] at hs
    exact absurd hs (by decide)
  · refine ⟨1, fun k => ?_⟩
    simp [MulAction.mem_stabilizer_iff]
