import OMAStatements.S_mo_496941_c2
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

open OMA.S_mo_496941_c2 CategoryTheory
open scoped Manifold ContDiff

private def baseMap (N : Type) [TopologicalSpace N] :
    TopCat.of (N × ℝ) ⟶ TopCat.of N := TopCat.ofHom ⟨Prod.fst, continuous_fst⟩

private def slide (N : Type) [TopologicalSpace N] (t : ℝ) :
    TopCat.Homotopy (baseMap N ≫ slice N t) (𝟙 (TopCat.of (N × ℝ))) where
  toFun p := (p.2.1, (1-(p.1:ℝ))*t + (p.1:ℝ)*p.2.2)
  continuous_toFun := by fun_prop
  map_zero_left p := by
    change (p.1, (1-(0:ℝ))*t + 0*p.2) = (p.1, t)
    simp
  map_one_left p := by
    change (p.1, (1-(1:ℝ))*t + 1*p.2) = p
    simp

private lemma sliceAfterBase (d : ℕ) (N : Type) [TopologicalSpace N] (t : ℝ) :
    (H d).map (baseMap N) ≫ (H d).map (slice N t) =
      𝟙 ((H d).obj (TopCat.of (N × ℝ))) := by
  rw [← Functor.map_comp, ← (H d).map_id]
  exact (slide N t).congr_homologyMap_singularChainComplexFunctor (AddCommGrpCat.of ℤ) d

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_496941_c2.main := by
  intro d N _ _ _ _ _ _ u hu I J
  refine ⟨contMDiff_fst, fun t => ⟨isEmbedding_prodMkLeft t,
    contMDiff_id.prodMk contMDiff_const, fun _ => rfl⟩, ?_, ?_⟩
  · intro s t hst
    rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨y, e⟩
    exact hst (congrArg Prod.snd e.symm)
  · intro x
    obtain ⟨z, hz⟩ := hu ((H d).map (baseMap N) x)
    let c (i : ℕ) := (H d).map (slice N i) u
    have push (i : ℕ) : z • c i = x := by
      change z • ((H d).map (slice N i)).hom u = x
      rw [← map_zsmul, hz]
      exact congrArg (fun f => f x) (sliceAfterBase d N i)
    refine ⟨z.natAbs, isCompact_iUnion fun i => isCompact_range (slice N (i.val : ℝ)).hom.continuous, ?_⟩
    dsimp only
    simp only [show ∀ i : ℕ, (H d).map (slice N i) u = c i from fun _ => rfl]
    have this := push 0
    have p : ∀ i, c i = c 0 := by
      intro i
      have h : (H d).map (slice N i) = (H d).map (slice N ((0:ℕ):ℝ)) := by
        have retraction : slice N i ≫ baseMap N = 𝟙 _ := rfl
        calc
          _ = (H d).map (slice N i) ≫ ((H d).map (baseMap N) ≫ (H d).map (slice N ((0:ℕ):ℝ))) := by rw [sliceAfterBase, Category.comp_id]
          _ = _ := by rw [← Category.assoc, ← Functor.map_comp, retraction, (H d).map_id, Category.id_comp]
      exact congrArg (fun f => f u) h
    simp only [p, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    obtain he | he := Int.natAbs_eq z
    · left
      rw [he] at this
      simpa only [neg_zsmul, natCast_zsmul] using this.symm
    · right
      rw [he] at this
      simpa only [neg_zsmul, natCast_zsmul] using this.symm
