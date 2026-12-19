import OMAStatements.S_mo_311391
import Mathlib

namespace OMA.W3005.E

open CategoryTheory Opposite Pretriangulated Limits
open CategoryTheory.Pretriangulated.Opposite

universe w v₁ u₁

theorem gen {𝒜 : Type u₁} [Category.{v₁} 𝒜] [Abelian 𝒜] {_ : HasDerivedCategory.{w} 𝒜}
    {A B : 𝒜} (d : A ⟶ B) (O : 𝒜) :
    let T := DerivedCategory.Q.mapTriangle.obj
      (CochainComplex.mappingCone.triangle ((CochainComplex.singleFunctor 𝒜 0).map d))
    let U := (triangleOpEquivalence _).functor.obj (op T)
    let F := preadditiveYoneda.obj ((DerivedCategory.singleFunctor 𝒜 0).obj O)
    T ∈ distTriang _ ∧
      Mono ((F.shift (0 : ℤ)).map U.mor₁) ∧
      ∀ n : ℤ, (F.homologySequenceComposableArrows₅ U n (n + 1) rfl).Exact := by
  intro T U F
  have hT : T ∈ distTriang _ := DerivedCategory.mappingCone_triangle_distinguished _
  have hU : U ∈ distTriang _ := op_distinguished T hT
  refine ⟨hT, ?_, fun n => F.homologySequenceComposableArrows₅_exact U hU n (n + 1) rfl⟩
  rw [F.homologySequence_mono_shift_map_mor₁_iff U hU (-1) 0 (by norm_num)]
  apply IsZero.eq_of_src
  have hO : ((DerivedCategory.singleFunctor 𝒜 0).obj O).IsGE 0 := inferInstance
  have hO' : DerivedCategory.TStructure.t.IsGE
      (((DerivedCategory.singleFunctor 𝒜 0).obj O)⟦(-1 : ℤ)⟧) 1 :=
    DerivedCategory.TStructure.t.isGE_shift _ 0 (-1) 1 (by norm_num)
  have hX : DerivedCategory.TStructure.t.IsLE T.obj₁ 0 := by
    change (DerivedCategory.Q.obj ((CochainComplex.singleFunctor 𝒜 0).obj A)).IsLE 0
    infer_instance
  have hs : Subsingleton (T.obj₁ ⟶ ((DerivedCategory.singleFunctor 𝒜 0).obj O)⟦(-1 : ℤ)⟧) :=
    ⟨fun a b => (DerivedCategory.TStructure.t.zero a 0 1).trans
      (DerivedCategory.TStructure.t.zero b 0 1).symm⟩
  exact @AddCommGrpCat.isZero_of_subsingleton _ hs

end OMA.W3005.E

theorem OMA.W3005.aux.{u} : type_of% @OMA.S_mo_311391.main.{u} := by
  intro C Y f omegaY omegaCD d
  exact OMA.W3005.E.gen d _

theorem OMA.solution : type_of% @OMA.S_mo_311391.main := OMA.W3005.aux
