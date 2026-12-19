import OMAStatements.S_mo_23448
import Mathlib
-- Credit: @pankajarm
open CategoryTheory HomologicalComplex TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_23448.main := by
  intro k _ _
  refine ⟨?_, ?_⟩
  · intro S T h h' φ n
    have key : OMA.S_mo_23448.connection h n ≫ homologyMap φ.τ₁ (n+1) =
        homologyMap φ.τ₃ n ≫ OMA.S_mo_23448.connection h' n :=
      HomologicalComplex.HomologySequence.δ_naturality φ h h' n (n+1) rfl
    refine ⟨key, ?_⟩
    intro x y hxy hx
    subst hxy
    have := congrArg (fun f => f x) (congrArg ModuleCat.Hom.hom key)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
    rw [← this]
    simp only [hx, map_zero]
  · intro A L _ _ _ _ _ _ _ _
    have : Algebra.FormallyEtale A L :=
      Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors A)
    refine ⟨KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k A L, fun a => ?_⟩
    rw [← KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap k A L a]
    simp
