import OMAStatements.S_mo_290316
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_290316.main := by
  intro A B _ _ f
  refine ⟨MonoidAlgebra.mapDomainAlgHom ℤ ℤ f, ?_, ?_⟩
  · intro a
    simp [MonoidAlgebra.of_apply]
  · have h : (((MonoidAlgebra.lift ℤ ℤ B (1 : B →* ℤ)).comp (MonoidAlgebra.mapDomainAlgHom ℤ ℤ f) : MonoidAlgebra ℤ A →ₐ[ℤ] ℤ) : MonoidAlgebra ℤ A →+* ℤ) =
        ((MonoidAlgebra.lift ℤ ℤ A (1 : A →* ℤ) : MonoidAlgebra ℤ A →ₐ[ℤ] ℤ) : MonoidAlgebra ℤ A →+* ℤ) := by
      refine MonoidAlgebra.ringHom_ext (fun r => ?_) (fun a => ?_)
      · simp
      · simp
    exact AlgHom.ext fun x => RingHom.congr_fun h x
