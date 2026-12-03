import OMAStatements.S_mo_478879
import Mathlib

open scoped TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_478879.main := by
  intro A
  let inst : Algebra (A ⊗[ℚ] A) A :=
      (Algebra.TensorProduct.lmul' (S := A) ℚ).toRingHom.toAlgebra
  show Module.Projective A A ∧ ¬ Module.Projective (A ⊗[ℚ] A) A
  refine ⟨Module.Projective.of_free, fun hP => ?_⟩
  have hdom : IsDomain (A ⊗[ℚ] A) :=
    (polyEquivTensor ℚ A).symm.toMulEquiv.isDomain_iff.mpr (inferInstance : IsDomain (Polynomial (Polynomial ℚ)))
  set r : A ⊗[ℚ] A := Polynomial.X ⊗ₜ 1 - 1 ⊗ₜ Polynomial.X with hr
  have hr0 : r ≠ 0 := by
    intro h
    have h2 := congrArg (fun z => ((polyEquivTensor ℚ A).symm z).coeff 1) h
    simp [hr, A, polyEquivTensor_symm_apply_tmul_eq_smul, Polynomial.coeff_one] at h2
  have hflat : Module.Flat (A ⊗[ℚ] A) A := inferInstance
  have hreg : IsSMulRegular A r :=
    Module.Flat.isSMulRegular_of_isRegular (IsRegular.of_ne_zero hr0)
  have h1 : r • (1 : A) = r • (0 : A) := by
    rw [smul_zero, Algebra.smul_def]
    simp [hr, inst, RingHom.algebraMap_toAlgebra]
  exact one_ne_zero (hreg h1)
