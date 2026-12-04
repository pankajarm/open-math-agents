import OMAStatements.S_mo_326694
import Mathlib

open InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_326694.main := by
  intro E _ _ _ f u B hB hD
  have key : ∀ x y : E, inner ℝ
      ((ContinuousLinearMap.id ℝ E +
        (OMA.S_mo_326694.energyRiesz E).symm.toContinuousLinearMap.comp B) x) y
      = inner ℝ x y + B x y := by
    intro x y
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, inner_add_left]
    congr 1
    exact InnerProductSpace.toDual_symm_apply
  intro A
  refine ⟨?_, ?_, key, ?_⟩
  · have h := ((OMA.S_mo_326694.energyRiesz E).symm.toContinuousLinearMap.hasFDerivAt).comp u hD
    have hA : A = (OMA.S_mo_326694.energyRiesz E).symm.toContinuousLinearMap.comp
        ((OMA.S_mo_326694.energyRiesz E).toContinuousLinearMap + B) := by
      ext x
      simp [A]
    rw [hA]
    exact h
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    change inner ℝ (A x) y = inner ℝ x (A y)
    rw [key, ← real_inner_comm x (A y), key, hB, real_inner_comm]
  · intro F _ _ _ J M hJ
    ext x
    apply ext_inner_right ℝ
    intro y
    rw [key]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, inner_add_left, ContinuousLinearMap.adjoint_inner_left, hJ]
