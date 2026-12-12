import OMAStatements.S_mo_313633
import Mathlib
-- Credit: @pankajarm
-- Lift via Mathlib's Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete.

open scoped TensorProduct
open Algebra.TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_313633.main := by
  intro R A H _ _ _ _ _ _ _
  letI : Algebra (PowerSeries R) R := OMA.S_mo_313633.centerAlgebra R
  letI : Algebra (PowerSeries R) (PowerSeries (OMA.S_mo_313633.CentralFiber R A)) :=
    OMA.S_mo_313633.discAlgebra R (OMA.S_mo_313633.CentralFiber R A)
  intro e
  refine ⟨inferInstance, ?_⟩
  set B := OMA.S_mo_313633.CentralFiber R A with hB
  let I : Ideal (PowerSeries B) := Ideal.span {PowerSeries.X}
  have hmemI : ∀ x : PowerSeries B, x ∈ I ↔ PowerSeries.constantCoeff x = 0 := by
    intro x
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
  let f0 : B →ₐ[PowerSeries R] PowerSeries B ⧸ I :=
    { toRingHom := (Ideal.Quotient.mk I).comp PowerSeries.C
      commutes' := by
        intro s
        rw [IsScalarTower.algebraMap_apply (PowerSeries R) (PowerSeries B) (PowerSeries B ⧸ I)]
        show Ideal.Quotient.mk I (PowerSeries.C (algebraMap (PowerSeries R) B s)) =
          Ideal.Quotient.mk I (algebraMap (PowerSeries R) (PowerSeries B) s)
        rw [Ideal.Quotient.eq, hmemI]
        rw [map_sub, PowerSeries.constantCoeff_C]
        show _ - PowerSeries.constantCoeff (PowerSeries.map (algebraMap R B) s) = 0
        rw [sub_eq_zero, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
          PowerSeries.coeff_zero_eq_constantCoeff_apply]
        rfl }
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete
    (R := PowerSeries R) (A := A) (S := PowerSeries B) (I := I)
    (f0.comp (includeRight : A →ₐ[PowerSeries R] B))
  have hg0 : ∀ a : A, PowerSeries.constantCoeff (g a) = (includeRight : A →ₐ[PowerSeries R] B) a := by
    intro a
    have h1 := congrArg (fun φ => φ a) hg
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at h1
    change Ideal.Quotient.mk I (g a) = Ideal.Quotient.mk I (PowerSeries.C _) at h1
    rw [Ideal.Quotient.eq, hmemI, map_sub, PowerSeries.constantCoeff_C, sub_eq_zero] at h1
    exact h1
  letI : Algebra A (PowerSeries B) := g.toRingHom.toAlgebra
  haveI : IsScalarTower (PowerSeries R) A (PowerSeries B) :=
    IsScalarTower.of_algebraMap_eq (fun s => (g.commutes s).symm)
  haveI : IsScalarTower (PowerSeries R) (PowerSeries R) (PowerSeries B) :=
    IsScalarTower.of_algebraMap_eq (fun x => by rw [Algebra.algebraMap_self, RingHom.id_apply])
  let cA := Algebra.TensorProduct.cancelBaseChange (PowerSeries R) A (PowerSeries B)
    (PowerSeries B) A
  let cH := Algebra.TensorProduct.cancelBaseChange (PowerSeries R) A (PowerSeries B)
    (PowerSeries B) H
  let mid := Algebra.TensorProduct.congr
    (AlgEquiv.refl : PowerSeries B ≃ₐ[PowerSeries B] PowerSeries B) e
  refine ⟨g, cA.symm.trans (mid.trans cH), hg0, ?_⟩
  intro a
  have key : ∀ x : A ⊗[PowerSeries R] H, cH (1 ⊗ₜ x) =
      Algebra.TensorProduct.map g (AlgHom.id (PowerSeries R) H) x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero]
    | tmul a' h =>
      rw [Algebra.TensorProduct.cancelBaseChange_tmul, Algebra.TensorProduct.map_tmul]
      congr 1
      show g a' * 1 = g a'
      rw [mul_one]
    | add x y hx hy => rw [TensorProduct.tmul_add, map_add, hx, hy, map_add]
  rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, Algebra.TensorProduct.cancelBaseChange_symm_tmul]
  rw [← key]
  rfl
