import OMAStatements.S_mo_142591_c2
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_142591_c2.main := by
  intro A B K L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pb
  have : Module.Free A B := Module.Free.of_basis pb.basis
  have := IsIntegralClosure.isLocalization A K L B
  classical
  set x := pb.gen with hx
  let b' : Module.Basis (Fin pb.dim) K L :=
    pb.basis.localizationLocalization K (nonZeroDivisors A) L
  let pb' : PowerBasis K L :=
    { gen := algebraMap B L x
      dim := pb.dim
      basis := b'
      basis_eq_pow := by
        intro i
        simp [b', Module.Basis.localizationLocalization_apply, pb.basis_eq_pow, hx] }
  have hxK : Algebra.adjoin K {algebraMap B L x} = ⊤ := pb'.adjoin_gen_eq_top
  have hAx : IsIntegral A x := pb.isIntegral_gen
  have hcond : conductor A x = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    intro b
    rw [one_mul, hx, pb.adjoin_gen_eq_top]
    exact Algebra.mem_top
  have hdiff : differentIdeal A B = Ideal.span {aeval x (derivative (minpoly A x))} := by
    have h := conductor_mul_differentIdeal A K L x hxK
    rwa [hcond, Ideal.top_mul] at h
  rw [hdiff, Ideal.spanNorm_singleton, Algebra.intNorm_eq_norm]
  have hdim : Module.finrank K L = pb.dim := pb'.finrank
  have key : Algebra.discr A pb.basis =
      (-1) ^ (pb.dim * (pb.dim - 1) / 2) * Algebra.norm A (aeval x (derivative (minpoly A x))) := by
    apply IsFractionRing.injective A K
    rw [← Algebra.discr_localizationLocalization A (Rₘ := K) (nonZeroDivisors A) L pb.basis]
    have h1 := Algebra.discr_powerBasis_eq_norm K pb'
    have h2 : (b' : Fin pb.dim → L) = pb'.basis := rfl
    rw [← h2] at h1
    rw [h1, hdim, map_mul, map_pow, map_neg, map_one,
      ← Algebra.norm_localization A (nonZeroDivisors A) (Sₘ := L)]
    congr 2
    have hmin := minpoly.isIntegrallyClosed_eq_field_fractions K L hAx
    show aeval (algebraMap B L x) (derivative (minpoly K (algebraMap B L x))) = _
    rw [hmin, derivative_map, aeval_map_algebraMap, aeval_algebraMap_apply]
  rw [key, Ideal.span_singleton_mul_left_unit]
  exact (isUnit_neg_one.pow _)
