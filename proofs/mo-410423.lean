import OMAStatements.S_mo_410423
import Mathlib

namespace OMA.P410423

noncomputable def coordsL (n : ℕ) : OMA.S_mo_410423.Square n →ₗ[ℝ] OMA.S_mo_410423.Coordinates n where
  toFun M := WithLp.toLp 2 (fun p => if p.1 then (M p.2.1 p.2.2).re else (M p.2.1 p.2.2).im)
  map_add' M N := by
    ext p; rcases p with ⟨b, i, j⟩; cases b <;> simp
  map_smul' r M := by
    ext p; rcases p with ⟨b, i, j⟩; cases b <;> simp

open scoped Matrix.Norms.Frobenius in
theorem coordsL_norm_sq (n : ℕ) (M : OMA.S_mo_410423.Square n) :
    ‖coordsL n M‖ ^ 2 = ‖M‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Matrix.frobenius_norm_def]
  have hs : (0:ℝ) ≤ ∑ i, ∑ j, ‖M i j‖ ^ (2:ℝ) := by positivity
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hs]
  simp only [coordsL, LinearMap.coe_mk, AddHom.coe_mk, Fintype.sum_prod_type, Fintype.sum_bool,
    if_true, Bool.false_eq_true, if_false, Real.rpow_two]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

noncomputable def commL (n : ℕ) (B : OMA.S_mo_410423.Square n) :
    OMA.S_mo_410423.Square n →ₗ[ℝ] OMA.S_mo_410423.Square n where
  toFun X := X * B - B * X
  map_add' X Y := by simp only [add_mul, mul_add]; abel
  map_smul' r X := by simp [smul_sub]

theorem finrank_herm (n : ℕ) :
    Module.finrank ℝ (OMA.S_mo_410423.HermitianSpace n) = n ^ 2 := by
  let φ : (OMA.S_mo_410423.HermitianSpace n × OMA.S_mo_410423.HermitianSpace n) →ₗ[ℝ]
      OMA.S_mo_410423.Square n :=
    (selfAdjoint.submodule ℝ (OMA.S_mo_410423.Square n)).subtype ∘ₗ LinearMap.fst ℝ _ _ +
      (Complex.I • (LinearMap.id : OMA.S_mo_410423.Square n →ₗ[ℝ] _)).restrictScalars ℝ ∘ₗ
        (selfAdjoint.submodule ℝ (OMA.S_mo_410423.Square n)).subtype ∘ₗ LinearMap.snd ℝ _ _
  have hφ : ∀ p, φ p = (p.1 : OMA.S_mo_410423.Square n) + Complex.I • (p.2 : OMA.S_mo_410423.Square n) :=
    fun p => rfl
  have inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨A, B⟩ h
    rw [hφ] at h
    have hA : star (A : OMA.S_mo_410423.Square n) = A := A.2
    have hB : star (B : OMA.S_mo_410423.Square n) = B := B.2
    have h2 := congrArg star h
    simp only at h h2
    rw [star_add, star_smul, hA, hB, star_zero, Complex.star_def, Complex.conj_I] at h2
    have hB0 : (B : OMA.S_mo_410423.Square n) = 0 := by
      have : (2 * Complex.I) • (B : OMA.S_mo_410423.Square n) = 0 := by
        calc (2 * Complex.I) • (B : OMA.S_mo_410423.Square n)
            = ((A : OMA.S_mo_410423.Square n) + Complex.I • (B : OMA.S_mo_410423.Square n)) -
              ((A : OMA.S_mo_410423.Square n) + (-Complex.I) • (B : OMA.S_mo_410423.Square n)) := by
              module
          _ = 0 := by rw [h, h2, sub_zero]
      exact (smul_eq_zero.mp this).resolve_left (by simp [Complex.I_ne_zero])
    have hA0 : (A : OMA.S_mo_410423.Square n) = 0 := by
      rw [hB0, smul_zero, add_zero] at h; exact h
    exact Prod.ext (Subtype.ext hA0) (Subtype.ext hB0)
  have surj : Function.Surjective φ := by
    intro M
    refine ⟨(⟨(1/2:ℝ) • (M + star M), ?_⟩, ⟨(1/2:ℝ) • (-Complex.I • (M - star M)), ?_⟩), ?_⟩
    · show star ((1/2:ℝ) • (M + star M)) = (1/2:ℝ) • (M + star M)
      rw [star_smul, star_add, star_star, star_trivial, add_comm]
    · show star ((1/2:ℝ) • (-Complex.I • (M - star M))) = (1/2:ℝ) • (-Complex.I • (M - star M))
      rw [star_smul, star_smul, star_sub, star_star, star_trivial, star_neg, Complex.star_def,
        Complex.conj_I]
      module
    · rw [hφ]
      simp only
      match_scalars <;> ring_nf <;> simp [Complex.I_sq]; ring
  let e := LinearEquiv.ofBijective φ ⟨inj, surj⟩
  have h1 := e.finrank_eq
  rw [Module.finrank_prod, Module.finrank_matrix, Complex.finrank_real_complex] at h1
  simp only [Fintype.card_fin] at h1
  rw [sq]
  omega

end OMA.P410423

open scoped Matrix.Norms.Frobenius in
theorem OMA.solution : type_of% @OMA.S_mo_410423.main := by
  intro n A B α β hα hβ
  refine ⟨OMA.P410423.finrank_herm n, ?_⟩
  let S := (selfAdjoint.submodule ℝ (OMA.S_mo_410423.Square n)).subtype
  let L : OMA.S_mo_410423.HermitianSpace n →ₗ[ℝ] OMA.S_mo_410423.Residual n :=
    (WithLp.linearEquiv 2 ℝ (OMA.S_mo_410423.Coordinates n × OMA.S_mo_410423.Coordinates n)).symm.toLinearMap ∘ₗ
      LinearMap.prod (Real.sqrt α • (OMA.P410423.coordsL n ∘ₗ S))
        (Real.sqrt β • (OMA.P410423.coordsL n ∘ₗ OMA.P410423.commL n (B : OMA.S_mo_410423.Square n) ∘ₗ S))
  refine ⟨L, WithLp.toLp 2 (Real.sqrt α • OMA.P410423.coordsL n (A : OMA.S_mo_410423.Square n), 0), ?_⟩
  intro X
  have e : L X - WithLp.toLp 2 (Real.sqrt α • OMA.P410423.coordsL n (A : OMA.S_mo_410423.Square n), 0) =
      WithLp.toLp 2 (Real.sqrt α • OMA.P410423.coordsL n ((X : OMA.S_mo_410423.Square n) - A),
        Real.sqrt β • OMA.P410423.coordsL n ((X : OMA.S_mo_410423.Square n) * B - B * X)) := by
    rw [map_sub, smul_sub, ← WithLp.toLp_sub, Prod.mk_sub_mk, sub_zero]
    rfl
  rw [e, WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt hα.le, Real.sq_sqrt hβ.le, OMA.P410423.coordsL_norm_sq]
