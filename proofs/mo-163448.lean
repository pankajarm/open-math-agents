import OMAStatements.S_mo_163448
import Mathlib
-- Credit: @pankajarm

namespace OMA.X262W3B

open Polynomial Filter Topology

theorem gelf (d : ℕ) (Bc : Matrix (Fin d) (Fin d) ℂ)
    (hspec : ∀ z ∈ spectrum ℂ Bc, ‖z‖₊ ≤ (2 / 3 : NNReal)) :
    ∃ j : ℕ, 0 < j ∧ ∀ a b, ‖(Bc ^ j) a b‖₊ < 1 := by
  letI : NormedRing (Matrix (Fin d) (Fin d) ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℂ (Matrix (Fin d) (Fin d) ℂ) := Matrix.linftyOpNormedAlgebra
  haveI : CompleteSpace (Matrix (Fin d) (Fin d) ℂ) := FiniteDimensional.complete ℂ _
  have hr : spectralRadius ℂ Bc ≤ ((2 / 3 : NNReal) : ENNReal) :=
    iSup₂_le fun z hz => ENNReal.coe_le_coe.mpr (hspec z hz)
  have h23 : ((2 / 3 : NNReal) : ENNReal) < 1 := by
    rw [← ENNReal.coe_one, ENNReal.coe_lt_coe]
    rw [← NNReal.coe_lt_coe]; norm_num
  have hlt : spectralRadius ℂ Bc < 1 := lt_of_le_of_lt hr h23
  have tend := spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius Bc
  have ev := tend.eventually (gt_mem_nhds hlt)
  obtain ⟨j, hj1, hj2⟩ := (ev.and (eventually_gt_atTop 0)).exists
  refine ⟨j, hj2, ?_⟩
  have hn : ‖Bc ^ j‖₊ < 1 := by
    by_contra hcon
    push Not at hcon
    have h1 : (1 : ENNReal) ≤ (‖Bc ^ j‖₊ : ENNReal) := by exact_mod_cast hcon
    have h2 := ENNReal.one_le_rpow h1 (by positivity : (0 : ℝ) < 1 / (j : ℝ))
    exact absurd hj1 (not_lt.mpr h2)
  intro a b
  refine lt_of_le_of_lt ?_ hn
  rw [Matrix.linfty_opNNNorm_def]
  refine le_trans ?_ (Finset.le_sup (f := fun i => ∑ c, ‖(Bc ^ j) i c‖₊) (Finset.mem_univ a))
  exact Finset.single_le_sum (f := fun c => ‖(Bc ^ j) a c‖₊) (fun _ _ => zero_le) (Finset.mem_univ b)

theorem spec_bound (d k m : ℕ) (n : ℤ) (hn : 3 ≤ n) (hk : 0 < k) (hm : m ≠ 0)
    (Bc : Matrix (Fin d) (Fin d) ℂ)
    (h : aeval Bc (((1 + C (n : ℂ) * X) ^ k - 1) ^ m) = 0) :
    ∀ z ∈ spectrum ℂ Bc, ‖z‖₊ ≤ (2 / 3 : NNReal) := by
  intro z hz
  have h1 := spectrum.subset_polynomial_aeval Bc (((1 + C (n : ℂ) * X) ^ k - 1) ^ m) ⟨z, hz, rfl⟩
  rw [h] at h1
  have h2 : eval z (((1 + C (n : ℂ) * X) ^ k - 1) ^ m) = 0 := by
    by_contra hne
    rw [spectrum.mem_iff] at h1
    apply h1
    rw [sub_zero]
    exact (IsUnit.mk0 _ hne).map (algebraMap ℂ _)
  simp only [eval_pow, eval_sub, eval_add, eval_one, eval_mul, eval_C, eval_X] at h2
  have h3 : (1 + (n : ℂ) * z) ^ k = 1 := by
    have := pow_eq_zero_iff hm |>.mp h2
    exact sub_eq_zero.mp this
  have h4 : ‖1 + (n : ℂ) * z‖ = 1 := by
    have := congrArg norm h3
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).mp this
  have h5 : ‖(n : ℂ) * z‖ ≤ 2 := by
    have := norm_sub_le (1 + (n : ℂ) * z) 1
    rw [add_sub_cancel_left, h4, norm_one] at this
    linarith
  rw [norm_mul, Complex.norm_intCast] at h5
  have hn' : (3 : ℝ) ≤ |(n : ℝ)| := by
    rw [abs_of_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ n))]; exact_mod_cast hn
  rw [← NNReal.coe_le_coe, coe_nnnorm]
  push_cast
  nlinarith [norm_nonneg z]

theorem nil_from (d k m J : ℕ) (n : ℂ) (hn : n ≠ 0) (hk : 0 < k)
    (Bc : Matrix (Fin d) (Fin d) ℂ) (hJ : Bc ^ J = 0)
    (h : aeval Bc (((1 + C n * X) ^ k - 1) ^ m) = 0) : Bc ^ m = 0 := by
  set g : ℂ[X] := C n * ∑ i ∈ Finset.range k, (1 + C n * X) ^ i with hgdef
  have hg : (1 + C n * X) ^ k - 1 = X * g := by
    rw [← geom_sum_mul, hgdef]; ring
  have hg0 : g.eval 0 ≠ 0 := by
    simp only [hgdef, eval_mul, eval_C, eval_finsetSum, eval_pow, eval_add, eval_one, eval_X,
      mul_zero, add_zero, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact mul_ne_zero hn (by exact_mod_cast hk.ne')
  have hcop : IsCoprime (X : ℂ[X]) g := by
    rw [Prime.coprime_iff_not_dvd prime_X, X_dvd_iff, coeff_zero_eq_eval_zero]
    exact hg0
  obtain ⟨a, b, hab⟩ := hcop.pow (m := J) (n := m)
  have key : (X : ℂ[X]) ^ m = X ^ m * a * X ^ J + b * ((1 + C n * X) ^ k - 1) ^ m := by
    rw [hg, mul_pow]; linear_combination -(X ^ m) * hab
  have := congrArg (aeval Bc) key
  rw [map_add, map_mul (aeval Bc) b, h] at this
  simp only [map_mul, map_pow, aeval_X, hJ] at this
  simpa using this

theorem matThm (d k m : ℕ) (n : ℤ) (hn : 3 ≤ n) (hk : 0 < k) (B : Matrix (Fin d) (Fin d) ℤ)
    (h : ((1 + n • B) ^ k - 1) ^ m = 0) : (n • B) ^ m = 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using h
  set φ : Matrix (Fin d) (Fin d) ℤ →+* Matrix (Fin d) (Fin d) ℂ := (Int.castRingHom ℂ).mapMatrix
    with hφ
  have hc : aeval (φ B) (((1 + C (n : ℂ) * X) ^ k - 1) ^ m) = 0 := by
    have := congrArg φ h
    simp only [map_pow, map_sub, map_add, map_one, map_zsmul, map_zero] at this
    simp only [map_pow, map_sub, map_add, map_one, map_mul, aeval_C, aeval_X]
    rw [← this, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Int.cast_smul_eq_zsmul]
  obtain ⟨j, _, hj⟩ := gelf d (φ B) (spec_bound d k m n hn hk hm.ne' (φ B) hc)
  have hBj : B ^ j = 0 := by
    ext a b
    have h1 := hj a b
    rw [← map_pow, hφ, RingHom.mapMatrix_apply, Matrix.map_apply] at h1
    have h2 : ‖(((B ^ j) a b : ℤ) : ℂ)‖ < 1 := h1
    rw [Complex.norm_intCast] at h2
    have h3 : |(B ^ j) a b| < 1 := by exact_mod_cast h2
    simpa using Int.abs_lt_one_iff.mp h3
  have hBcj : (φ B) ^ j = 0 := by rw [← map_pow, hBj, map_zero]
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hm' := nil_from d k m j (n : ℂ) hnc hk (φ B) hBcj hc
  rw [← map_pow] at hm'
  have hBm : B ^ m = 0 := by
    have hinj : Function.Injective φ := Matrix.map_injective Int.cast_injective
    exact hinj (by rw [hm', map_zero])
  rw [_root_.smul_pow, hBm, smul_zero]

end OMA.X262W3B

theorem OMA.solution : type_of% @OMA.S_mo_163448.main := by
  intro d k m n T hn hk hl hT
  let ψ : AddMonoid.End (Fin d → ℤ) →+* Matrix (Fin d) (Fin d) ℤ :=
    (LinearMap.toMatrixAlgEquiv' (R := ℤ) (n := Fin d)).toRingEquiv.toRingHom.comp
      (addMonoidEndRingEquivInt (Fin d → ℤ)).toRingHom
  have hψ : ∀ f : AddMonoid.End (Fin d → ℤ), ∀ i j, ψ f i j = f (Pi.single j 1) i := by
    intro f i j
    simp [ψ, LinearMap.toMatrixAlgEquiv'_apply]
    rfl
  have hinj : Function.Injective ψ := by
    intro f g hfg
    exact (addMonoidEndRingEquivInt (Fin d → ℤ)).injective
      ((LinearMap.toMatrixAlgEquiv' (R := ℤ) (n := Fin d)).injective hfg)
  let B : Matrix (Fin d) (Fin d) ℤ := fun i j => (hl (Pi.single j 1)).choose i
  have hTB : ψ T = 1 + n • B := by
    ext i j
    have := (hl (Pi.single j 1)).choose_spec i
    rw [hψ]
    show _ = (1 : Matrix (Fin d) (Fin d) ℤ) i j + n * (hl (Pi.single j 1)).choose i
    rw [Matrix.one_apply, ← this]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have h1 : ((1 + n • B) ^ k - 1) ^ m = 0 := by
    rw [← hTB, ← map_one ψ, ← map_pow, ← map_sub, ← map_pow, hT, map_zero]
  have h2 := OMA.X262W3B.matThm d k m n hn hk B h1
  apply hinj
  rw [map_pow, map_sub, map_one, hTB, add_sub_cancel_left, h2, map_zero]
