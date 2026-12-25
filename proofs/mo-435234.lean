import OMAStatements.S_mo_435234
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_435234.main := by
  have bij : ∀ (K : Type) [Field K] (n : ℕ) (γ : Matrix.GeneralLinearGroup (Fin n) K),
      Function.Bijective (fun ξ : {v : Fin n → K // v ≠ 0} ↦
        (⟨Matrix.vecMul ξ.1 (γ : Matrix (Fin n) (Fin n) K), fun h0 ↦
          ξ.2 (by
            have h1 := congrArg (fun v ↦ Matrix.vecMul v (↑γ⁻¹ : Matrix (Fin n) (Fin n) K)) h0
            rw [Matrix.vecMul_vecMul, show (γ : Matrix (Fin n) (Fin n) K) * ↑γ⁻¹ = 1 from by
              simpa using congrArg Units.val (mul_inv_cancel γ),
              Matrix.vecMul_one, Matrix.zero_vecMul] at h1
            exact h1)⟩ : {v : Fin n → K // v ≠ 0})) := by
    intro K _ n γ
    have e1 : (γ : Matrix (Fin n) (Fin n) K) * (↑γ⁻¹ : Matrix (Fin n) (Fin n) K) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have e2 : (↑γ⁻¹ : Matrix (Fin n) (Fin n) K) * (γ : Matrix (Fin n) (Fin n) K) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    constructor
    · intro a b h
      have h' := congrArg (fun v => Matrix.vecMul v.1 (↑γ⁻¹ : Matrix (Fin n) (Fin n) K)) h
      simp only [Matrix.vecMul_vecMul, e1, Matrix.vecMul_one] at h'
      exact Subtype.ext h'
    · intro b
      refine ⟨⟨Matrix.vecMul b.1 (↑γ⁻¹ : Matrix (Fin n) (Fin n) K), fun h => b.2 ?_⟩, ?_⟩
      · have := congrArg (fun v => Matrix.vecMul v (γ : Matrix (Fin n) (Fin n) K)) h
        simpa only [Matrix.vecMul_vecMul, e2, Matrix.vecMul_one, Matrix.zero_vecMul] using this
      · apply Subtype.ext
        simp only [Matrix.vecMul_vecMul, e2, Matrix.vecMul_one]
  refine ⟨bij, ?_, ?_, ?_⟩
  · intro K _ _ _ n Φ η
    constructor
    · intro γ g
      unfold OMA.S_mo_435234.eisSum
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 1
      refine Fintype.sum_bijective _ (bij K n γ) _ _ fun ξ => ?_
      simp only [Units.val_mul, Matrix.vecMul_vecMul]
    · intro u g
      unfold OMA.S_mo_435234.eisSum
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.mulRight u) _ _ fun a => ?_
      have hv : ∀ v : Fin n → K, (a : K) • Matrix.vecMul v ((OMA.S_mo_435234.scalarGL n u * g : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K)
          = ((a * u : Kˣ) : K) • Matrix.vecMul v (g : Matrix (Fin n) (Fin n) K) := by
        intro v
        have : ((OMA.S_mo_435234.scalarGL n u : Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) = (u : K) • 1 := rfl
        rw [Units.val_mul, this, smul_mul_assoc, one_mul, Matrix.vecMul_smul, smul_smul, Units.val_mul]
      simp only [hv]
      simp only [Equiv.coe_mulRight, map_mul, Units.val_mul]
      have : (η u : ℂ) ≠ 0 := Units.ne_zero _
      field_simp
  · intro n g1 g2 s
    rw [Matrix.det_mul, abs_mul, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (abs_nonneg _) (abs_nonneg _)]
  · intro n u s
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, abs_pow, Complex.cpow_nat_mul]
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg (pow_nonneg (abs_nonneg _) _) (abs_nonneg _), ih, pow_succ]
