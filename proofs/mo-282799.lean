import OMAStatements.S_mo_282799

open Matrix

private lemma posDef_sqrt_exists {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) :
    ∃ R : Matrix (Fin n) (Fin n) ℝ,
      R.PosDef ∧ R * R = Q ∧ ∀ B : Matrix (Fin n) (Fin n) ℝ, B * Q = Q * B → B * R = R * B := by
  have hH : Q.IsHermitian := hQ.isHermitian
  set U : Matrix (Fin n) (Fin n) ℝ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  set d : Fin n → ℝ := hH.eigenvalues
  have hU_mul : U * Uᵀ = 1 := by
    have := hH.eigenvectorUnitary.2.2
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hU_mul' : Uᵀ * U = 1 := by
    have := hH.eigenvectorUnitary.2.1
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hQ_eq : Q = U * diagonal d * Uᵀ := by
    have := hH.spectral_theorem
    simpa [U, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using this
  have hd_pos : ∀ i, 0 < d i := hQ.eigenvalues_pos
  set s : Fin n → ℝ := fun i => Real.sqrt (d i)
  have hs_pos : ∀ i, 0 < s i := fun i => Real.sqrt_pos.mpr (hd_pos i)
  have hs_sq : ∀ i, s i * s i = d i := fun i => Real.mul_self_sqrt (le_of_lt (hd_pos i))
  set R : Matrix (Fin n) (Fin n) ℝ := U * diagonal s * Uᵀ
  have hR_symm : R.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [R, Matrix.transpose_mul, Matrix.mul_assoc]
  have hR_posDef : R.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hR_symm, fun x hx => ?_⟩
    set y : Fin n → ℝ := Uᵀ *ᵥ x
    have hy_ne : y ≠ 0 := by
      intro hy0
      apply hx
      calc x = 1 *ᵥ x := (Matrix.one_mulVec x).symm
        _ = (U * Uᵀ) *ᵥ x := by rw [hU_mul]
        _ = U *ᵥ y := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hy0, Matrix.mulVec_zero]
    have hquad : star x ⬝ᵥ (R *ᵥ x) = ∑ i, s i * (y i) ^ 2 := by
      have h1 : star x ⬝ᵥ (R *ᵥ x) = y ⬝ᵥ (diagonal s *ᵥ y) := by
        simp only [R, y, star_trivial, Matrix.mul_assoc]
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          ← Matrix.mulVec_transpose]
      rw [h1, dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Matrix.mulVec_diagonal]
      ring
    rw [hquad]
    obtain ⟨i₀, hi₀⟩ : ∃ i, y i ≠ 0 := Function.ne_iff.mp hy_ne
    exact Finset.sum_pos' (fun i _ => mul_nonneg (le_of_lt (hs_pos i)) (sq_nonneg _))
      ⟨i₀, Finset.mem_univ i₀, mul_pos (hs_pos i₀) (sq_pos_of_ne_zero hi₀)⟩
  have hR_sq : R * R = Q := by
    calc R * R = U * diagonal s * (Uᵀ * U) * diagonal s * Uᵀ := by simp only [R, Matrix.mul_assoc]
      _ = U * (diagonal s * diagonal s) * Uᵀ := by rw [hU_mul', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * diagonal d * Uᵀ := by
          congr 2
          rw [Matrix.diagonal_mul_diagonal]
          ext i j; simp [hs_sq]
      _ = Q := hQ_eq.symm
  refine ⟨R, hR_posDef, hR_sq, fun B hB => ?_⟩
  set C : Matrix (Fin n) (Fin n) ℝ := Uᵀ * B * U
  have hC_comm : C * diagonal d = diagonal d * C := by
    calc C * diagonal d = Uᵀ * B * (U * diagonal d * Uᵀ) * U := by
          simp only [C, Matrix.mul_assoc, hU_mul', Matrix.mul_one]
      _ = Uᵀ * (B * Q) * U := by rw [← hQ_eq]; simp only [Matrix.mul_assoc]
      _ = Uᵀ * (Q * B) * U := by rw [hB]
      _ = Uᵀ * (U * diagonal d * Uᵀ) * B * U := by rw [hQ_eq]; simp only [Matrix.mul_assoc]
      _ = diagonal d * C := by
          simp only [C, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Uᵀ U, hU_mul', Matrix.one_mul]
  have hC_s : C * diagonal s = diagonal s * C := by
    ext i j
    have hij := congr_fun (congr_fun hC_comm i) j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hij ⊢
    by_cases h : d i = d j
    · simp only [s, h]
      exact mul_comm _ _
    · have hC0 : C i j = 0 := by
        have : (d j - d i) * C i j = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (Ne.symm h))
      rw [hC0, zero_mul, mul_zero]
  calc B * R = (U * Uᵀ) * B * (U * diagonal s * Uᵀ) := by rw [hU_mul, Matrix.one_mul]
    _ = U * (C * diagonal s) * Uᵀ := by simp only [C, Matrix.mul_assoc]
    _ = U * (diagonal s * C) * Uᵀ := by rw [hC_s]
    _ = (U * diagonal s * Uᵀ) * B * (U * Uᵀ) := by
        simp only [C, Matrix.mul_assoc]
    _ = R * B := by rw [hU_mul, Matrix.mul_one]

theorem OMA.solution : type_of% @OMA.S_mo_282799.main := by
  intro n Ω hΩ_skew hΩ_unit K _ _ ρ hρ
  set G : Matrix (Fin n) (Fin n) ℝ := ∑ k : K, (ρ k)ᵀ * ρ k
  have hG_symm : G.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [G, Matrix.transpose_sum, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hG_posDef : G.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hG_symm, fun x hx => ?_⟩
    have hquad : star x ⬝ᵥ (G *ᵥ x) = ∑ k : K, (ρ k *ᵥ x) ⬝ᵥ (ρ k *ᵥ x) := by
      simp only [G, star_trivial, Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [hquad]
    refine Finset.sum_pos' (fun k _ => ?_) ⟨1, Finset.mem_univ 1, ?_⟩
    · simp only [dotProduct]
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    · rw [map_one, Matrix.one_mulVec]
      simp only [dotProduct]
      obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
      exact Finset.sum_pos' (fun i _ => mul_self_nonneg _)
        ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
  have hG_inv : ∀ h : K, (ρ h)ᵀ * G * ρ h = G := by
    intro h
    simp only [G, Matrix.mul_sum, Matrix.sum_mul]
    have hterm : ∀ k : K, (ρ h)ᵀ * ((ρ k)ᵀ * ρ k) * ρ h = (ρ (k * h))ᵀ * ρ (k * h) := by
      intro k
      rw [map_mul, Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    simp_rw [hterm]
    exact Fintype.sum_equiv (Equiv.mulRight h) _ _ (fun k => rfl)
  obtain ⟨S, hS_posDef, hS_sq, _⟩ := posDef_sqrt_exists hG_posDef
  have hS_symm : Sᵀ = S := by
    have := hS_posDef.isHermitian
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hS_unit : IsUnit S.det := isUnit_iff_ne_zero.mpr (ne_of_gt hS_posDef.det_pos)
  have hS_mul_inv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS_unit
  have hS_inv_mul : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS_unit
  have hS_inv_symm : (S⁻¹)ᵀ = S⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hS_symm]
  set M : Matrix (Fin n) (Fin n) ℝ := S⁻¹ * Ω * S⁻¹
  have hM_skew : Mᵀ = -M := by
    simp only [M, Matrix.transpose_mul, hS_inv_symm, hΩ_skew, Matrix.mul_neg, Matrix.neg_mul,
      Matrix.mul_assoc]
  have hM_unit : IsUnit M.det := by
    have hSinv_unit : IsUnit S⁻¹.det := by
      rw [Matrix.det_nonsing_inv]
      exact hS_unit.ringInverse
    simp only [M, Matrix.det_mul]
    exact (hSinv_unit.mul hΩ_unit).mul hSinv_unit
  set Q : Matrix (Fin n) (Fin n) ℝ := Mᵀ * M
  have hQ_eq : Q = -(M * M) := by
    simp only [Q, hM_skew, Matrix.neg_mul]
  have hQ_posDef : Q.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx => ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      simp only [Q, Matrix.transpose_mul, Matrix.transpose_transpose]
    · have hMx_ne : M *ᵥ x ≠ 0 := by
        intro h0
        apply hx
        calc x = 1 *ᵥ x := (Matrix.one_mulVec x).symm
          _ = (M⁻¹ * M) *ᵥ x := by rw [Matrix.nonsing_inv_mul M hM_unit]
          _ = M⁻¹ *ᵥ (M *ᵥ x) := by rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [h0, Matrix.mulVec_zero]
      have hquad : star x ⬝ᵥ (Q *ᵥ x) = (M *ᵥ x) ⬝ᵥ (M *ᵥ x) := by
        simp only [Q, star_trivial]
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      rw [hquad]
      simp only [dotProduct]
      obtain ⟨i₀, hi₀⟩ : ∃ i, (M *ᵥ x) i ≠ 0 := Function.ne_iff.mp hMx_ne
      exact Finset.sum_pos' (fun i _ => mul_self_nonneg _)
        ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
  obtain ⟨R, hR_posDef, hR_sq, hR_comm⟩ := posDef_sqrt_exists hQ_posDef
  have hR_symm : Rᵀ = R := by
    have := hR_posDef.isHermitian
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hR_unit : IsUnit R.det := isUnit_iff_ne_zero.mpr (ne_of_gt hR_posDef.det_pos)
  have hR_mul_inv : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hR_unit
  have hR_inv_mul : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R hR_unit
  have hR_inv_symm : (R⁻¹)ᵀ = R⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hR_symm]
  have hMR : M * R = R * M := hR_comm M (by simp only [hQ_eq, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc])
  have hMR_inv : M * R⁻¹ = R⁻¹ * M := by
    calc M * R⁻¹ = R⁻¹ * (R * M) * R⁻¹ := by rw [← Matrix.mul_assoc R⁻¹ R, hR_inv_mul, Matrix.one_mul]
      _ = R⁻¹ * (M * R) * R⁻¹ := by rw [hMR]
      _ = R⁻¹ * M := by simp only [Matrix.mul_assoc, hR_mul_inv, Matrix.mul_one]
  set J₀ : Matrix (Fin n) (Fin n) ℝ := -(R⁻¹ * M)
  have hJ₀_sq : J₀ * J₀ = -1 := by
    calc J₀ * J₀ = R⁻¹ * M * R⁻¹ * M := by simp only [J₀, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
      _ = R⁻¹ * (R⁻¹ * M) * M := by rw [Matrix.mul_assoc R⁻¹ M R⁻¹, hMR_inv]
      _ = R⁻¹ * R⁻¹ * (M * M) := by simp only [Matrix.mul_assoc]
      _ = R⁻¹ * R⁻¹ * (-Q) := by rw [hQ_eq, neg_neg]
      _ = -(R⁻¹ * (R⁻¹ * (R * R))) := by rw [← hR_sq]; simp only [Matrix.mul_neg, Matrix.mul_assoc]
      _ = -1 := by
          rw [← Matrix.mul_assoc R⁻¹ R R, hR_inv_mul, Matrix.one_mul, hR_inv_mul]
  have hJ₀_skew : J₀ᵀ = -J₀ := by
    simp only [J₀, Matrix.transpose_neg, Matrix.transpose_mul, hM_skew, hR_inv_symm,
      Matrix.neg_mul, neg_neg, hMR_inv]
  have hM_J₀ : M * J₀ = R := by
    calc M * J₀ = -(M * (R⁻¹ * M)) := by simp only [J₀, Matrix.mul_neg]
      _ = -(R⁻¹ * (M * M)) := by rw [← Matrix.mul_assoc, hMR_inv, Matrix.mul_assoc]
      _ = R⁻¹ * Q := by rw [hQ_eq, Matrix.mul_neg]
      _ = R⁻¹ * (R * R) := by rw [← hR_sq]
      _ = R := by rw [← Matrix.mul_assoc, hR_inv_mul, Matrix.one_mul]
  set J : Matrix (Fin n) (Fin n) ℝ := S⁻¹ * J₀ * S
  refine ⟨J, ?_, ?_, ?_, ?_⟩
  · calc J * J = S⁻¹ * J₀ * (S * S⁻¹) * J₀ * S := by simp only [J, Matrix.mul_assoc]
      _ = S⁻¹ * (J₀ * J₀) * S := by rw [hS_mul_inv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = S⁻¹ * (-1) * S := by rw [hJ₀_sq]
      _ = -1 := by simp only [Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, hS_inv_mul]
  · intro k
    set Uk : Matrix (Fin n) (Fin n) ℝ := S * ρ k * S⁻¹
    have hUk_orth : Ukᵀ * Uk = 1 := by
      calc Ukᵀ * Uk = S⁻¹ * (ρ k)ᵀ * (S * S) * ρ k * S⁻¹ := by
            simp only [Uk, Matrix.transpose_mul, hS_symm, hS_inv_symm, Matrix.mul_assoc]
        _ = S⁻¹ * ((ρ k)ᵀ * G * ρ k) * S⁻¹ := by rw [hS_sq]; simp only [Matrix.mul_assoc]
        _ = S⁻¹ * (S * S) * S⁻¹ := by rw [hG_inv k, ← hS_sq]
        _ = 1 := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc S⁻¹ S, hS_inv_mul, Matrix.one_mul, hS_mul_inv]
    have hUk_orth' : Uk * Ukᵀ = 1 := by
      have hdet : IsUnit Uk.det := by
        have h1 : Ukᵀ.det * Uk.det = 1 := by rw [← Matrix.det_mul, hUk_orth, Matrix.det_one]
        exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul_eq_one h1)
      have hinv : Uk⁻¹ = Ukᵀ := by
        calc Uk⁻¹ = 1 * Uk⁻¹ := (Matrix.one_mul _).symm
          _ = (Ukᵀ * Uk) * Uk⁻¹ := by rw [hUk_orth]
          _ = Ukᵀ * (Uk * Uk⁻¹) := Matrix.mul_assoc _ _ _
          _ = Ukᵀ := by rw [Matrix.mul_nonsing_inv Uk hdet, Matrix.mul_one]
      rw [← hinv, Matrix.mul_nonsing_inv Uk hdet]
    have hUk_M : Uk * M = M * Uk := by
      have h1 : Ukᵀ * M * Uk = M := by
        calc Ukᵀ * M * Uk = S⁻¹ * (ρ k)ᵀ * (S * S⁻¹) * Ω * (S⁻¹ * S) * ρ k * S⁻¹ := by
              simp only [Uk, M, Matrix.transpose_mul, hS_symm, hS_inv_symm, Matrix.mul_assoc]
          _ = S⁻¹ * ((ρ k)ᵀ * Ω * ρ k) * S⁻¹ := by
              rw [hS_mul_inv, hS_inv_mul, Matrix.mul_one, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
          _ = M := by rw [hρ k]
      calc Uk * M = Uk * (Ukᵀ * M * Uk) := by rw [h1]
        _ = (Uk * Ukᵀ) * M * Uk := by simp only [Matrix.mul_assoc]
        _ = M * Uk := by rw [hUk_orth', Matrix.one_mul]
    have hUk_Q : Uk * Q = Q * Uk := by
      calc Uk * Q = -(Uk * M * M) := by simp only [hQ_eq, Matrix.mul_neg, Matrix.mul_assoc]
        _ = -(M * Uk * M) := by rw [hUk_M]
        _ = -(M * M * Uk) := by simp only [Matrix.mul_assoc, hUk_M]
        _ = Q * Uk := by simp only [hQ_eq, Matrix.neg_mul]
    have hUk_R : Uk * R = R * Uk := hR_comm Uk hUk_Q
    have hUk_Rinv : Uk * R⁻¹ = R⁻¹ * Uk := by
      calc Uk * R⁻¹ = R⁻¹ * (R * Uk) * R⁻¹ := by rw [← Matrix.mul_assoc R⁻¹ R, hR_inv_mul, Matrix.one_mul]
        _ = R⁻¹ * (Uk * R) * R⁻¹ := by rw [hUk_R]
        _ = R⁻¹ * Uk := by simp only [Matrix.mul_assoc, hR_mul_inv, Matrix.mul_one]
    have hUk_J₀ : J₀ * Uk = Uk * J₀ := by
      calc J₀ * Uk = -(R⁻¹ * (M * Uk)) := by simp only [J₀, Matrix.neg_mul, Matrix.mul_assoc]
        _ = -(R⁻¹ * (Uk * M)) := by rw [← hUk_M]
        _ = -((R⁻¹ * Uk) * M) := by simp only [Matrix.mul_assoc]
        _ = -((Uk * R⁻¹) * M) := by rw [← hUk_Rinv]
        _ = Uk * J₀ := by simp only [J₀, Matrix.mul_neg, Matrix.mul_assoc]
    calc J * ρ k = S⁻¹ * J₀ * (S * ρ k * S⁻¹) * S := by
          simp only [J, Matrix.mul_assoc, hS_inv_mul, Matrix.mul_one]
      _ = S⁻¹ * (J₀ * Uk) * S := by simp only [Uk, Matrix.mul_assoc]
      _ = S⁻¹ * (Uk * J₀) * S := by rw [hUk_J₀]
      _ = (S⁻¹ * S) * ρ k * (S⁻¹ * J₀ * S) := by simp only [Uk, Matrix.mul_assoc]
      _ = ρ k * J := by rw [hS_inv_mul, Matrix.one_mul]
  · have hΩ_eq : Ω = S * M * S := by
      simp only [M, Matrix.mul_assoc, hS_inv_mul, Matrix.mul_one]
      rw [← Matrix.mul_assoc S S⁻¹, hS_mul_inv, Matrix.one_mul]
    calc Jᵀ * Ω * J = S * J₀ᵀ * (S⁻¹ * S) * M * (S * S⁻¹) * J₀ * S := by
          simp only [J, hΩ_eq, Matrix.transpose_mul, hS_symm, hS_inv_symm, Matrix.mul_assoc]
      _ = S * (-J₀ * M * J₀) * S := by
          rw [hS_inv_mul, hS_mul_inv, Matrix.mul_one, Matrix.mul_one, hJ₀_skew]
          simp only [Matrix.mul_assoc]
      _ = S * (-J₀ * R) * S := by rw [Matrix.mul_assoc (-J₀) M J₀, hM_J₀]
      _ = S * (R⁻¹ * M * R) * S := by simp only [J₀, neg_neg]
      _ = S * (R⁻¹ * (R * M)) * S := by rw [Matrix.mul_assoc R⁻¹ M R, hMR]
      _ = S * M * S := by rw [← Matrix.mul_assoc R⁻¹ R M, hR_inv_mul, Matrix.one_mul]
      _ = Ω := hΩ_eq.symm
  · have hΩ_eq : Ω = S * M * S := by
      simp only [M, Matrix.mul_assoc, hS_inv_mul, Matrix.mul_one]
      rw [← Matrix.mul_assoc S S⁻¹, hS_mul_inv, Matrix.one_mul]
    have hΩJ : Ω * J = S * R * S := by
      calc Ω * J = S * M * (S * S⁻¹) * J₀ * S := by simp only [hΩ_eq, J, Matrix.mul_assoc]
        _ = S * (M * J₀) * S := by rw [hS_mul_inv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = S * R * S := by rw [hM_J₀]
    rw [hΩJ, Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx => ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      simp only [Matrix.transpose_mul, hS_symm, hR_symm, Matrix.mul_assoc]
    · have hSx_ne : S *ᵥ x ≠ 0 := by
        intro h0
        apply hx
        calc x = 1 *ᵥ x := (Matrix.one_mulVec x).symm
          _ = (S⁻¹ * S) *ᵥ x := by rw [hS_inv_mul]
          _ = S⁻¹ *ᵥ (S *ᵥ x) := by rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [h0, Matrix.mulVec_zero]
      have hquad : star x ⬝ᵥ ((S * R * S) *ᵥ x) = star (S *ᵥ x) ⬝ᵥ (R *ᵥ (S *ᵥ x)) := by
        simp only [star_trivial, Matrix.mul_assoc]
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          ← Matrix.mulVec_transpose, hS_symm]
      rw [hquad]
      exact (Matrix.posDef_iff_dotProduct_mulVec.mp hR_posDef).2 hSx_ne
