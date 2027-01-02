import OMAStatements.S_arxiv_2403_04911_c2
import Mathlib

open scoped Matrix

namespace W2403_04911

open OMA.S_arxiv_2403_04911_c2 Matrix

theorem idem {d : ℕ} (k : Fin d → ℝ) (hs : k ⬝ᵥ k ≠ 0) : leray k * leray k = leray k := by
  unfold leray
  rw [sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec, smul_smul]
  have : vecMulVec k ((k ⬝ᵥ k) • k) = (k ⬝ᵥ k) • vecMulVec k k := by
    ext i j; simp [vecMulVec_apply]; ring
  rw [this, smul_smul]
  have e : (k ⬝ᵥ k)⁻¹ * (k ⬝ᵥ k)⁻¹ * (k ⬝ᵥ k) = (k ⬝ᵥ k)⁻¹ := by field_simp
  rw [e]
  abel

theorem symm {d : ℕ} (k : Fin d → ℝ) : (leray k)ᵀ = leray k := by
  unfold leray
  rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, transpose_vecMulVec]

theorem scale {d : ℕ} (k : Fin d → ℝ) (c : ℝ) (hc : c ≠ 0) : leray (c • k) = leray k := by
  unfold leray
  congr 1
  ext i j
  simp only [Matrix.smul_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, dotProduct_smul,
    smul_dotProduct]
  by_cases hs : k ⬝ᵥ k = 0
  · simp [hs]
  · field_simp

theorem trace_leray {d : ℕ} (k : Fin d → ℝ) (hs : k ⬝ᵥ k ≠ 0) :
    Matrix.trace (leray k) = (d : ℝ) - 1 := by
  unfold leray
  rw [Matrix.trace_sub, Matrix.trace_one, Matrix.trace_smul, trace_vecMulVec, smul_eq_mul,
    inv_mul_cancel₀ hs, Fintype.card_fin]

end W2403_04911

open OMA.S_arxiv_2403_04911_c2 Matrix W2403_04911 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2403_04911_c2.main := by
  intro d ν θ k hd hν hk
  have hs : 0 < k ⬝ᵥ k := by
    rcases Function.ne_iff.mp hk with ⟨i, hi⟩
    have : 0 < k i * k i := mul_self_pos.mpr hi
    have h2 : k i * k i ≤ k ⬝ᵥ k := by
      unfold dotProduct
      exact Finset.single_le_sum (f := fun j => k j * k j) (fun j _ => mul_self_nonneg (k j))
        (Finset.mem_univ i)
    linarith
  have hs0 := hs.ne'
  refine ⟨idem k hs0, symm k, ?_, ?_, ?_⟩
  · unfold leray
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec]
    ext i
    simp [Pi.smul_apply]
    field_simp
    ring
  · unfold cov
    simp only [Matrix.transpose_smul, Matrix.transpose_one, symm k, Matrix.smul_mul,
      Matrix.mul_smul, idem k hs0, Matrix.mul_one, smul_smul]
    rw [← add_smul, ← add_smul]
    have e : (k ⬝ᵥ k) ^ (θ / 2) * (k ⬝ᵥ k) ^ (θ / 2) = (k ⬝ᵥ k) ^ (θ - 1) * (k ⬝ᵥ k) := by
      rw [← Real.rpow_add hs, ← Real.rpow_add_one hs0]; ring_nf
    rw [e]
    have : -(ν * (k ⬝ᵥ k)) * ((k ⬝ᵥ k) ^ (θ - 1) / (2 * ν)) +
        -(ν * (k ⬝ᵥ k)) * ((k ⬝ᵥ k) ^ (θ - 1) / (2 * ν)) +
        (k ⬝ᵥ k) ^ (θ - 1) * (k ⬝ᵥ k) = 0 := by
      field_simp; ring
    rw [this, zero_smul]
  · have hP : leray k ≠ 0 := by
      intro h
      have := trace_leray k hs0
      rw [h, Matrix.trace_zero] at this
      have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    constructor
    · intro h
      have h2 := h 2 (by norm_num)
      unfold cov at h2
      rw [scale k 2 (by norm_num)] at h2
      have hcoef : ((2 : ℝ) • k ⬝ᵥ (2 : ℝ) • k) ^ (θ - 1) / (2 * ν) =
          (k ⬝ᵥ k) ^ (θ - 1) / (2 * ν) := by
        by_contra hne
        have := sub_ne_zero.mpr hne
        have h3 : (((2 : ℝ) • k ⬝ᵥ (2 : ℝ) • k) ^ (θ - 1) / (2 * ν) -
            (k ⬝ᵥ k) ^ (θ - 1) / (2 * ν)) • leray k = 0 := by
          rw [sub_smul, h2, sub_self]
        rcases smul_eq_zero.mp h3 with h4 | h4
        · exact this h4
        · exact hP h4
      rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc] at hcoef
      have h5 : ((2 : ℝ) * 2 * (k ⬝ᵥ k)) ^ (θ - 1) = (k ⬝ᵥ k) ^ (θ - 1) := by
        rwa [div_left_inj' (by positivity : (2 * ν) ≠ 0)] at hcoef
      rw [Real.mul_rpow (by norm_num) hs.le] at h5
      have hpos : 0 < (k ⬝ᵥ k) ^ (θ - 1) := Real.rpow_pos_of_pos hs _
      have h6 : ((2 : ℝ) * 2) ^ (θ - 1) = 1 := by
        have := h5
        field_simp at this
        nlinarith
      have h7 : θ - 1 = 0 := by
        by_contra h8
        rcases lt_or_gt_of_ne h8 with h9 | h9
        · have := Real.rpow_lt_one_of_one_lt_of_neg (x := (2 : ℝ) * 2) (by norm_num) h9
          linarith
        · have := Real.one_lt_rpow (x := (2 : ℝ) * 2) (by norm_num) h9
          linarith
      linarith
    · rintro rfl c hc
      unfold cov
      rw [scale k c hc.ne', sub_self, Real.rpow_zero, Real.rpow_zero]
