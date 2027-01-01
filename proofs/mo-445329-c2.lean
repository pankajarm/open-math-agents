import OMAStatements.S_mo_445329_c2
import Mathlib

namespace W14R
open scoped Matrix.Norms.L2Operator MatrixOrder
open Matrix OMA.S_mo_445329_c2

lemma hs_trace {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℂ) : hs X Y = (Xᴴ * Y).trace := by
  simp only [hs, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact Finset.sum_comm

/-- A singular vector for the largest singular value. -/
lemma exists_top {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) (hC : C ≠ 0) :
    ∃ v : Fin n → ℂ, v ≠ 0 ∧ (Cᴴ * C) *ᵥ v = ((‖C‖ ^ 2 : ℝ) : ℂ) • v := by
  have : Nontrivial (Matrix (Fin n) (Fin n) ℂ) := ⟨⟨C, 0, hC⟩⟩
  have hsa : IsSelfAdjoint (Cᴴ * C) := IsSelfAdjoint.star_mul_self C
  have hmem : ‖C‖ ^ 2 ∈ spectrum ℝ (Cᴴ * C) := by
    have h1 := CStarAlgebra.norm_mem_spectrum_of_nonneg (a := star C * C) (star_mul_self_nonneg C)
    rwa [CStarRing.norm_star_mul_self, ← sq] at h1
  have h2 : ((‖C‖ ^ 2 : ℝ) : ℂ) ∈ spectrum ℂ (Cᴴ * C) := by
    have := spectrum.algebraMap_mem ℂ hmem
    simpa using this
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at h2
  obtain ⟨v, hv⟩ := h2.exists_hasEigenvector
  exact ⟨v, hv.2, by simpa using hv.apply_eq_smul⟩

/-- Squared Euclidean length. -/
lemma dot_self {n : ℕ} (x : Fin n → ℂ) : star x ⬝ᵥ x = ((‖WithLp.toLp 2 x‖ ^ 2 : ℝ) : ℂ) := by
  have := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (WithLp.toLp 2 x)
  rw [EuclideanSpace.inner_eq_star_dotProduct] at this
  rw [dotProduct_comm]
  simpa using this

lemma dot_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n → ℂ) :
    ‖star x ⬝ᵥ A *ᵥ y‖ ≤ ‖A‖ * ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖ := by
  have h1 := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 x) (WithLp.toLp 2 (A *ᵥ y))
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1
  have h2 := Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 y)
  have h2' : ‖WithLp.toLp 2 (A *ᵥ y)‖ ≤ ‖A‖ * ‖WithLp.toLp 2 y‖ := by simpa using h2
  calc _ ≤ _ := h1
    _ ≤ ‖WithLp.toLp 2 x‖ * (‖A‖ * ‖WithLp.toLp 2 y‖) := by gcongr
    _ = _ := by ring

lemma bound {n : ℕ} (W C : Matrix (Fin n) (Fin n) ℂ) (hW : IsUnit W) (t : ℝ) (ht : 0 < t) :
    2 * √t * ‖C‖ ≤ ‖(Wᴴ)⁻¹ * C * Wᴴ + (t : ℂ) • (W * C * W⁻¹)‖ := by
  by_cases hC : C = 0
  · simp [hC]
  have hd : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).1 hW
  have hinj : ∀ z : Fin n → ℂ, W *ᵥ z = 0 → z = 0 := fun z hz => by
    have : W⁻¹ *ᵥ (W *ᵥ z) = z := by rw [mulVec_mulVec, nonsing_inv_mul _ hd, one_mulVec]
    rw [← this, hz, mulVec_zero]
  obtain ⟨v, hv0, hv⟩ := exists_top C hC
  have hc : 0 < ‖C‖ := norm_pos_iff.2 hC
  set A := (Wᴴ)⁻¹ * C * Wᴴ + (t : ℂ) • (W * C * W⁻¹) with hA
  set y := W *ᵥ v with hy
  set x := W *ᵥ (C *ᵥ v) with hx
  have hy0 : y ≠ 0 := fun h => hv0 (hinj _ h)
  have hx0 : x ≠ 0 := fun h => by
    have h1 := hinj _ h
    rw [← mulVec_mulVec, h1, mulVec_zero] at hv
    rcases smul_eq_zero.1 hv.symm with h | h
    · have : ‖C‖ ^ 2 = 0 := by exact_mod_cast h
      exact hc.ne' (by simpa using this)
    · exact hv0 h
  have e1 : (W * C * W⁻¹) *ᵥ y = x := by
    rw [hy, hx, mulVec_mulVec, mulVec_mulVec, mul_assoc, nonsing_inv_mul _ hd, mul_one]
  have e2 : star x ⬝ᵥ ((Wᴴ)⁻¹ * C * Wᴴ) *ᵥ y = ((‖C‖ ^ 2 : ℝ) : ℂ) * (star y ⬝ᵥ y) := by
    have hdh : IsUnit (Wᴴ).det := by rw [det_conjTranspose]; exact hd.star
    have k2 : star x ⬝ᵥ ((Wᴴ)⁻¹ * C * Wᴴ) *ᵥ y = star ((Cᴴ * C) *ᵥ v) ⬝ᵥ (Wᴴ *ᵥ y) := by
      rw [hx, star_mulVec, dotProduct_mulVec, vecMul_vecMul, ← mul_assoc, ← mul_assoc,
        mul_nonsing_inv _ hdh, one_mul, star_mulVec, star_mulVec, conjTranspose_mul,
        conjTranspose_conjTranspose, dotProduct_mulVec, vecMul_vecMul, vecMul_vecMul, dotProduct_mulVec, vecMul_vecMul,
        hy, dotProduct_mulVec, vecMul_vecMul]
      simp only [mul_assoc]
    rw [k2, hv, star_smul, smul_dotProduct, dotProduct_mulVec, ← star_mulVec, ← hy]
    simp
  have e3 : star x ⬝ᵥ A *ᵥ y =
      ((‖C‖ ^ 2 * ‖WithLp.toLp 2 y‖ ^ 2 + t * ‖WithLp.toLp 2 x‖ ^ 2 : ℝ) : ℂ) := by
    rw [hA, add_mulVec, dotProduct_add, e2, smul_mulVec, e1, dotProduct_smul, dot_self, dot_self]
    push_cast; simp
  have hxp : 0 < ‖WithLp.toLp 2 x‖ := norm_pos_iff.2 (by simpa using hx0)
  have hyp : 0 < ‖WithLp.toLp 2 y‖ := norm_pos_iff.2 (by simpa using hy0)
  have h4 := dot_le A x y
  rw [e3, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h4
  have h5 : √t ^ 2 = t := Real.sq_sqrt ht.le
  have h6 : (2 * √t * ‖C‖) * (‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖) ≤
      ‖A‖ * (‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖) := by
    nlinarith [sq_nonneg (‖C‖ * ‖WithLp.toLp 2 y‖ - √t * ‖WithLp.toLp 2 x‖)]
  exact le_of_mul_le_mul_right h6 (by positivity)

/-- The map `C ↦ W*⁻¹ C W* + t W C W⁻¹`. -/
noncomputable def L {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ where
  toFun C := (Wᴴ)⁻¹ * C * Wᴴ + (t : ℂ) • (W * C * W⁻¹)
  map_add' C D := by simp only [mul_add, add_mul, smul_add]; abel
  map_smul' c C := by
    simp only [mul_smul_comm, smul_mul_assoc, smul_add, RingHom.id_apply, smul_smul, mul_comm c]

lemma L_inj {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (hW : IsUnit W) (t : ℝ) (ht : 0 < t) :
    Function.Injective (L W t) := by
  rw [injective_iff_map_eq_zero]
  intro C hC
  have h := bound W C hW t ht
  change _ ≤ ‖L W t C‖ at h
  rw [hC, norm_zero] at h
  have : 0 < √t := Real.sqrt_pos.2 ht
  by_contra h0
  have := norm_pos_iff.2 h0
  have : 0 < 2 * √t * ‖C‖ := by positivity
  linarith

lemma eqn {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (hW : IsUnit W) (t : ℝ)
    (A C : Matrix (Fin n) (Fin n) ℂ) :
    S W (F W (W * C)) + (t : ℂ) • (W * C) = A * W ↔ L W t C = A := by
  have hd : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).1 hW
  have h1 : S W (F W (W * C)) + (t : ℂ) • (W * C) = L W t C * W := by
    simp only [S, F, L, LinearMap.coe_mk, AddHom.coe_mk, add_mul, smul_mul_assoc]
    rw [← mul_assoc W⁻¹ W C, nonsing_inv_mul _ hd, one_mul, mul_assoc (W * C) W⁻¹ W,
      nonsing_inv_mul _ hd, mul_one]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_nonsing_inv, mul_assoc]
  rw [h1]
  exact hW.mul_left_inj

end W14R

open W14R OMA.S_mo_445329_c2 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_445329_c2.main := by
  intro n W hW
  have hd : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).1 hW
  refine ⟨fun B => ?_, fun X Y => ?_, fun T => ⟨fun h => ⟨T 1, fun X => ?_⟩, ?_⟩, fun t ht A => ?_⟩
  · rw [S, mul_assoc, mul_nonsing_inv _ hd, mul_one]
  · rw [hs_trace, hs_trace]
    simp only [S, F, conjTranspose_mul, conjTranspose_conjTranspose]
    rw [mul_assoc, trace_mul_comm Wᴴ, trace_mul_comm _ X]
    simp only [mul_assoc]
  · simpa using h X 1
  · rintro ⟨C, hC⟩ B X
    rw [hC, hC, mul_assoc]
  · obtain ⟨C, hC⟩ := LinearMap.injective_iff_surjective.1 (L_inj W hW t ht) A
    refine ⟨C, (eqn W hW t A C).2 hC, fun C' h => ?_, hC.symm, ?_⟩
    · exact L_inj W hW t ht (((eqn W hW t A C').1 h).trans hC.symm)
    · rw [← hC]; exact bound W C hW t ht
