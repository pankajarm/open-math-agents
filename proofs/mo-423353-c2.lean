import OMAStatements.S_mo_423353_c2
import Mathlib

namespace KentGsvd
open Matrix OMA.S_mo_423353_c2

variable {n : ℕ}

abbrev Mn (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev En (n : ℕ) := EuclideanSpace ℂ (Fin n)

/-- matrix with prescribed orthonormal columns -/
noncomputable def colMat (b : OrthonormalBasis (Fin n) ℂ (En n)) : Mn n := fun i j => b j i

lemma colMat_unitary (b : OrthonormalBasis (Fin n) ℂ (En n)) :
    colMat b ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j
  have h := orthonormal_iff_ite.mp b.orthonormal i j
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h
  rw [Matrix.mul_apply, Matrix.one_apply, ← h]
  simp [colMat, dotProduct, mul_comm]

/-- a matrix with orthogonal columns is unitary times nonnegative diagonal -/
lemma factor_of_diag (B : Mn n) (h : (Bᴴ * B).IsDiag) :
    ∃ U ∈ Matrix.unitaryGroup (Fin n) ℂ, ∃ d : Fin n → ℝ, (∀ i, 0 ≤ d i) ∧
      B = U * Matrix.diagonal (fun i => (d i : ℂ)) := by
  let c : Fin n → En n := fun j => WithLp.toLp 2 (fun i => B i j)
  have hc : ∀ i j, i ≠ j → inner ℂ (c i) (c j) = 0 := by
    intro i j hij
    have : (Bᴴ * B) i j = 0 := h hij
    rw [Matrix.mul_apply] at this
    rw [EuclideanSpace.inner_eq_star_dotProduct, ← this]
    simp [c, dotProduct, mul_comm]
  let s : Set (Fin n) := {j | c j ≠ 0}
  let v : Fin n → En n := fun j => ((‖c j‖⁻¹ : ℝ) : ℂ) • c j
  have hv : Orthonormal ℂ (fun j : s => v j) := by
    constructor
    · rintro ⟨j, hj⟩
      have hj' : ‖c j‖ ≠ 0 := norm_ne_zero_iff.mpr hj
      simp only [v, norm_smul, Complex.norm_real, norm_inv, norm_norm]
      exact inv_mul_cancel₀ hj'
    · rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
      have : i ≠ j := fun e => hij (Subtype.ext e)
      simp only [v, inner_smul_left, inner_smul_right, hc i j this, mul_zero]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (ι := Fin n) (𝕜 := ℂ) (E := En n) (by simp) (v := v) (s := s) hv
  refine ⟨colMat b, colMat_unitary b, fun j => ‖c j‖, fun j => norm_nonneg _, ?_⟩
  ext i j
  rw [Matrix.mul_diagonal]
  by_cases hj : c j = 0
  · have : B i j = 0 := by
      have := congrArg (fun w : En n => w i) hj
      simpa [c] using this
    simp [this, hj]
  · have hj' : (‖c j‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hj
    have h1 : b j i = v j i := by rw [hb j hj]
    change B i j = b j i * _
    rw [h1]
    change B i j = ((‖c j‖⁻¹ : ℝ) : ℂ) * B i j * _
    push_cast
    field_simp

lemma right_iff (A X : Mn n) (hX : X ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    IsRightFactor A X ↔ (Xᴴ * (Aᴴ * A) * X).IsDiag := by
  have hX1 : Xᴴ * X = 1 := Matrix.mem_unitaryGroup_iff'.mp hX
  have hX2 : X * Xᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hX
  have e : Xᴴ * (Aᴴ * A) * X = (A * X)ᴴ * (A * X) := by
    rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  rw [e]
  constructor
  · rintro ⟨U, hU, d, -, h⟩
    have hU1 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
    have h2 : A * X = U * Matrix.diagonal (fun i => (d i : ℂ)) := by
      rw [h, Matrix.mul_assoc, hX1, Matrix.mul_one]
    rw [h2, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU1,
      Matrix.one_mul, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    exact Matrix.isDiag_diagonal _
  · intro h
    obtain ⟨U, hU, d, hd, h2⟩ := factor_of_diag _ h
    refine ⟨U, hU, d, hd, ?_⟩
    rw [← h2, Matrix.mul_assoc, hX2, Matrix.mul_one]

/-- commuting Hermitian matrices have a common unitary diagonalisation -/
lemma joint (H K : Mn n) (hH : H.IsHermitian) (hK : K.IsHermitian) (hc : H * K = K * H) :
    ∃ X ∈ Matrix.unitaryGroup (Fin n) ℂ, (Xᴴ * H * X).IsDiag ∧ (Xᴴ * K * X).IsDiag := by
  let S : En n →ₗ[ℂ] En n := Matrix.toEuclideanLin H
  let T : En n →ₗ[ℂ] En n := Matrix.toEuclideanLin K
  have hS : S.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  have hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hK
  have hST : Commute S T := by
    change S * T = T * S
    ext v i
    have := congrArg (fun M : Mn n => (M *ᵥ (WithLp.ofLp v)) i) hc
    simpa [S, T, Matrix.toEuclideanLin_apply, Matrix.mulVec_mulVec] using this
  classical
  let V : Module.End.Eigenvalues S × Module.End.Eigenvalues T → Submodule ℂ (En n) :=
    fun p => Module.End.eigenspace S (p.1 : ℂ) ⊓ Module.End.eigenspace T (p.2 : ℂ)
  have hfam : OrthogonalFamily ℂ (fun p => V p) fun p => (V p).subtypeₗᵢ := by
    intro p q hpq v w
    by_cases h1 : (p.1 : ℂ) = q.1
    · have h2 : (p.2 : ℂ) ≠ q.2 := fun h2 =>
        hpq (Prod.ext (Subtype.ext h1) (Subtype.ext h2))
      exact hT.orthogonalFamily_eigenspaces h2 ⟨v, v.2.2⟩ ⟨w, w.2.2⟩
    · exact hS.orthogonalFamily_eigenspaces h1 ⟨v, v.2.1⟩ ⟨w, w.2.1⟩
  have htop : (⨆ p, V p) = ⊤ := by
    rw [eq_top_iff, ← LinearMap.IsSymmetric.iSup_iSup_eigenspace_inf_eigenspace_eq_top_of_commute
      hS hT hST]
    refine iSup_le fun a => iSup_le fun b => ?_
    by_cases ha : Module.End.HasEigenvalue S a
    · by_cases hb : Module.End.HasEigenvalue T b
      · exact le_iSup V (⟨a, ha⟩, ⟨b, hb⟩)
      · rw [Module.End.hasEigenvalue_iff, not_not] at hb
        simp [hb]
    · rw [Module.End.hasEigenvalue_iff, not_not] at ha
      simp [ha]
  have hint : DirectSum.IsInternal V := by
    rw [hfam.isInternal_iff, htop, Submodule.top_orthogonal_eq_bot]
  have hn : Module.finrank ℂ (En n) = n := by simp
  let b := hint.subordinateOrthonormalBasis hn hfam
  have hb : ∀ j, ∃ μ ν : ℂ, S (b j) = μ • b j ∧ T (b j) = ν • b j := by
    intro j
    have := hint.subordinateOrthonormalBasis_subordinate hn j hfam
    exact ⟨_, _, Module.End.mem_eigenspace_iff.mp this.1, Module.End.mem_eigenspace_iff.mp this.2⟩
  have key : ∀ (M : Mn n), (∀ j, ∃ μ : ℂ, Matrix.toEuclideanLin M (b j) = μ • b j) →
      ((colMat b)ᴴ * M * colMat b).IsDiag := by
    intro M hM
    choose μ hμ using hM
    have h1 : M * colMat b = colMat b * Matrix.diagonal μ := by
      ext i j
      have := congrArg (fun w : En n => w i) (hμ j)
      rw [Matrix.mul_diagonal]
      simpa [Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct, colMat, Matrix.mul_apply,
        mul_comm] using this
    have h2 : (colMat b)ᴴ * colMat b = 1 := Matrix.mem_unitaryGroup_iff'.mp (colMat_unitary b)
    rw [Matrix.mul_assoc, h1, ← Matrix.mul_assoc, h2, Matrix.one_mul]
    exact Matrix.isDiag_diagonal _
  exact ⟨colMat b, colMat_unitary b,
    key H fun j => let ⟨μ, _, h, _⟩ := hb j; ⟨μ, h⟩,
    key K fun j => let ⟨_, ν, _, h⟩ := hb j; ⟨ν, h⟩⟩

lemma comm_of_diag (H K X : Mn n) (hX : X ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (h1 : (Xᴴ * H * X).IsDiag) (h2 : (Xᴴ * K * X).IsDiag) : H * K = K * H := by
  have hX2 : X * Xᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hX
  have back : ∀ P Q : Mn n, X * ((Xᴴ * P * X) * (Xᴴ * Q * X)) * Xᴴ = P * Q := by
    intro P Q
    calc X * ((Xᴴ * P * X) * (Xᴴ * Q * X)) * Xᴴ
        = (X * Xᴴ) * P * (X * Xᴴ) * Q * (X * Xᴴ) := by simp only [Matrix.mul_assoc]
      _ = P * Q := by simp [hX2]
  rw [← back H K, ← back K H, ← h1.diagonal_diag, ← h2.diagonal_diag,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  simp only [mul_comm]

end KentGsvd

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_423353_c2.main := by
  intro n A₁ A₂
  refine ⟨fun X hX => and_congr (KentGsvd.right_iff A₁ X hX) (KentGsvd.right_iff A₂ X hX), ?_⟩
  constructor
  · rintro ⟨X, hX, h1, h2⟩
    exact KentGsvd.comm_of_diag _ _ X hX ((KentGsvd.right_iff A₁ X hX).mp h1)
      ((KentGsvd.right_iff A₂ X hX).mp h2)
  · intro h
    obtain ⟨X, hX, h1, h2⟩ := KentGsvd.joint _ _ (Matrix.isHermitian_conjTranspose_mul_self A₁)
      (Matrix.isHermitian_conjTranspose_mul_self A₂) h
    exact ⟨X, hX, (KentGsvd.right_iff A₁ X hX).mpr h1, (KentGsvd.right_iff A₂ X hX).mpr h2⟩
