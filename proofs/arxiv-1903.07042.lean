import OMAStatements.S_arxiv_1903_07042
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_1903_07042.main := by
  intro d a m S A₁₁ A₁₂ A₂₁ A₂₂ B₁ B₂ C₁ C₂ D hS hA x dx w u y
  dsimp only
  have hA1 : A₂₂⁻¹ * A₂₂ = 1 := Matrix.nonsing_inv_mul _ hA
  have hA2 : A₂₂ * A₂₂⁻¹ = 1 := Matrix.mul_nonsing_inv _ hA
  have hS1 : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul _ hS
  have hS2 : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv _ hS
  have hw : (0 = A₂₁ *ᵥ x + A₂₂ *ᵥ w + B₂ *ᵥ u) ↔
      w = -(A₂₂⁻¹ *ᵥ (A₂₁ *ᵥ x + B₂ *ᵥ u)) := by
    constructor
    · intro h2
      have := congrArg (fun v => A₂₂⁻¹ *ᵥ v) h2
      simp only [Matrix.mulVec_zero, Matrix.mulVec_add, Matrix.mulVec_mulVec, hA1,
        Matrix.one_mulVec] at this
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      rw [eq_neg_iff_add_eq_zero, this]
      abel
    · intro h
      rw [h]
      simp only [Matrix.mulVec_neg, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
        hA2, Matrix.one_mul]
      abel
  have hdx : (S *ᵥ dx = A₁₁ *ᵥ x + A₁₂ *ᵥ w + B₁ *ᵥ u) ↔
      dx = S⁻¹ *ᵥ (A₁₁ *ᵥ x + A₁₂ *ᵥ w + B₁ *ᵥ u) := by
    constructor
    · intro h
      rw [← h, Matrix.mulVec_mulVec, hS1, Matrix.one_mulVec]
    · intro h
      rw [h, Matrix.mulVec_mulVec, hS2, Matrix.one_mulVec]
  rw [hw, hdx]
  constructor
  · rintro ⟨h1, h2, h3⟩
    subst h2
    refine ⟨?_, rfl, ?_⟩
    · rw [h1]
      simp only [Matrix.mulVec_neg, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.sub_mulVec,
        Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_assoc]
      abel
    · rw [h3]
      simp only [Matrix.mulVec_neg, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.sub_mulVec,
        Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_assoc]
      abel
  · rintro ⟨h1, h2, h3⟩
    subst h2
    refine ⟨?_, rfl, ?_⟩
    · rw [h1]
      simp only [Matrix.mulVec_neg, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.sub_mulVec,
        Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_assoc]
      abel
    · rw [h3]
      simp only [Matrix.mulVec_neg, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.sub_mulVec,
        Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_assoc]
      abel
