import OMAStatements.S_mo_77549
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_77549.main := by
  intro n A B hA _ hMP
  obtain ⟨h1, h2, h3, h4⟩ := hMP
  have hT : A.transpose = A := by
    have := hA.1
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  -- P = A * B symmetric, Q = B * A symmetric
  have hP : B.transpose * A = A * B := by
    rw [← h3, Matrix.transpose_mul, hT]
  have hQ : A * B.transpose = B * A := by
    rw [← h4, Matrix.transpose_mul, hT]
  have hAAB : A * (A * B) = A := by
    have : (A * B * A).transpose = A := by rw [h1, hT]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hT, hP] at this
    rw [← Matrix.mul_assoc]; simpa [Matrix.mul_assoc] using this
  have hBAA : B * A * A = A := by
    have : (A * B * A).transpose = A := by rw [h1, hT]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hT] at this
    rw [← hQ, Matrix.mul_assoc, ← Matrix.mul_assoc] at *
    simpa [Matrix.mul_assoc] using this
  have hBBA : B * B.transpose * A = B := by
    rw [Matrix.mul_assoc, hP, ← Matrix.mul_assoc, h2]
  intro e
  have key : ∀ z : Fin n → ℝ, (A * A * A) *ᵥ z = A *ᵥ e → B *ᵥ e = A *ᵥ z := by
    intro z hz
    calc B *ᵥ e = (B * B.transpose * A) *ᵥ e := by rw [hBBA]
      _ = (B * B.transpose) *ᵥ (A *ᵥ e) := by rw [Matrix.mulVec_mulVec]
      _ = (B * B.transpose) *ᵥ ((A * A * A) *ᵥ z) := by rw [hz]
      _ = (B * B.transpose * A * A * A) *ᵥ z := by
          rw [Matrix.mulVec_mulVec]; simp only [Matrix.mul_assoc]
      _ = A *ᵥ z := by rw [hBBA, hBAA]
  rw [hT]
  constructor
  · intro hs
    have hz : (A * A * A) *ᵥ ((B * B) *ᵥ e) = A *ᵥ e := by
      rw [Matrix.mulVec_mulVec]
      have : A * A * A * (B * B) = A := by
        calc A * A * A * (B * B) = A * (A * (A * B)) * B := by
              simp only [Matrix.mul_assoc]
          _ = A := by rw [hAAB, Matrix.mul_assoc, hAAB]
      rw [this]
    refine ⟨(B * B) *ᵥ e, hz, ?_⟩
    rw [← key _ hz]; exact hs
  · rintro ⟨z, hz, hs⟩
    rw [key z hz]; exact hs
