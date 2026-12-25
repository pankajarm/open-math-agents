import OMAStatements.S_mo_124552
import Mathlib

namespace OMA_H_S

open Matrix

lemma nn {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ trace (Mᵀ * M) := by
  simp only [trace, diag_apply, mul_apply, transpose_apply]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _

lemma cyc {m n r : ℕ} (Y : Matrix (Fin m) (Fin r) ℝ) (V : Matrix (Fin n) (Fin r) ℝ)
    (h : Vᵀ * V = 1) : trace ((Y * Vᵀ)ᵀ * (Y * Vᵀ)) = trace (Yᵀ * Y) := by
  rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, trace_mul_comm,
    Matrix.mul_assoc, Matrix.mul_assoc, h, Matrix.mul_one]

end OMA_H_S

open Matrix OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_124552.main := by
  intro m n k r l A V1 V2 Om W P h1 h2 h21 hsum hW hPt hPP hPA F
  have h12 : V1ᵀ * V2 = 0 := by
    have := congrArg transpose h21
    simpa using this
  have hA : A = A * V1 * V1ᵀ + A * V2 * V2ᵀ := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_add, hsum, Matrix.mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · set Q := 1 - P with hQ
    have hQt : Qᵀ = Q := by rw [hQ, transpose_sub, transpose_one, hPt]
    have hQQ : Q * Q = Q := by
      rw [hQ]; simp [Matrix.sub_mul, Matrix.mul_sub, hPP]
    have hQA : Q * (A * Om) = 0 := by
      rw [hQ, Matrix.sub_mul, Matrix.one_mul, hPA, sub_self]
    set Z := A * V2 * (V2ᵀ * Om) * W with hZ
    set Y := A * V2 with hY
    have key : Q * (A * V1) = - (Q * Z) := by
      have e : A * Om = A * V1 * (V1ᵀ * Om) + Y * (V2ᵀ * Om) := by
        conv_lhs => rw [hA]
        rw [Matrix.add_mul]
        simp only [Matrix.mul_assoc, hY]
      have := congrArg (fun M => Q * M * W) e
      simp only [hQA, Matrix.zero_mul, Matrix.mul_add, Matrix.add_mul] at this
      have e1 : Q * (A * V1 * (V1ᵀ * Om)) * W = Q * (A * V1) := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc (A * V1), hW, Matrix.mul_one]
      have e2 : Q * (Y * (V2ᵀ * Om)) * W = Q * Z := by
        rw [Matrix.mul_assoc, hZ]
      rw [e1, e2] at this
      exact eq_neg_of_add_eq_zero_left this.symm
    set X := Y * V2ᵀ - Z * V1ᵀ with hX
    have hQX : Q * A = Q * X := by
      conv_lhs => rw [hA]
      rw [Matrix.mul_add, hX, Matrix.mul_sub, ← Matrix.mul_assoc Q (A * V1), key,
        Matrix.neg_mul, Matrix.mul_assoc Q Z, hY]
      abel
    have le : F (Q * X) ≤ F X := by
      have hs : F X = F (Q * X) + F (P * X) := by
        have hPQ : P = 1 - Q := by rw [hQ]; abel
        have a1 : (Q * X)ᵀ * (Q * X) = Xᵀ * (Q * X) := by
          rw [transpose_mul, hQt, Matrix.mul_assoc, ← Matrix.mul_assoc Q Q, hQQ]
        have a2 : (P * X)ᵀ * (P * X) = Xᵀ * (P * X) := by
          rw [transpose_mul, hPt, Matrix.mul_assoc, ← Matrix.mul_assoc P P, hPP]
        simp only [F]
        rw [a1, a2, ← trace_add, ← Matrix.mul_add, ← Matrix.add_mul, hPQ]
        rw [add_sub_cancel, Matrix.one_mul]
      have := nn (P * X)
      simp only [F] at hs ⊢
      linarith
    have pyth : F X = F (Y * V2ᵀ) + F (Z * V1ᵀ) := by
      have c1 : trace ((Y * V2ᵀ)ᵀ * (Z * V1ᵀ)) = 0 := by
        rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, trace_mul_comm,
          Matrix.mul_assoc, Matrix.mul_assoc, h12, Matrix.mul_zero, Matrix.mul_zero, trace_zero]
      have c2 : trace ((Z * V1ᵀ)ᵀ * (Y * V2ᵀ)) = 0 := by
        rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, trace_mul_comm,
          Matrix.mul_assoc, Matrix.mul_assoc, h21, Matrix.mul_zero, Matrix.mul_zero, trace_zero]
      simp only [F, hX, transpose_sub, Matrix.sub_mul, Matrix.mul_sub, trace_sub, c1, c2]
      ring
    rw [hQX]
    exact le.trans_eq pyth
  · exact cyc (A * V2) V2 h2
  · exact cyc _ V1 h1
  · intro h0
    have e : A = A * V1 * V1ᵀ := by
      conv_lhs => rw [hA, h0, Matrix.zero_mul, add_zero]
    have e2 : A * Om = A * V1 * (V1ᵀ * Om) := by
      conv_lhs => rw [e]
      simp only [Matrix.mul_assoc]
    have e3 : A * V1 = A * Om * W := by
      rw [e2, Matrix.mul_assoc (A * V1), hW, Matrix.mul_one]
    have e4 : P * (A * V1) = A * V1 := by
      rw [e3, ← Matrix.mul_assoc P, hPA]
    conv_lhs => rw [e]
    rw [← Matrix.mul_assoc, e4, ← e]
