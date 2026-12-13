import OMAStatements.S_mo_461746
import Mathlib
-- Credit: @pankajarm

open Matrix

namespace X199w8B

lemma starI : star Complex.I = -Complex.I := by
  simp

lemma conjT_c {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (hA : Aᴴ = -A) (hB : Bᴴ = -B) :
    (A + Complex.I • B)ᴴ = -A + Complex.I • B := by
  rw [conjTranspose_add, conjTranspose_smul, hA, hB, starI, neg_smul, smul_neg, neg_neg]

lemma recA {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (hA : Aᴴ = -A) (hB : Bᴴ = -B) :
    A = (1 / 2 : ℂ) • ((A + Complex.I • B) - (A + Complex.I • B)ᴴ) := by
  rw [conjT_c A B hA hB]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, smul_eq_mul]
  ring

lemma recB {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (hA : Aᴴ = -A) (hB : Bᴴ = -B) :
    B = (-(Complex.I / 2)) • ((A + Complex.I • B) + (A + Complex.I • B)ᴴ) := by
  rw [conjT_c A B hA hB]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, smul_eq_mul]
  ring_nf
  rw [Complex.I_sq]
  ring

end X199w8B

theorem OMA.solution : type_of% @OMA.S_mo_461746.main := by
  intro n
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro A B
    refine ⟨?_, ?_⟩
    · simp only [OMA.S_mo_461746.lieBracket, conjTranspose_sub, conjTranspose_mul, A.2.1, B.2.1,
        neg_mul_neg]
      abel
    · simp only [OMA.S_mo_461746.lieBracket, trace_sub, trace_mul_comm A.1 B.1, sub_self]
  · intro p q h
    have h' : p.1.1 + Complex.I • p.2.1 = q.1.1 + Complex.I • q.2.1 := by
      have := congrArg Subtype.val h
      simpa [OMA.S_mo_461746.complexify] using this
    have e1 : p.1.1 = q.1.1 := by
      rw [X199w8B.recA p.1.1 p.2.1 p.1.2.1 p.2.2.1, X199w8B.recA q.1.1 q.2.1 q.1.2.1 q.2.2.1, h']
    have e2 : p.2.1 = q.2.1 := by
      rw [X199w8B.recB p.1.1 p.2.1 p.1.2.1 p.2.2.1, X199w8B.recB q.1.1 q.2.1 q.1.2.1 q.2.2.1, h']
    exact Prod.ext (Subtype.ext e1) (Subtype.ext e2)
  · intro M
    have htr : (M.1ᴴ).trace = 0 := by
      rw [trace_conjTranspose, M.2, star_zero]
    refine ⟨(⟨(1 / 2 : ℂ) • (M.1 - M.1ᴴ), ?_, ?_⟩, ⟨(-(Complex.I / 2)) • (M.1 + M.1ᴴ), ?_, ?_⟩), ?_⟩
    · rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
      ext i j
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, smul_eq_mul]
      simp
      ring
    · rw [trace_smul, trace_sub, M.2, htr]; simp
    · rw [conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose]
      ext i j
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, smul_eq_mul, star_neg, star_div₀,
        X199w8B.starI]
      simp
      ring
    · rw [trace_smul, trace_add, M.2, htr]; simp
    · apply Subtype.ext
      simp only [OMA.S_mo_461746.complexify]
      ext i j
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
      ring_nf
      rw [Complex.I_sq]
      ring
  · intro p q
    simp only [OMA.S_mo_461746.complexify, OMA.S_mo_461746.lieBracket, add_mul, mul_add,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, smul_sub, smul_add, neg_smul,
      one_smul]
    abel
