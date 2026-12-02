import OMAStatements.S_mo_159779
import Mathlib
namespace OMA.W252
open Matrix

theorem det_sym_blocks {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    (P Q : Matrix n n R) :
    (fromBlocks P Q Q P).det = (P + Q).det * (P - Q).det := by
  have hL : (fromBlocks (1 : Matrix n n R) (0 : Matrix n n R) (-1 : Matrix n n R) (1 : Matrix n n R)).det = 1 := by
    rw [det_fromBlocks_zero₁₂]; simp
  have hR : (fromBlocks (1 : Matrix n n R) (0 : Matrix n n R) (1 : Matrix n n R) (1 : Matrix n n R)).det = 1 := by
    rw [det_fromBlocks_zero₁₂]; simp
  have key : fromBlocks (1 : Matrix n n R) (0 : Matrix n n R) (-1 : Matrix n n R) (1 : Matrix n n R) * fromBlocks P Q Q P *
      fromBlocks (1 : Matrix n n R) (0 : Matrix n n R) (1 : Matrix n n R) (1 : Matrix n n R) = fromBlocks (P + Q) Q (0 : Matrix n n R) (P - Q) := by
    simp only [fromBlocks_multiply]
    congr 1 <;> noncomm_ring
  have := congrArg det key
  rw [det_mul, det_mul, hL, hR, det_fromBlocks_zero₂₁] at this
  simpa using this

theorem charmatrix_add' {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ) :
    charmatrix (A + B) = charmatrix A + -(B.map Polynomial.C) := by
  ext i j
  by_cases h : i = j
  · subst h; simp [charmatrix_apply_eq]; ring
  · simp [charmatrix_apply_ne _ _ _ h]; ring

theorem charmatrix_sub' {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ) :
    charmatrix (A - B) = charmatrix A - -(B.map Polynomial.C) := by
  ext i j
  by_cases h : i = j
  · subst h; simp [charmatrix_apply_eq]; ring
  · simp [charmatrix_apply_ne _ _ _ h]; ring

end OMA.W252

theorem OMA.solution : type_of% @OMA.S_mo_159779.main := by
  intro n A B
  have h : (Matrix.fromBlocks A B B A).charpoly = (A + B).charpoly * (A - B).charpoly := by
    unfold Matrix.charpoly
    rw [Matrix.charmatrix_fromBlocks, OMA.W252.det_sym_blocks, OMA.W252.charmatrix_add',
      OMA.W252.charmatrix_sub']
  refine ⟨h, fun μ => ?_⟩
  rw [h, Polynomial.root_mul]
