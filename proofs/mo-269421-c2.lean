import OMAStatements.S_mo_269421_c2
import Mathlib

namespace W4_269421

open OMA.S_mo_269421_c2 Matrix

lemma swap_toMatrix (R : Type) [CommRing R] (m : ℕ) :
    LinearMap.toMatrix ((Pi.basisFun R (Fin m)).prod (Pi.basisFun R (Fin m)))
      ((Pi.basisFun R (Fin m)).prod (Pi.basisFun R (Fin m))) (swapMap R m) =
      fromBlocks 0 1 1 0 := by
  ext (i | i) (j | j) <;>
    simp [LinearMap.toMatrix_apply, swapMap, Matrix.one_apply, Pi.single_apply]

lemma det_swap_blocks (R : Type) [CommRing R] (m : ℕ) :
    (fromBlocks (0 : Matrix (Fin m) (Fin m) R) (1 : Matrix (Fin m) (Fin m) R)
      (1 : Matrix (Fin m) (Fin m) R) (0 : Matrix (Fin m) (Fin m) R)).det = (-1) ^ m := by
  set I : Matrix (Fin m) (Fin m) R := 1 with hI
  set O : Matrix (Fin m) (Fin m) R := 0 with hO
  have hprod : fromBlocks O I I O * fromBlocks I O I I = fromBlocks I I I O := by
    rw [fromBlocks_multiply]
    simp [hI, hO]
  have h1 : (fromBlocks I O I I).det = 1 := by
    rw [det_fromBlocks_zero₁₂]; simp [hI]
  have h2 : (fromBlocks I I I O).det = (-1) ^ m := by
    rw [hI, hO, det_fromBlocks_one₁₁]
    simp [det_neg]
  have := congrArg Matrix.det hprod
  rw [det_mul, h1, mul_one, h2] at this
  exact this

lemma det_swap (R : Type) [CommRing R] (m : ℕ) : LinearMap.det (swapMap R m) = (-1) ^ m := by
  rw [← LinearMap.det_toMatrix ((Pi.basisFun R (Fin m)).prod (Pi.basisFun R (Fin m))),
    swap_toMatrix, det_swap_blocks]

end W4_269421

theorem OMA.solution : type_of% @OMA.S_mo_269421_c2.main := by
  refine ⟨W4_269421.det_swap, ?_, ?_⟩
  · intro k
    rw [W4_269421.det_swap, pow_mul]
    norm_num
  · rw [W4_269421.det_swap]
    norm_num
