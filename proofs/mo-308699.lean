import OMAStatements.S_mo_308699
import Mathlib
-- Credit: @pankajarm

namespace OMA.X308699

open OMA.S_mo_308699

theorem inv_upper (k : Type) [CommRing k] (n : ℕ) (g : Matrix.GeneralLinearGroup (Fin n) k)
    (hg : isUpperTri (g : Matrix (Fin n) (Fin n) k)) :
    isUpperTri ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) k) : Matrix (Fin n) (Fin n) k) := by
  have hb : Matrix.BlockTriangular (g : Matrix (Fin n) (Fin n) k) id := fun i j h => hg i j h
  let _ : Invertible (g : Matrix (Fin n) (Fin n) k) := Units.invertible g
  have := Matrix.blockTriangular_inv_of_blockTriangular hb
  intro i j hij
  rw [Matrix.coe_units_inv]
  exact this hij

theorem hess (k : Type) [CommRing k] (n : ℕ) (A G X : Matrix (Fin n) (Fin n) k)
    (hA : isUpperTri A) (hG : isUpperTri G) (hX : isHessenberg X) :
    isHessenberg (A * X * G) := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases hl : j < l
  · rw [hG l j hl, mul_zero]
  · rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_eq_zero fun m _ => ?_
    by_cases hm : m < i
    · rw [hA i m hm]; ring
    · have : l.val + 1 < m.val := by
        simp only [not_lt, Fin.le_def] at hl hm; omega
      rw [hX m l this]; ring

theorem solve : type_of% @OMA.S_mo_308699.main := by
  intro k _ n g hg
  exact ⟨inv_upper k n g hg, fun X hX => hess k n _ _ X (inv_upper k n g hg) hg hX⟩

end OMA.X308699

theorem OMA.solution : type_of% @OMA.S_mo_308699.main := OMA.X308699.solve
