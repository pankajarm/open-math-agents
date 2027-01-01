import OMAStatements.S_mo_256440_c2
import Mathlib

open Matrix

namespace GeomSumAug

theorem step {n : ℕ} (v w : Fin n → ℤ) (A : Matrix (Fin n) (Fin n) ℤ) :
    Sum.elim w 1 ᵥ* OMA.S_mo_256440_c2.aug v A = Sum.elim (w ᵥ* A + v) 1 := by
  funext j
  rcases j with j | j
  · simp [OMA.S_mo_256440_c2.aug, vecMul, dotProduct, Fintype.sum_sum_type, fromBlocks,
      replicateRow, add_comm]
  · simp [OMA.S_mo_256440_c2.aug, vecMul, dotProduct, Fintype.sum_sum_type, fromBlocks]

theorem geom {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1 + 1), A ^ i = (∑ i ∈ Finset.range (k + 1), A ^ i) * A + 1 := by
  rw [Finset.sum_range_succ', Finset.sum_mul, pow_zero]
  congr 1

theorem orbit {n : ℕ} (v : Fin n → ℤ) (A : Matrix (Fin n) (Fin n) ℤ) (k : ℕ) :
    Sum.elim v 1 ᵥ* (OMA.S_mo_256440_c2.aug v A) ^ k =
      Sum.elim (v ᵥ* ∑ i ∈ Finset.range (k + 1), A ^ i) 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← vecMul_vecMul, ih, step, geom, vecMul_add, ← vecMul_vecMul, vecMul_one]

end GeomSumAug

theorem OMA.solution : type_of% @OMA.S_mo_256440_c2.main := by
  intro n v A
  refine ⟨?_, GeomSumAug.orbit v A, ?_⟩
  · rw [isUnit_iff_isUnit_det, isUnit_iff_isUnit_det (OMA.S_mo_256440_c2.aug v A),
      OMA.S_mo_256440_c2.aug, det_fromBlocks_zero₁₂, det_one, mul_one]
  · intro H
    simp only [GeomSumAug.orbit, Sum.elim_inl]
