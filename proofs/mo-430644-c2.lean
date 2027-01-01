import OMAStatements.S_mo_430644_c2
import Mathlib

namespace X6_430644

open Matrix

theorem fwd (R : Type) [CommRing R] (t m : ℕ) (a : Fin t → Fin (t + 1) → R) (b : Fin t → Fin m → R)
    (c : Fin (t + 1) → Fin m) :
    det (Matrix.of fun i j : Fin (t + 1) => ∑ k, a k i * b k (c j)) = 0 := by
  let A : Matrix (Fin (t + 1)) (Fin (t + 1)) R := Matrix.of fun i k => Fin.lastCases 0 (fun k => a k i) k
  let B : Matrix (Fin (t + 1)) (Fin (t + 1)) R := Matrix.of fun k j => Fin.lastCases 0 (fun k => b k (c j)) k
  have hAB : (Matrix.of fun i j : Fin (t + 1) => ∑ k, a k i * b k (c j)) = A * B := by
    ext i j
    simp [A, B, Matrix.mul_apply, Fin.sum_univ_castSucc]
  have hA : det A = 0 := by
    apply det_eq_zero_of_column_eq_zero (Fin.last t)
    intro i
    simp [A]
  rw [hAB, det_mul, hA, zero_mul]

end X6_430644

open X6_430644 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_430644_c2.main := by
  refine ⟨fwd, ?_⟩
  intro t
  refine ⟨fun k => Pi.single k 1, fun k => Pi.single k 1, ?_⟩
  have : (Matrix.of fun i j : Fin (t + 1) => ∑ k, (Pi.single k (1 : ℤ) : Fin (t + 1) → ℤ) i *
      (Pi.single k (1 : ℤ) : Fin (t + 1) → ℤ) j) = 1 := by
    ext i j
    simp only [of_apply, Pi.single_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single i]
    · by_cases h : i = j
      · subst h; simp
      · simp [h, Matrix.one_apply_ne h, Ne.symm h]
    · intro k _ hk
      simp [Ne.symm hk]
    · simp
  rw [this, det_one]
