import OMAStatements.S_mo_478267
import Mathlib
-- Credit: @pankajarm

namespace OMA.X212B
open OMA.S_mo_478267

lemma entry_skew {K : Type} [Field K] {n : ℕ} {A : Matrix (Fin n) (Fin n) K}
    (h : isSkewSymm A) (i j : Fin n) : A j i = - A i j := by
  have := congrFun (congrFun h i) j
  simpa [Matrix.transpose_apply] using this

lemma entry_symm {K : Type} [Field K] {n : ℕ} {A : Matrix (Fin n) (Fin n) K}
    (h : isSymm A) (i j : Fin n) : A j i = A i j := by
  have := congrFun (congrFun h i) j
  simpa [Matrix.transpose_apply] using this

lemma frob_swap {K : Type} [Field K] {n : ℕ} (A B : Matrix (Fin n) (Fin n) K) :
    frobPairing A B = ∑ i : Fin n, ∑ j : Fin n, A j i * B j i := by
  unfold frobPairing
  exact Finset.sum_comm

lemma skew_symm_zero {K : Type} [Field K] (h2 : (2 : K) ≠ 0) {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) K) (hA : isSkewSymm A) (hB : isSymm B) :
    frobPairing A B = 0 := by
  have h1 := frob_swap A B
  have h3 : (∑ i : Fin n, ∑ j : Fin n, A j i * B j i) = - frobPairing A B := by
    unfold frobPairing
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [entry_skew hA, entry_symm hB]; ring
  have h4 : (2 : K) * frobPairing A B = 0 := by
    rw [two_mul]; nth_rewrite 2 [h1]; rw [h3]; ring
  rcases mul_eq_zero.mp h4 with h | h
  · exact absurd h h2
  · exact h

lemma frob_comm {K : Type} [Field K] {n : ℕ} (A B : Matrix (Fin n) (Fin n) K) :
    frobPairing A B = frobPairing B A := by
  unfold frobPairing; simp only [mul_comm]

def eij {K : Type} [Field K] {n : ℕ} (i j : Fin n) (e : K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun a b => (if a = i then (if b = j then 1 else 0) else 0) +
    e * (if a = j then (if b = i then 1 else 0) else 0)

lemma frob_eij {K : Type} [Field K] {n : ℕ} (i j : Fin n) (e : K) (B : Matrix (Fin n) (Fin n) K) :
    frobPairing (eij i j e) B = B i j + e * B j i := by
  unfold frobPairing eij
  simp only [Matrix.of_apply, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum,
    ite_mul, one_mul, zero_mul]
  simp [Finset.sum_ite_eq']

lemma eij_skew {K : Type} [Field K] {n : ℕ} (i j : Fin n) : isSkewSymm (eij i j (-1 : K)) := by
  unfold isSkewSymm eij
  ext a b
  simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.neg_apply]
  split_ifs <;> ring

lemma eij_symm {K : Type} [Field K] {n : ℕ} (i j : Fin n) : isSymm (eij i j (1 : K)) := by
  unfold isSymm eij
  ext a b
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  split_ifs <;> ring

theorem sol : type_of% @OMA.S_mo_478267.main := by
  intro K _ h2 n
  refine ⟨fun B => ⟨fun hB A hA => skew_symm_zero h2 A B hA hB, fun h => ?_⟩,
    fun A => ⟨fun hA B hB => skew_symm_zero h2 A B hA hB, fun h => ?_⟩, fun M => ?_⟩
  · ext i j
    have := h _ (eij_skew i j)
    rw [frob_eij] at this
    simp only [Matrix.transpose_apply]
    linear_combination -this
  · ext i j
    have := h _ (eij_symm j i)
    rw [frob_comm, frob_eij] at this
    simp only [Matrix.transpose_apply, Matrix.neg_apply]
    linear_combination this
  · refine ⟨((2 : K)⁻¹ • (M - M.transpose), (2 : K)⁻¹ • (M + M.transpose)), ⟨?_, ?_, ?_⟩, ?_⟩
    · unfold isSkewSymm; ext i j
      simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.sub_apply,
        smul_eq_mul]; ring
    · unfold isSymm; ext i j
      simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
    · ext i j
      simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
        smul_eq_mul]
      field_simp; ring
    · rintro ⟨X, Y⟩ ⟨hX, hY, hXY⟩
      have e1 := fun i j => congrFun (congrFun hXY i) j
      simp only [Matrix.add_apply] at e1
      have hx : ∀ i j, X j i = - X i j := entry_skew hX
      have hy : ∀ i j, Y j i = Y i j := entry_symm hY
      ext i j
      · simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
        rw [← e1 i j, ← e1 j i, hx i j, hy i j]; field_simp; ring
      · simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
        rw [← e1 i j, ← e1 j i, hx i j, hy i j]; field_simp; ring

end OMA.X212B

theorem OMA.solution : type_of% @OMA.S_mo_478267.main := OMA.X212B.sol
