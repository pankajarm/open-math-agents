import OMAStatements.S_mo_116105
import Mathlib

namespace OMA_H_S
open OMA.S_mo_116105 Matrix

lemma powN {K : Type} [Field K] (r k : ℕ) (i j : Fin r) :
    ((monodromyMat (K := K) r) ^ k) i j = if i.val + k = j.val then 1 else 0 := by
  induction k generalizing i j with
  | zero => simp [Matrix.one_apply, Fin.ext_iff]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp only [ih]
    simp only [monodromyMat, of_apply]
    by_cases h : i.val + (k+1) = j.val
    · rw [if_pos h, Finset.sum_eq_single (⟨i.val + k, by omega⟩ : Fin r)]
      · simp [show i.val + k + 1 = j.val by omega]
      · intro b _ hb
        have : i.val + k ≠ b.val := fun e => hb (Fin.ext e.symm)
        simp [this]
      · simp
    · rw [if_neg h]
      apply Finset.sum_eq_zero
      intro b _
      by_cases h1 : i.val + k = b.val
      · have : b.val + 1 ≠ j.val := by omega
        simp [this]
      · simp [h1]

lemma rel {K : Type} [Field K] (r m : ℕ) (α q : K) (hq : q ≠ 0) :
    monodromyMat (K := K) r * (frobDiag r α q) ^ m =
      (q⁻¹) ^ m • ((frobDiag r α q) ^ m * monodromyMat (K := K) r) := by
  ext i j
  simp only [frobDiag, diagonal_pow, Matrix.smul_apply, mul_diagonal, diagonal_mul, monodromyMat, of_apply,
    Pi.pow_apply, smul_eq_mul]
  split_ifs with h
  · rw [← h]
    ring
  · simp

lemma det1 {K : Type} [Field K] (r : ℕ) (T : K) (d : Fin r → K) :
    (1 - T • diagonal d).det = ∏ j, (1 - T * d j) := by
  rw [← diagonal_one, ← diagonal_smul, diagonal_sub, det_diagonal]
  simp

end OMA_H_S

open OMA.S_mo_116105 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_116105.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ r α q hq
    refine ⟨by simpa using OMA_H_S.rel r 1 α q hq, ?_⟩
    ext i j
    rw [OMA_H_S.powN, if_neg (by omega)]
    rfl
  · intro K _ r α q v
    have hN : ∀ i : Fin r, (monodromyMat (K := K) r *ᵥ v) i =
        if h : i.val + 1 < r then v ⟨i.val + 1, h⟩ else 0 := by
      intro i
      simp only [mulVec, dotProduct, monodromyMat, of_apply]
      split_ifs with h
      · rw [Finset.sum_eq_single (⟨i.val + 1, h⟩ : Fin r)]
        · simp
        · intro b _ hb
          have : i.val + 1 ≠ b.val := fun e => hb (Fin.ext e.symm)
          simp [this]
        · simp
      · apply Finset.sum_eq_zero
        intro b _
        have : i.val + 1 ≠ b.val := by omega
        simp [this]
    have hk : monodromyMat (K := K) r *ᵥ v = 0 ↔ ∀ j : Fin r, 1 ≤ j.val → v j = 0 := by
      constructor
      · intro h j hj
        have := congrFun h ⟨j.val - 1, by omega⟩
        rw [hN, dif_pos (show j.val - 1 + 1 < r by omega)] at this
        have e : (⟨j.val - 1 + 1, by omega⟩ : Fin r) = j := Fin.ext (by simp; omega)
        rwa [e] at this
      · intro h
        funext i
        rw [hN]
        split_ifs
        · exact h _ (by simp)
        · rfl
    refine ⟨hk, fun hr h => ?_⟩
    funext j
    rw [frobDiag, mulVec_diagonal]
    by_cases hj : 1 ≤ j.val
    · simp [hk.1 h j hj]
    · have : j.val = 0 := by omega
      simp [this]
  · intro K _ r α q T hr
    have h1 : (1 - T • frobDiag r α q).det = ∏ j : Fin r, (1 - T * α * (q⁻¹) ^ (j : ℕ)) := by
      rw [frobDiag, OMA_H_S.det1]
      simp only [mul_assoc]
    refine ⟨h1, ?_⟩
    rw [h1, Fin.prod_univ_eq_prod_range (fun j => 1 - T * α * (q⁻¹) ^ j),
      Finset.range_eq_Ico, Finset.prod_eq_prod_Ico_succ_bot (by omega : 0 < r)]
    simp
  · intro K _ r α q T hq
    refine ⟨OMA_H_S.rel r 2 α q hq, ?_⟩
    rw [frobDiag, diagonal_pow, OMA_H_S.det1]
    apply Finset.prod_congr rfl
    intro j _
    simp only [Pi.pow_apply]
    ring
