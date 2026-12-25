import OMAStatements.S_mo_417294
import Mathlib

namespace OMA_H_S
open OMA.S_mo_417294

variable {R : Type} [Ring R] {n : ℕ} (α : Fin n → Rˣ)

lemma ev_app (u v : FreeWord n) : evalWord α (u ++ v) = evalWord α u * evalWord α v := by
  induction u with
  | nil => simp [evalWord]
  | cons p u ih =>
    obtain ⟨i, b⟩ := p
    cases b <;> simp [evalWord, ih, mul_assoc]

lemma fd_app (j : Fin n) (u v : FreeWord n) :
    foxDeriv α j (u ++ v) = foxDeriv α j u + (evalWord α u : R) * foxDeriv α j v := by
  induction u with
  | nil => simp [evalWord, foxDeriv]
  | cons p u ih =>
    obtain ⟨i, b⟩ := p
    cases b <;> simp [evalWord, foxDeriv, ih, mul_add, mul_assoc, add_assoc]

lemma inv_cons (p : Fin n × Bool) (w : FreeWord n) :
    invWord (p :: w) = invWord w ++ [(p.1, !p.2)] := by
  simp [invWord]

lemma ev_inv (w : FreeWord n) : evalWord α (invWord w) = (evalWord α w)⁻¹ := by
  induction w with
  | nil => simp [invWord, evalWord]
  | cons p u ih =>
    obtain ⟨i, b⟩ := p
    rw [inv_cons, ev_app, ih]
    cases b <;> simp [evalWord, mul_inv_rev]

lemma fd_inv (j : Fin n) (w : FreeWord n) :
    foxDeriv α j (invWord w) = -(((evalWord α w)⁻¹ : Rˣ) : R) * foxDeriv α j w := by
  induction w with
  | nil => simp [invWord, foxDeriv]
  | cons p u ih =>
    obtain ⟨i, b⟩ := p
    rw [inv_cons, fd_app, ih, ev_inv]
    cases b <;> by_cases h : i = j <;>
      simp [evalWord, foxDeriv, h, mul_inv_rev, mul_add, mul_assoc, add_comm]

lemma fund (w : FreeWord n) :
    ∑ j : Fin n, foxDeriv α j w * ((α j : R) - 1) = (evalWord α w : R) - 1 := by
  induction w with
  | nil => simp [foxDeriv, evalWord]
  | cons p u ih =>
    obtain ⟨i, b⟩ := p
    cases b
    · simp only [foxDeriv, evalWord, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, ih,
        ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Units.val_mul]
      rw [neg_mul, mul_sub, mul_sub, Units.inv_mul, mul_one]
      abel
    · simp only [foxDeriv, evalWord, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, ih,
        ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Units.val_mul, one_mul]
      rw [mul_sub, mul_one]
      abel

lemma cancel (j i : Fin n) (b : Bool) (u v : FreeWord n) :
    foxDeriv α j (u ++ [(i, b), (i, !b)] ++ v) = foxDeriv α j (u ++ v) := by
  have h1 : foxDeriv α j [(i, b), (i, !b)] = 0 := by
    cases b <;> by_cases h : i = j <;> simp [foxDeriv, h]
  have h2 : evalWord α [(i, b), (i, !b)] = 1 := by
    cases b <;> simp [evalWord]
  rw [fd_app, fd_app, ev_app, h1, h2, fd_app α j u v]; simp

lemma comm (j : Fin n) (u v : FreeWord n) :
    foxDeriv α j (commWord u v) =
      (1 - (evalWord α (u ++ v ++ invWord u) : R)) * foxDeriv α j u +
      ((evalWord α u : R) - (evalWord α (commWord u v) : R)) * foxDeriv α j v := by
  unfold commWord
  simp only [fd_app, fd_inv, ev_app, ev_inv, Units.val_mul, neg_mul, mul_neg, sub_mul, one_mul,
    mul_assoc]
  abel

end OMA_H_S

open OMA.S_mo_417294 in
theorem OMA.solution : type_of% @OMA.S_mo_417294.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro R _ n α
    exact ⟨OMA_H_S.fd_app α, OMA_H_S.fd_inv α,
      fun j i u v => ⟨OMA_H_S.cancel α j i true u v, OMA_H_S.cancel α j i false u v⟩,
      OMA_H_S.fund α, OMA_H_S.comm α⟩
  · intro R _ A B h α
    have h0 : α 0 = A := rfl
    have h1 : α 1 = B := rfl
    have hR : (A:R) * B * A = B * A * B := by
      have := congrArg Units.val h
      simpa using this
    have e : evalWord α trefoilRelator = 1 := by
      have : evalWord α trefoilRelator = (A * B * A) * (B * A * B)⁻¹ := by
        simp [trefoilRelator, evalWord, h0, h1, mul_inv_rev, mul_assoc]
      rw [this, h, mul_inv_cancel]
    have k1 : (A:R) * (B * (A * ((B⁻¹ : Rˣ) : R))) = B * A := by
      have : A * (B * (A * B⁻¹)) = B * A := by
        rw [← mul_assoc, ← mul_assoc, h, mul_inv_cancel_right]
      simpa using congrArg Units.val this
    have k2 : (A:R) * (B * (A * (((B⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)))) = B := by
      have : A * (B * (A * (B⁻¹ * A⁻¹))) = B := by
        rw [← mul_assoc, ← mul_assoc, ← mul_assoc, h, mul_inv_cancel_right, mul_inv_cancel_right]
      simpa using congrArg Units.val this
    have k3 : (A:R) * (((B⁻¹ : Rˣ) : R)) = ((B⁻¹ : Rˣ) : R) * (((A⁻¹ : Rˣ) : R) * (B * A)) := by
      have : A * B⁻¹ = B⁻¹ * (A⁻¹ * (B * A)) := by
        rw [← mul_assoc, ← mul_inv_rev, eq_inv_mul_iff_mul_eq, ← mul_assoc, eq_comm,
          ← mul_inv_eq_iff_eq_mul, inv_inv, ← h]
      simpa using congrArg Units.val this
    have d0 : foxDeriv α 0 trefoilRelator = 1 - (B : R) + (A : R) * (B : R) := by
      simp [trefoilRelator, foxDeriv, h0, h1, mul_add, k2]
      abel
    have d1 : foxDeriv α 1 trefoilRelator = -1 + (A : R) - (B : R) * (A : R) := by
      have l : (A:R) * (B * (A * (((B⁻¹ : Rˣ) : R) * (((A⁻¹ : Rˣ) : R) * ((B⁻¹ : Rˣ) : R))))) = 1 := by
        have : A * (B * (A * (B⁻¹ * (A⁻¹ * B⁻¹)))) = 1 := by
          simp only [← mul_assoc]
          rw [h,
            mul_inv_cancel_right, mul_inv_cancel_right, mul_inv_cancel]
        simpa using congrArg Units.val this
      simp [trefoilRelator, foxDeriv, h0, h1, mul_add, k1, l]
      abel
    refine ⟨d0, d1, ?_⟩
    have := OMA_H_S.fund α trefoilRelator
    rw [Fin.sum_univ_two, e, h0, h1] at this
    simpa using this
  · refine ⟨by decide, by decide, by simp [trefoilMatA, Matrix.det_fin_two],
      by simp [trefoilMatB, Matrix.det_fin_two], ?_⟩
    intro R _ t A_R B_R
    have hA : A_R = !![1, 1; 0, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A_R, trefoilMatA]
    have hB : B_R = !![1, 0; -1, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [B_R, trefoilMatB]
    rw [hA, hB]
    constructor <;> simp [Matrix.det_fin_two, Matrix.one_fin_two] <;> ring
  · intro g V hV R _
    constructor
    · have := congrArg (Int.castRingHom R) hV
      rw [RingHom.map_det, map_one] at this
      unfold seifertAlexander
      rw [one_smul]
      rw [← this]
      congr 1
      ext i j
      simp
    · intro u
      unfold seifertAlexander
      set W := V.map (Int.castRingHom R) with hW
      have hT : V.transpose.map (Int.castRingHom R) = W.transpose := by
        rw [hW, Matrix.transpose_map]
      rw [hT]
      have hc : ∀ M : Matrix (Fin (2*g)) (Fin (2*g)) R,
          (u:R)^(2*g) * M.det = ((u:R) • M).det := by
        intro M; rw [Matrix.det_smul, Fintype.card_fin]
      rw [hc, smul_sub, smul_smul, Units.mul_inv, one_smul, ← Matrix.det_transpose,
        Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_transpose]
      have : W.transpose - (u:R) • W = -((u:R) • W - W.transpose) := by abel
      rw [this, Matrix.det_neg, Fintype.card_fin, pow_mul, neg_one_sq, one_pow, one_mul]
  · refine ⟨by simp [trefoilSeifert, Matrix.det_fin_two],
      by simp [figureEightSeifert, Matrix.det_fin_two], ?_⟩
    intro R _ t
    constructor <;>
      simp [seifertAlexander, trefoilSeifert, figureEightSeifert, Matrix.det_fin_two] <;> ring
