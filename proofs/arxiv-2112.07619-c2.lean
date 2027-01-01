import OMAStatements.S_arxiv_2112_07619_c2
import Mathlib

namespace WF03a

open OMA.S_arxiv_2112_07619_c2

lemma phi_sq : φ ^ 2 = φ + 1 := by
  unfold φ
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith [h5]

lemma phi_pos : 1 < φ := by
  unfold φ
  have : (1 : ℝ) < Real.sqrt 5 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

lemma quartic : lam ^ 4 - 2 * lam ^ 3 - 2 * lam ^ 2 - 2 * lam + 1 = 0 := by
  have hs : Real.sqrt φ ^ 2 = φ := Real.sq_sqrt (by linarith [phi_pos])
  set s := Real.sqrt φ with hsdef
  have h4 : s ^ 4 = s ^ 2 + 1 := by
    have := phi_sq
    rw [← hs] at this
    linear_combination this
  have hl : lam = s ^ 2 + s := by
    unfold lam; rw [hs]
  rw [hl]
  linear_combination (s ^ 4 + 4 * s ^ 3 + 5 * s ^ 2 + 2 * s - 1) * h4

lemma lam_gt : 1 < lam := by
  unfold lam
  have := Real.sqrt_nonneg φ
  linarith [phi_pos]

noncomputable def B : Matrix (Fin 4) (Fin 4) ℝ := (Int.castRingHom ℝ).mapMatrix A

lemma B_pow (n : ℕ) (i j : Fin 4) : ((A ^ n) i j : ℝ) = (B ^ n) i j := by
  unfold B
  rw [← map_pow]
  rfl

lemma B_nonneg (i j : Fin 4) : 0 ≤ B i j := by
  unfold B A
  fin_cases i <;> fin_cases j <;> simp

lemma Bpow_nonneg (n : ℕ) : ∀ i j : Fin 4, 0 ≤ (B ^ n) i j := by
  induction n with
  | zero =>
    intro i j
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ k ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg (fun l _ => mul_nonneg (ih i l) (B_nonneg l j))

noncomputable def v : Fin 4 → ℝ :=
  ![lam - 1, lam * (lam - 1), lam + lam ^ 2, lam ^ 2 * (lam - 1)]

lemma Bv : B.mulVec v = lam • v := by
  have hq := quartic
  ext i
  fin_cases i <;>
    simp [B, A, v, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring_nf <;>
    linear_combination (-1 : ℝ) * hq

lemma Bnv (n : ℕ) : (B ^ n).mulVec v = lam ^ n • v := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, Bv, Matrix.mulVec_smul, ih, smul_smul, pow_succ, mul_comm]

lemma v_lo (j : Fin 4) : lam - 1 ≤ v j := by
  have h := lam_gt
  have h2 : 1 ≤ lam ^ 2 := by nlinarith
  have h3 := mul_le_mul_of_nonneg_right h2 (show (0:ℝ) ≤ lam - 1 by linarith)
  fin_cases j <;> simp [v] <;> nlinarith

lemma v_hi (j : Fin 4) : v j ≤ ∑ k, v k := by
  have h := lam_gt
  have hp : ∀ k, 0 ≤ v k := fun k => le_trans (by linarith) (v_lo k)
  exact Finset.single_le_sum (fun k _ => hp k) (Finset.mem_univ j)

end WF03a

open WF03a in
theorem OMA.solution : type_of% @OMA.S_arxiv_2112_07619_c2.main := by
  refine ⟨quartic, ?_⟩
  have hl := lam_gt
  set M := ∑ k, v k with hM
  have hm : 0 < OMA.S_arxiv_2112_07619_c2.lam - 1 := by linarith
  have hMpos : 0 < M := lt_of_lt_of_le hm (le_trans (v_lo 0) (v_hi 0))
  refine ⟨(OMA.S_arxiv_2112_07619_c2.lam - 1) / M, M / (OMA.S_arxiv_2112_07619_c2.lam - 1),
    div_pos hm hMpos, ?_⟩
  intro n i
  have key : ∑ j, (B ^ n) i j * v j = OMA.S_arxiv_2112_07619_c2.lam ^ n * v i := by
    have := congrFun (Bnv n) i
    simpa [Matrix.mulVec, dotProduct] using this
  have hpn : 0 < OMA.S_arxiv_2112_07619_c2.lam ^ n := pow_pos (by linarith) n
  simp only [B_pow]
  set R := ∑ j, (B ^ n) i j with hR
  have lo : (OMA.S_arxiv_2112_07619_c2.lam - 1) * R ≤ OMA.S_arxiv_2112_07619_c2.lam ^ n * v i := by
    rw [← key, hR, Finset.mul_sum]
    exact Finset.sum_le_sum (fun j _ => by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (v_lo j) (Bpow_nonneg n i j))
  have hi : OMA.S_arxiv_2112_07619_c2.lam ^ n * v i ≤ M * R := by
    rw [← key, hR, Finset.mul_sum]
    exact Finset.sum_le_sum (fun j _ => by
      rw [mul_comm M]; exact mul_le_mul_of_nonneg_left (v_hi j) (Bpow_nonneg n i j))
  have vlo := v_lo i
  have vhi := v_hi i
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ hMpos]
    nlinarith
  · rw [div_mul_eq_mul_div, le_div_iff₀ hm]
    nlinarith
