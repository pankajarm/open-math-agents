import OMAStatements.S_arxiv_2302_14043_c2
import Mathlib

/-!
One step contracts `R_k` by `1 - ωμ`: expand `R_{k+1}` in inner products, use quasi strong monotonicity at `x̂_k`,
the Lipschitz bound between `x̂_k` and `x̂_{k-1}`, and two parallelogram-type bounds.
-/

namespace PEGProof

open scoped RealInnerProductSpace

lemma step {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (F : E → E) (xs : E)
    (L μ ω : ℝ) (hμ : 0 < μ) (hμL : μ ≤ L) (hL : ∀ u v, ‖F u - F v‖ ≤ L * ‖u - v‖)
    (hq : ∀ u, μ * ‖u - xs‖ ^ 2 ≤ ⟪F u, u - xs⟫) (hω : 0 < ω) (hω4 : ω ≤ 1 / (4 * L))
    (xk yk : E) :
    ‖(xk - ω • F (xk - ω • F yk)) - xs‖ ^ 2 + ‖(xk - ω • F (xk - ω • F yk)) - (xk - ω • F yk)‖ ^ 2
      ≤ (1 - ω * μ) * (‖xk - xs‖ ^ 2 + ‖xk - yk‖ ^ 2) := by
  set h := F yk
  set xh := xk - ω • h
  set g := F xh
  set a := xk - xs
  set c := xk - yk
  have hL0 : 0 < L := lt_of_lt_of_le hμ hμL
  have hωL : ω * L ≤ 1 / 4 := by
    rw [le_div_iff₀ (by positivity)] at hω4; nlinarith
  have e1 : xk - ω • g - xs = a - ω • g := by simp only [a]; abel
  have e2 : xk - ω • g - xh = ω • (h - g) := by simp only [xh, smul_sub]; abel
  have e3 : xh - xs = a - ω • h := by simp only [xh, a]; abel
  have e4 : xh - yk = c - ω • h := by simp only [xh, c]; abel
  have hQ := hq xh
  have hLip := hL xh yk
  rw [e1, e2]
  rw [e3] at hQ
  rw [e4] at hLip
  have hLip2 : ‖g - h‖ ^ 2 ≤ L ^ 2 * ‖c - ω • h‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hLip 2
    rw [mul_pow] at this; exact this
  -- expand everything into inner products
  have R : ‖a - ω • g‖ ^ 2 + ‖ω • (h - g)‖ ^ 2 =
      ‖a‖ ^ 2 - 2 * ω * ⟪g, a - ω • h⟫ + 2 * ω ^ 2 * ‖g - h‖ ^ 2 - ω ^ 2 * ‖h‖ ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, real_inner_comm, RCLike.conj_to_real]
    ring
  have P1 : 1 / 2 * ‖a‖ ^ 2 - ω ^ 2 * ‖h‖ ^ 2 ≤ ‖a - ω • h‖ ^ 2 := by
    have h0 := sq_nonneg ‖a - (2 * ω) • h‖
    simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, real_inner_comm, RCLike.conj_to_real] at h0 ⊢
    nlinarith
  have P2 : ‖c - ω • h‖ ^ 2 ≤ 2 * ‖c‖ ^ 2 + 2 * ω ^ 2 * ‖h‖ ^ 2 := by
    have h0 := real_inner_self_nonneg (x := c + ω • h)
    simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, inner_add_left, inner_add_right, real_inner_comm, RCLike.conj_to_real] at h0 ⊢
    nlinarith
  rw [R]
  have t1 : 2 * ω * (μ * ‖a - ω • h‖ ^ 2) ≤ 2 * ω * ⟪g, a - ω • h⟫ :=
    mul_le_mul_of_nonneg_left hQ (by positivity)
  have t2 : 2 * ω ^ 2 * ‖g - h‖ ^ 2 ≤ 2 * ω ^ 2 * (L ^ 2 * ‖c - ω • h‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hLip2 (by positivity)
  have t3 : 2 * ω * μ * (1 / 2 * ‖a‖ ^ 2 - ω ^ 2 * ‖h‖ ^ 2) ≤ 2 * ω * μ * ‖a - ω • h‖ ^ 2 :=
    mul_le_mul_of_nonneg_left P1 (by positivity)
  have t4 : 2 * ω ^ 2 * L ^ 2 * ‖c - ω • h‖ ^ 2 ≤
      2 * ω ^ 2 * L ^ 2 * (2 * ‖c‖ ^ 2 + 2 * ω ^ 2 * ‖h‖ ^ 2) :=
    mul_le_mul_of_nonneg_left P2 (by positivity)
  have hωμ : ω * μ ≤ 1 / 4 := by nlinarith
  have hsq : (ω * L) ^ 2 ≤ 1 / 16 := by nlinarith [mul_pos hω hL0]
  have t5 : 0 ≤ (1 - ω * μ - 4 * (ω * L) ^ 2) * ‖c‖ ^ 2 :=
    mul_nonneg (by nlinarith) (sq_nonneg _)
  have t6 : 0 ≤ (1 - 2 * ω * μ - 4 * (ω * L) ^ 2) * (ω ^ 2 * ‖h‖ ^ 2) :=
    mul_nonneg (by nlinarith) (by positivity)
  nlinarith

end PEGProof

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_14043_c2.main := by
  intro E _ _ F xs L μ ω x y hμ hμL hL _ hq hω hω4 hrec k
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨hy, hx⟩ := hrec k
    rw [hx, hy]
    have hs := PEGProof.step F xs L μ ω hμ hμL hL hq hω hω4 (x k) (y k)
    have hL0 : 0 < L := lt_of_lt_of_le hμ hμL
    have hωμ : 0 ≤ 1 - ω * μ := by
      rw [le_div_iff₀ (by positivity)] at hω4; nlinarith
    calc _ ≤ (1 - ω * μ) * (‖x k - xs‖ ^ 2 + ‖x k - y k‖ ^ 2) := hs
      _ ≤ (1 - ω * μ) * ((1 - ω * μ) ^ k * (‖x 0 - xs‖ ^ 2 + ‖x 0 - y 0‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left ih hωμ
      _ = _ := by ring
