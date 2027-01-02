import OMAStatements.S_arxiv_2105_06472_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2105_06472_c2

set_option maxHeartbeats 1600000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2105_06472_c2.main := by
  intro a B G c m τ x v ha hb ht hc hm hg q K hx hv
  have hq : 0 < q := by
    have h : c^2 < m^2 := by
      nlinarith [sq_abs m, mul_pos (sub_pos.mpr hm) (show 0 < |m|+c by linarith)]
    exact sub_pos.mpr (hg.trans_lt (mul_lt_mul_of_pos_left h hb))
  have hk : 0 < K := by unfold K; nlinarith
  have hp := mul_pos (mul_pos (mul_pos (show (0:ℝ) < 2 by linarith) ht) ha) hq
  have coerc (y z : ℝ) : z^2+q*y^2 ≤ L a q y z := by
    unfold L
    nlinarith [sq_nonneg (z+a*y), mul_nonneg hq.le (sq_nonneg y)]
  have upper (y z : ℝ) : q*L a q y z ≤ K*(z^2+q*y^2) := by
    unfold L K
    nlinarith [mul_nonneg hq.le (sq_nonneg (z-a*y)), sq_nonneg (a*z), sq_nonneg (q*y)]
  have step (y z : ℝ) : (K+2*τ*a*q)*L a q y z ≤
      K*L a q (y-τ*z) (z+τ*(a*z+q*y)) := by
    have rem : 0 ≤ K*τ^2*L a q z (-(a*z+q*y)) :=
      mul_nonneg (mul_nonneg hk.le (sq_nonneg τ))
        ((add_nonneg (sq_nonneg _) (mul_nonneg hq.le (sq_nonneg z))).trans (coerc _ _))
    have bound := mul_le_mul_of_nonneg_left (upper y z)
      (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by linarith) ht.le) ha.le)
    unfold L at *
    linarith only [rem, bound]
  refine ⟨hq,hk,by linarith,?_⟩
  intro n
  refine ⟨coerc _ _, ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    have h := step (x (n+1)) (v (n+1))
    rw [← hx n, ← hv n] at h
    rw [pow_succ, pow_succ, mul_assoc _ _ (L a q (x (n+1)) (v (n+1))), mul_assoc _ K (L a q (x 0) (v 0))]
    refine (mul_le_mul_of_nonneg_left h (pow_nonneg (add_pos hk hp).le n)).trans ?_
    rw [mul_left_comm _ K (L a q (x n) (v n)), mul_left_comm (K^n) K]
    exact mul_le_mul_of_nonneg_left ih hk.le
