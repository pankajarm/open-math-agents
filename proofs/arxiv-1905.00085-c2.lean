import OMAStatements.S_arxiv_1905_00085_c2

open OMA.S_arxiv_1905_00085_c2

private theorem powers (a b : ℝ) (hb : 0 ≤ b) (h : b ≤ a) (k : ℕ) :
    a^(k+1) - b^(k+1) ≤ ((k:ℝ)+1)*a^k*(a-b) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h₁ := mul_le_mul_of_nonneg_left ih (hb.trans h)
    have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb h (k+1)) (sub_nonneg.mpr h)
    rw [Nat.cast_succ]
    simp only [pow_succ] at h₁ h₂ ⊢
    linarith

private theorem dropBound {k : ℕ} {K a b c d : ℝ} (hk : 3 ≤ k) (hK : 0 < K)
    (hc : 0 ≤ c) (hcb : c ≤ b) (hba : b ≤ a) (ha : a ≤ 1) (hd : 0 ≤ d)
    (h : d^2 = a^(k+1) - c^(k+1)) (hs : b^k ≤ K*d) :
    d ≤ coeff k K * (a-c) := by
  have hb := hc.trans hcb
  have hp := hb.trans hba
  have hca := hcb.trans hba
  have hc2 : 2 ≤ coeff k K := by
    unfold coeff
    exact le_add_of_nonneg_right (by positivity)
  by_cases hf : 2*b ≤ a
  · have ht : a^(k+1) ≤ a^2 := by
      rw [show k+1 = 2+(k-1) by omega, pow_add]
      exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hp ha)
    have da : d ≤ a := by nlinarith [pow_nonneg hc (k+1)]
    exact (show d ≤ 2*(a-c) by linarith).trans
      (mul_le_mul_of_nonneg_right hc2 (sub_nonneg.mpr hca))
  have ht : a^k ≤ 2^k * (K*d) := by
    calc
      a^k ≤ (2*b)^k := pow_le_pow_left₀ hp (le_of_not_ge hf) _
      _ = 2^k * b^k := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)
  have hsq : d^2 ≤ ((k:ℝ)+1) * (2^k * (K*d)) * (a-c) := by
    rw [h]
    exact (powers _ _ hc hca k).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by positivity)) (sub_nonneg.mpr hca))
  rcases hd.eq_or_lt with h0 | hd'
  · rw [← h0]
    exact mul_nonneg (by linarith) (sub_nonneg.mpr hca)
  apply le_of_mul_le_mul_left _ hd'
  unfold coeff
  linarith [mul_nonneg hd (sub_nonneg.mpr hca)]

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_00085_c2.main := by
  intro X _ M x d k K C hk hK hC ha hx hlim hd hstep hmove
  have drops (j : ℕ) : d j ≤ coeff k K * (potential x j - potential x (j+1)) := by
    have he : potential x j - potential x (j+1) = x j - x (j+3) := by
      unfold potential
      ring
    rw [he]
    exact dropBound hk hK (hx (j+3)).1 (ha (show j+1 ≤ j+3 by omega))
      (ha (show j ≤ j+1 by omega)) (hx j).2 (hd j).1 (hd j).2 (hstep j)
  refine ⟨drops, ?_⟩
  intro p hp
  let B := C * coeff k K
  have hb : 0 < B := by unfold B coeff; positivity
  have chain (n m : ℕ) (hm : n ≤ m) :
      dist (M n) (M m) ≤ B * (potential x n - potential x m) := by
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ i hi ih =>
      have h : dist (M i) (M (i+1)) ≤ B * (potential x i - potential x (i+1)) := by
        unfold B
        rw [mul_assoc]
        exact (hmove i).trans (mul_le_mul_of_nonneg_left (drops i) hC.le)
      linarith [dist_triangle (M n) (M i) (M (i+1))]
  have bound (n : ℕ) : dist (M n) p ≤ B * potential x n := by
    by_contra bad
    obtain ⟨m, hm, he⟩ := hp _ (sub_pos.mpr (lt_of_not_ge bad)) n
    have hn : 0 ≤ potential x m := add_nonneg (add_nonneg (hx _).1 (hx _).1) (hx _).1
    linarith [chain n m hm, dist_triangle (M n) (M m) p, mul_nonneg hb.le hn]
  have conv (ε : ℝ) (he : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N, dist (M n) p < ε := by
    have B3 : 0 < 3*B := by positivity
    obtain ⟨N, h⟩ := hlim _ (div_pos he B3)
    have small := (lt_div_iff₀ B3).mp h
    refine ⟨N, fun n hn => ?_⟩
    have tail : potential x n ≤ 3 * x N := by
      unfold potential
      linarith [ha hn, ha (show N ≤ n+1 by omega), ha (show N ≤ n+2 by omega)]
    exact lt_of_le_of_lt ((bound n).trans (mul_le_mul_of_nonneg_left tail hb.le)) (by linarith)
  refine ⟨bound, conv, ?_⟩
  intro q hq
  by_contra bad
  have he : 0 < dist q p / 2 := half_pos (dist_pos.mpr bad)
  obtain ⟨N, hN⟩ := conv _ he
  obtain ⟨n, hn, h⟩ := hq _ he N
  rw [dist_comm] at h
  linarith [dist_triangle q (M n) p, hN n hn]
