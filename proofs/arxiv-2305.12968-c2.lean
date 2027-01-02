import OMAStatements.S_arxiv_2305_12968_c2

private theorem halfFixed {H : Type} [NormedAddCommGroup H] [CompleteSpace H]
    (F : H → H) (h : ∀ x y, 2 * dist (F x) (F y) ≤ dist x y) :
    ∃ y, F y = y := by
  let u : ℕ → H := fun n => F^[n] 0
  have step (n : ℕ) : u (n+1) = F (u n) := Function.iterate_succ_apply' F n 0
  have bound (k : ℕ) : dist (u k) 0 ≤ 2 * dist (F 0) 0 := by
    induction k with
    | zero =>
      change dist (0 : H) 0 ≤ _
      simp [dist_nonneg]
    | succ k ih =>
      rw [step]
      linarith [h (u k) 0, dist_triangle (F (u k)) (F 0) 0]
  have tail (n k : ℕ) : ((n:ℝ)+1) * dist (u (n+k)) (u n) ≤ 2 * dist (F 0) 0 := by
    induction n with
    | zero => simpa [show u 0 = 0 from rfl] using bound k
    | succ n ih =>
      rw [Nat.cast_succ, Nat.succ_add, step, step]
      have hc := h (u (n+k)) (u n)
      have hn : 0 ≤ (n:ℝ) := by positivity
      linarith [mul_le_mul_of_nonneg_left hc hn,
        mul_nonneg hn (dist_nonneg (x := u (n+k)) (y := u n))]
  have hc : CauchySeq u := by
    apply Metric.cauchySeq_iff'.mpr
    intro ε he
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * dist (F 0) 0 / ε)
    have hb := (div_lt_iff₀ he).mp hN
    refine ⟨N, fun n hle => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ (N:ℝ)+1 by positivity)
    linarith [tail N k]
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨y, ?_⟩
  by_contra bad
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hy _ (half_pos (dist_pos.mpr bad))
  have h₁ := hN N le_rfl
  have h₂ := hN (N+1) (Nat.le_succ _)
  rw [step] at h₂
  rw [dist_comm] at h₁
  linarith [h y (u N), dist_triangle (F y) (F (u N)) y, dist_pos.mpr bad]

theorem OMA.solution : type_of% @OMA.S_arxiv_2305_12968_c2.main := by
  intro H V _ _ _ amp J phase F L μ φ x t s A K hp hs ht _ hK hA h₀ hF hJ hL
  have hsp : 0 < s := by linarith
  have hc (y z : H) : 2 * dist (F y) (F z) ≤ dist y z := by
    apply le_of_mul_le_mul_left _ hsp
    linarith [hF y z, mul_le_mul_of_nonneg_right hA (show 0 ≤ dist y z from dist_nonneg)]
  obtain ⟨y, hy⟩ := halfFixed F hc
  have hb : s * ‖y‖ ≤ 2*A := by
    have h := hc y 0
    rw [hy, dist_zero_right] at h
    have h' := dist_triangle y (F 0) 0
    rw [dist_zero_right, dist_zero_right] at h'
    have b : ‖y‖ ≤ 2 * ‖F 0‖ := by linarith
    linarith [mul_le_mul_of_nonneg_left b hsp.le]
  refine ⟨y, hy, ?_, hb, ?_⟩
  · intro z hz
    have h := hc z y
    rw [hy, hz] at h
    exact dist_eq_zero.mp (le_antisymm (by linarith) dist_nonneg)
  intro P q hq
  have err : s^2 * ‖L y‖ ≤ 2*A*K := by
    linarith [mul_le_mul_of_nonneg_left (hL y) hsp.le, mul_le_mul_of_nonneg_left hb hK]
  have eq : q - P = J + L y := by rw [hq]; abel
  have bd : s * ‖q - P‖ ≤ K + 2*A*K := by
    have low : s ≤ s^2 := by nlinarith
    rw [eq]
    linarith [mul_le_mul_of_nonneg_right low (norm_nonneg (L y)),
      mul_le_mul_of_nonneg_left (norm_add_le J (L y)) hsp.le]
  have he : ‖P‖ = ‖amp‖ := by unfold P; rw [norm_mul, hp, mul_one]
  refine ⟨bd, ?_, ?_⟩
  · rw [← he]
    exact (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le q P) hsp.le).trans bd
  · rw [← ht, eq, add_sub_cancel_left]
    exact err
