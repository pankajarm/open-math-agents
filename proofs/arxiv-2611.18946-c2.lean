import OMAStatements.S_arxiv_2611_18946_c2

open OMA.S_arxiv_2611_18946_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_18946_c2.main := by
  intro charge flow price start n C
  have bound : ∀ ch fl : ℕ → ℝ,
      (∀ k, k < n → ch (start + k + 1) = ch (start + k) - fl (start + k + 1)) →
      (∀ k, k ≤ n → 0 ≤ ch (start + k) ∧ ch (start + k) ≤ C) →
      ch (start + n) = ch start →
      |∑ k ∈ Finset.range n, price (start + k + 1) * fl (start + k + 1)|
        ≤ C * (|price (start + 1) - price (start + n + 1)|
          + ∑ k ∈ Finset.range n, |price (start + k + 2) - price (start + k + 1)|) := by
    intro ch fl hrec hbd hcyc
    have key : ∀ m, m ≤ n →
        ∑ k ∈ Finset.range m, price (start + k + 1) * fl (start + k + 1)
          = ch start * price (start + 1) - price (start + m + 1) * ch (start + m)
            + ∑ k ∈ Finset.range m,
                (price (start + k + 2) - price (start + k + 1)) * ch (start + k + 1) := by
      intro m
      induction m with
      | zero => intro _; simp; ring
      | succ m ih =>
          intro hm
          have hrecm := hrec m (by omega)
          simp only [← Nat.add_assoc]
          rw [Finset.sum_range_succ, ih (by omega), Finset.sum_range_succ, hrecm]
          ring
    have hval := key n le_rfl
    rw [hcyc] at hval
    have hC : 0 ≤ C := le_trans (hbd 0 (by omega)).1 (hbd 0 (by omega)).2
    have hsum : |∑ k ∈ Finset.range n,
        (price (start + k + 2) - price (start + k + 1)) * ch (start + k + 1)|
        ≤ ∑ k ∈ Finset.range n, C * |price (start + k + 2) - price (start + k + 1)| := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum ?_)
      intro k hk
      rw [Finset.mem_range] at hk
      rw [abs_mul, mul_comm]
      have h1 := hbd (k + 1) (by omega)
      have h2 : |ch (start + (k + 1))| ≤ C := by
        rw [abs_of_nonneg h1.1]
        exact h1.2
      have h3 : (0:ℝ) ≤ |price (start + k + 2) - price (start + k + 1)| := abs_nonneg _
      have h4 : |ch (start + k + 1)| ≤ C := by
        have : start + (k + 1) = start + k + 1 := by omega
        rwa [this] at h2
      exact mul_le_mul_of_nonneg_right h4 h3
    have hfirst : |ch start * (price (start + 1) - price (start + n + 1))|
        ≤ C * |price (start + 1) - price (start + n + 1)| := by
      rw [abs_mul]
      have h1 := hbd 0 (by omega)
      have h2 : |ch start| ≤ C := by
        have hs : start + 0 = start := by omega
        rw [hs] at h1
        rw [abs_of_nonneg h1.1]
        exact h1.2
      exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
    have hrw : ch start * price (start + 1) - price (start + n + 1) * ch start
        = ch start * (price (start + 1) - price (start + n + 1)) := by ring
    rw [hval, hrw]
    refine le_trans (abs_add_le _ _) ?_
    rw [mul_add, Finset.mul_sum]
    exact add_le_add hfirst hsum
  intro hrec hbd hcyc
  refine ⟨bound charge flow hrec hbd hcyc, ?_⟩
  intro charge2 flow2 hrec2 hbd2 hcyc2
  have h1 := bound charge flow hrec hbd hcyc
  have h2 := bound charge2 flow2 hrec2 hbd2 hcyc2
  rw [sub_eq_add_neg]
  refine le_trans (abs_add_le _ _) ?_
  rw [abs_neg]
  linarith

