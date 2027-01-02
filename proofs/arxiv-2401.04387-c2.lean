import OMAStatements.S_arxiv_2401_04387_c2

open OMA.S_arxiv_2401_04387_c2 Finset

private theorem posF (L i : ℕ) : 0 < freq L i := by unfold freq; positivity

private theorem nextF (L i : ℕ) : freq L (i+1) = 2 * freq L i := by
  unfold freq
  rw [pow_succ]
  ring

private theorem reciprocal (L N : ℕ) : (∑ i ∈ range N, 1 / freq L i) ≤ 2 := by
  have tel (n : ℕ) : (∑ i ∈ range n, 1 / freq L i) + 2 / freq L n = 2 / freq L 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, nextF, add_assoc]
      rw [show 1 / freq L n + 2 / (2 * freq L n) = 2 / freq L n by
        have := posF L n
        field_simp
        <;> ring]
      exact ih
  have h : 1 ≤ freq L 0 := by simpa [freq] using one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := L)
  have ht : 2 / freq L 0 ≤ 2 := (div_le_iff₀ (posF _ _)).mpr (by linarith)
  linarith [tel N, div_pos (by norm_num : (0:ℝ) < 2) (posF L N)]

private theorem overlaps (L N : ℕ) : overlap L N ≤ 3 * (N:ℝ) := by
  have low (n : ℕ) : (∑ i ∈ range n, freq L i) ≤ freq L n := by
    induction n with
    | zero => simpa using (posF L 0).le
    | succ n ih => rw [sum_range_succ, nextF]; linarith
  have row (n : ℕ) : (∑ i ∈ range n, kernel (freq L i) (freq L n)) ≤ 1 := by
    calc
      _ ≤ ∑ i ∈ range n, freq L i / freq L n := by
        apply sum_le_sum
        intro i _
        have hi := posF L i
        have hn := posF L n
        unfold kernel
        rw [div_le_div_iff₀ (by positivity) hn]
        linarith [mul_pos hi (sq_pos_of_pos hi)]
      _ ≤ 1 := by simp only [div_eq_mul_inv, ← sum_mul]; rw [← div_eq_mul_inv]; exact (div_le_one (posF _ _)).mpr (low n)
  induction N with
  | zero => simp [overlap]
  | succ n ih =>
    have symm : (∑ i ∈ range n, kernel (freq L n) (freq L i)) ≤ 1 := by
      simpa only [kernel, mul_comm (freq L n), add_comm ((freq L n)^2)] using row n
    have diag : kernel (freq L n) (freq L n) ≤ 1 := by
      have h := posF L n
      unfold kernel
      rw [div_le_one (by positivity)]
      nlinarith
    unfold overlap at ih ⊢
    simp only [sum_range_succ, sum_add_distrib, Nat.cast_succ]
    linarith [row n]

private theorem extract {H : Type} [NormedAddCommGroup H] {E : ℝ → ℝ}
    {C δ : ℝ} {L N : ℕ} {R : Run H}
    (he : 1/2 ≤ E (time L)) (he' : ∀ s, 2 ≤ s → E s ≤ 1/2)
    (hd : 0 < δ) (hsmall : δ ≤ 1/1024) (b : bounds E C δ L N R) :
    ∃ j, δ^2 * (N:ℝ) / 32 ≤ C * R.final j := by
  obtain ⟨_, ⟨j, hj⟩, hf, hP, hp, hr⟩ := b
  have hbase (i : ℕ) : 2 ≤ 2 * (freq L i)^2 * time L := by
    have h : freq L 0 ≤ freq L i := by
      unfold freq
      rw [pow_zero, mul_one]
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
    unfold time
    rw [← mul_div_assoc, mul_one, le_div_iff₀ (sq_pos_of_pos (posF _ _))]
    nlinarith [posF L 0]
  have hs : (N:ℝ) / 2 ≤ ∑ i ∈ range N, (1 - E (2 * (freq L i)^2 * time L)) := by
    calc
      _ = ∑ _i ∈ range N, (1/2:ℝ) := by simp; ring
      _ ≤ _ := sum_le_sum fun i _ => by linarith [he' _ (hbase i)]
  have hl : δ^2 * (N:ℝ) / 16 ≤ R.f R.P := by
    have h := mul_le_mul he hs (by positivity) (by linarith)
    rw [hP]
    linarith [mul_le_mul_of_nonneg_left h (sq_nonneg δ)]
  have r : ‖R.Y - R.P‖ ≤ (1 / 512 : ℝ) * ‖R.Y‖ := by
    apply hr.trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    linarith [mul_le_mul_of_nonneg_left (reciprocal L N) hd.le]
  have hu : ‖R.P‖ ≤ 3 * δ^2 * (N:ℝ) := by
    linarith [mul_le_mul_of_nonneg_left (overlaps L N) (sq_nonneg δ)]
  have ht : ‖R.Y‖ ≤ ‖R.Y - R.P‖ + ‖R.P‖ := by
    simpa using norm_add_le (R.Y - R.P) R.P
  have herr := hf (R.Y - R.P)
  rw [map_sub] at herr
  refine ⟨j, ?_⟩
  linarith only [hl, r, hu, ht, herr, hj, neg_le_abs (R.f R.Y - R.f R.P), le_abs_self (R.f R.Y), show 0 ≤ δ^2 * (N:ℝ) by positivity]

theorem OMA.solution : type_of% @OMA.S_arxiv_2401_04387_c2.main := by
  intro H _ E C run hc he he' hyp ε M hε hm
  let δ := min (1/1024:ℝ) (min (ε/2) (ε/(2*C)))
  have hd : 0 < δ := by unfold δ; positivity
  have hus : δ ≤ 1/1024 := min_le_left _ _
  have d₁ : δ < ε := by
    have : δ ≤ ε/2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have d₂ : C*δ < ε := by
    have : δ ≤ ε/(2*C) := (min_le_right _ _).trans (min_le_right _ _)
    linarith [(le_div_iff₀ (by positivity : 0 < 2*C)).mp this]
  obtain ⟨L, hL⟩ := exists_nat_gt (max (2:ℝ) (1/ε))
  obtain ⟨ha, hb⟩ := max_lt_iff.mp hL
  have hL' : 0 < L := by exact_mod_cast (show 0 < (L:ℝ) by linarith)
  have hF : (L:ℝ) < freq L 0 := by
    simp only [freq, pow_zero, mul_one]
    exact_mod_cast (Nat.lt_two_pow_self (n := L))
  have htp : 0 < time L := div_pos one_pos (sq_pos_of_pos (posF _ _))
  have hts : 4 * time L ≤ 1 := by
    unfold time
    rw [← mul_div_assoc, div_le_one (sq_pos_of_pos (posF _ _))]
    nlinarith
  have ht : time L < ε := by
    apply (div_lt_iff₀ (sq_pos_of_pos (posF L 0))).mpr
    have h : (L:ℝ) ≤ (freq L 0)^2 := by nlinarith
    linarith [(div_lt_iff₀ hε).mp hb, mul_le_mul_of_nonneg_left h hε.le]
  obtain ⟨N, hn⟩ := exists_nat_gt (32*C*M / δ^2)
  have hN : 0 < N := by
    exact_mod_cast (show 0 < (N:ℝ) from lt_trans (by positivity) hn)
  have b := hyp δ L N hd (by linarith) hL' hN
  obtain ⟨j,hj⟩ := extract (he _ htp hts) he' hd hus b
  refine ⟨δ, L, N, hd, d₁, hL', hN, htp, ht, fun i => (b.1 i).trans_lt d₂, j, ?_⟩
  apply lt_of_mul_lt_mul_left _ hc.le
  linarith [(div_lt_iff₀ (sq_pos_of_pos hd)).mp hn]
