import OMAStatements.S_mo_473105_c2

open OMA.S_mo_473105_c2 Finset Filter Topology

variable {n : ℕ} (W : Fin n → Fin n → ℝ)

private noncomputable def c (i j : Fin n) := (n : ℝ) * overlap W i j - 1

private lemma symmC (i j : Fin n) : c W i j = c W j i := by
  unfold c overlap
  simp only [mul_comm]

private lemma rowC (hr : ∀ k, ∑ i, W k i = 1) (hc : ∀ i, ∑ k, W k i = 1)
    (i : Fin n) : ∑ j, c W i j = 0 := by
  unfold c overlap
  rw [sum_sub_distrib, ← mul_sum, sum_comm]
  simp [← mul_sum, hr, hc]

private lemma expansion (hc : ∀ i, ∑ k, W k i = 1) (x y : Fin n → ℝ) :
    gap W x y = ∑ i, ∑ j, c W i j * (x i * y j) := by
  have total (z : Fin n → ℝ) : ∑ k, diagonal W z k = ∑ i, z i := by
    unfold diagonal
    rw [sum_comm]
    simp [← sum_mul, hc]
  have mixed : ∑ k, diagonal W x k * diagonal W y k =
      ∑ i, ∑ j, overlap W i j * (x i * y j) := by
    unfold diagonal overlap
    simp only [sum_mul]
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro k _
    ring
  unfold gap
  rw [total x, total y, mixed]
  unfold c
  simp only [sum_mul]
  simp only [sub_mul, one_mul, sum_sub_distrib, mul_sum, mul_assoc]

private lemma pairs (hr : ∀ k, ∑ i, W k i = 1) (hc : ∀ i, ∑ k, W k i = 1)
    (x y : Fin n → ℝ) :
    2 * gap W x y = ∑ i, ∑ j,
      (1 - n * overlap W i j) * ((x i - x j) * (y i - y j)) := by
  have swapped : gap W x y = ∑ i, ∑ j, c W i j * (x j * y i) := by
    rw [expansion W hc, sum_comm]
    simp only [symmC]
  have diag : ∑ i, ∑ j, c W i j * (x i * y i) = 0 := by
    simp [← sum_mul, rowC W hr hc]
  have diag' : ∑ i, ∑ j, c W i j * (x j * y j) = 0 := by
    rw [sum_comm]
    simpa only [symmC] using diag
  rw [two_mul]
  calc
    _ = (∑ i, ∑ j, c W i j * (x i * y j)) + (∑ i, ∑ j, c W i j * (x j * y i)) -
        (∑ i, ∑ j, c W i j * (x i * y i)) - (∑ i, ∑ j, c W i j * (x j * y j)) := by
      rw [diag, diag', sub_zero, sub_zero, ← swapped, ← expansion W hc]
    _ = _ := by
      simp only [← sum_add_distrib, ← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      unfold c
      ring

private lemma aligned {p q : ℕ} (h : Even (p+q)) (a b : ℝ) :
    0 ≤ (a^p-b^p) * (a^q-b^q) := by
  have same := Nat.even_add'.mp h
  by_cases hp : Odd p
  · have hq := same.mp hp
    rcases le_total b a with ba|ab
    · exact mul_nonneg (sub_nonneg.mpr (hp.pow_le_pow.mpr ba))
        (sub_nonneg.mpr (hq.pow_le_pow.mpr ba))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hp.pow_le_pow.mpr ab))
        (sub_nonpos.mpr (hq.pow_le_pow.mpr ab))
  · have hq := Nat.not_odd_iff_even.mp (mt same.mpr hp)
    have ep := Nat.not_odd_iff_even.mp hp
    rw [← ep.pow_abs a, ← ep.pow_abs b, ← hq.pow_abs a, ← hq.pow_abs b]
    rcases le_total (|b|) (|a|) with ba|ab
    · exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (abs_nonneg _) ba _))
        (sub_nonneg.mpr (pow_le_pow_left₀ (abs_nonneg _) ba _))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ (abs_nonneg _) ab _))
        (sub_nonpos.mpr (pow_le_pow_left₀ (abs_nonneg _) ab _))

private lemma transfer (hc : ∀ i, ∑ k, W k i = 1)
    {α : Type} {F : Filter α} [F.NeBot]
    {u v : α → Fin n → ℝ} {x y : Fin n → ℝ}
    (hu : ∀ i, Tendsto (fun t => u t i) F (𝓝 (x i)))
    (hv : ∀ i, Tendsto (fun t => v t i) F (𝓝 (y i)))
    (h : ∀ᶠ t in F, 0 ≤ gap W (u t) (v t)) : 0 ≤ gap W x y := by
  apply ge_of_tendsto _ h
  simp only [expansion W hc]
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j _
  exact tendsto_const_nhds.mul ((hu i).mul (hv j))

private lemma oddLimit {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    Tendsto (fun k : ℕ => t^(2*k+1)) atTop (𝓝 0) := by
  have large : Tendsto (fun k : ℕ => (t⁻¹)^(2*k+1)) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    have hp := (one_lt_inv₀ ht).2 ht'
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt b hp
    exact (eventually_ge_atTop m).mono fun k hk =>
      hm.le.trans (pow_le_pow_right₀ hp.le (by omega))
  simpa [Function.comp_def] using tendsto_inv_atTop_zero.comp large

private noncomputable def probe (i j : Fin n) (t : ℝ) (k : Fin n) : ℝ :=
  if k = i then 1 else if k = j then 0 else t

private lemma necessary (hr : ∀ k, ∑ i, W k i = 1) (hc : ∀ i, ∑ k, W k i = 1)
    (h : ∀ z : Fin n → ℝ, (∀ i, z i ∈ Set.Icc (0 : ℝ) 1) →
          ∀ k : ℕ, 0 ≤ gap W z (power z (2*k+1))) :
    ∀ i j, i ≠ j → n * overlap W i j ≤ 1 := by
  intro i j hij
  let e : Fin n → ℝ := fun k => if k = i then 1 else 0
  have atT (t : ℝ) (ht : 0 < t) (ht' : t < 1) : 0 ≤ gap W (probe i j t) e := by
    have allowed : ∀ k, probe i j t k ∈ Set.Icc (0 : ℝ) 1 := by
      intro k
      unfold probe
      split
      · exact ⟨zero_le_one, le_rfl⟩
      · split
        · exact ⟨le_rfl, zero_le_one⟩
        · exact ⟨ht.le, ht'.le⟩
    refine transfer W hc (F := atTop) (u := fun _ : ℕ => probe i j t)
      (v := fun m => power (probe i j t) (2*m+1)) (fun _ => tendsto_const_nhds) ?_
      (Eventually.of_forall (h _ allowed))
    intro k
    by_cases hi : k = i
    · simp [power, probe, e, hi]
    by_cases hj : k = j
    · simp [power, probe, e, hj, Ne.symm hij]
    simpa [power, probe, e, hi, hj] using oddLimit ht ht'
  have past : 0 ≤ gap W (probe i j 1) e := by
    refine transfer W hc (F := 𝓝[<] (1 : ℝ)) (u := probe i j) (v := fun _ => e)
      ?_ (fun _ => tendsto_const_nhds) ?_
    · intro k
      by_cases hi : k = i
      · simp [probe, hi]
      by_cases hj : k = j
      · simp [probe, hj, Ne.symm hij]
      simpa only [probe, if_neg hi, if_neg hj] using
        (show Tendsto (fun x : ℝ => x) (𝓝[<] 1) (𝓝 1) from nhdsWithin_le_nhds)
    · have pos : ∀ᶠ t : ℝ in 𝓝[<] (1 : ℝ), 0 < t :=
        (eventually_gt_nhds (show (0 : ℝ) < 1 from zero_lt_one)).filter_mono nhdsWithin_le_nhds
      have lt : ∀ᶠ t : ℝ in 𝓝[<] (1 : ℝ), t < 1 := self_mem_nhdsWithin
      exact (pos.and lt).mono fun t ht => atT t ht.1 ht.2
  have value (k : Fin n) : probe i j 1 k = 1 - (if k = j then 1 else 0) := by
    by_cases hk : k = i
    · simp [probe, hk, hij]
    by_cases hk' : k = j
    · simp [probe, hk', Ne.symm hij]
    simp [probe, hk, hk']
  rw [expansion W hc] at past
  simp only [e, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true] at past
  simp only [value, mul_sub, mul_one, mul_ite, mul_zero, sum_sub_distrib,
    sum_ite_eq', mem_univ, if_true] at past
  have col : ∑ k, c W k i = 0 := by
    simpa only [symmC] using rowC W hr hc i
  rw [col, symmC W j i] at past
  unfold c at past
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_473105_c2.main := by
  intro n W hr hc
  refine ⟨pairs W hr hc, ⟨?_, ?_⟩, necessary W hr hc⟩
  · intro h
    apply necessary W hr hc
    intro z _ k
    have h₁ : power z 1 = z := by funext i; simp [power]
    have val := h z 1 (2*k+1) ⟨k+1, by omega⟩
    rwa [h₁] at val
  · intro good z p q parity
    have s : 0 ≤ 2 * gap W (power z p) (power z q) := by
      rw [pairs W hr hc]
      apply sum_nonneg
      intro i _
      apply sum_nonneg
      intro j _
      by_cases e : i = j
      · simp [e]
      exact mul_nonneg (sub_nonneg.mpr (good i j e)) (aligned parity (z i) (z j))
    linarith
