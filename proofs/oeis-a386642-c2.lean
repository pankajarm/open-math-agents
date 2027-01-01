import OMAStatements.S_oeis_a386642_c2
import Mathlib

/-
Route. Question 2: the proof of the earlier edition oeis-a386642 by ishaanko (pull request 62441 of
lefttosolve2/open-math-agents), reused here with credit. Question 1 (new): split the rolls by the
number j of ones; the rolls counted are those with j ones whose maximum exceeds n - j, so
a(n) = 1 + Sum_{j<n} C(n,j) ((n-1)^(n-j) - (n-j-1)^(n-j)) (Christian Sievers' formula of the entry).
Dividing by n^n, the j-th term is C(n,j) (1/n)^j ((1 - 1/n)^(n-j) - (1 - (j+1)/n)^(n-j)), which is at
most 1/j! and tends to (e^(-1) - e^(-(j+1)))/j! by the Poisson limit theorem of Mathlib. By Tannery's
theorem a(n)/n^n tends to Sum_j (e^(-1) - e^(-1) (e^(-1))^j)/j! = 1 - e^(-1) exp(e^(-1)).
-/

namespace OMA.P_oeis_a386642_c2



open OMA.S_oeis_a386642_c2 Finset Polynomial

/-- Rolls of n dice with values in 1..y. -/
def T (n y : ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset fun _ => Icc 1 y

theorem inner_sum (y : ℕ) (hy : 1 ≤ y) :
    ∑ v ∈ Icc 1 y, (if v = 1 then (X : ℤ[X]) else 1) = X + C ((y : ℤ) - 1) := by
  have h1 : (1 : ℕ) ∈ Icc 1 y := by simp [hy]
  rw [← add_sum_erase _ _ h1, if_pos rfl]
  rw [sum_congr rfl (g := fun _ => (1 : ℤ[X])) (fun v hv => by
    rw [mem_erase] at hv; rw [if_neg hv.1])]
  rw [sum_const, card_erase_of_mem h1, Nat.card_Icc]
  simp only [nsmul_eq_mul, mul_one, Nat.add_sub_cancel]
  rw [C_sub, C_1, map_natCast]
  push_cast [Nat.cast_sub hy]
  ring

theorem genfun (n y : ℕ) (hy : 1 ≤ y) :
    ∑ f ∈ T n y, (X : ℤ[X]) ^ ones f = (X + C ((y : ℤ) - 1)) ^ n := by
  have : ∀ f : Fin n → ℕ, (X : ℤ[X]) ^ ones f = ∏ i, (if f i = 1 then X else 1) := by
    intro f
    rw [← prod_filter, prod_const]
    rfl
  simp_rw [this, T]
  rw [← prod_univ_sum (fun _ => Icc 1 y) (fun _ v => if v = 1 then (X : ℤ[X]) else 1)]
  rw [prod_congr rfl (fun i _ => inner_sum y hy), prod_const, card_univ,
    Fintype.card_fin]

theorem count_eq (n y : ℕ) (hy : 1 ≤ y) (j : ℕ) :
    ((#{f ∈ T n y | ones f = j} : ℕ) : ℤ) = (n.choose j : ℤ) * ((y : ℤ) - 1) ^ (n - j) := by
  have h := congrArg (fun p => Polynomial.coeff p j) (genfun n y hy)
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, coeff_X_add_C_pow] at h
  rw [mul_comm, ← h, sum_boole]
  congr 2
  ext f
  simp [eq_comm]

theorem ones_le {n : ℕ} (f : Fin n → ℕ) : ones f ≤ n := by
  unfold ones
  calc _ ≤ (univ : Finset (Fin n)).card := card_filter_le _ _
    _ = n := by simp

theorem count_ge (n y : ℕ) (hy : 1 ≤ y) (k : ℕ) :
    ((#{f ∈ T n y | k ≤ ones f} : ℕ) : ℤ) =
      ∑ j ∈ Ico k (n + 1), (n.choose j : ℤ) * ((y : ℤ) - 1) ^ (n - j) := by
  rw [card_eq_sum_card_fiberwise (f := ones) (t := Ico k (n + 1))]
  · push_cast
    refine sum_congr rfl (fun j hj => ?_)
    rw [← count_eq n y hy j, filter_filter]
    congr 2
    apply filter_congr
    intro f _
    rw [mem_Ico] at hj
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨by omega, h⟩
  · intro f hf
    simp only [coe_filter, Set.mem_setOf_eq] at hf
    simp only [coe_Ico, Set.mem_Ico]
    exact ⟨hf.2, Nat.lt_succ_of_le (ones_le f)⟩

/-- Binomial theorem, split at k. -/
theorem binom_split (n k : ℕ) (hk : k ≤ n + 1) (w : ℤ) :
    (w + 1) ^ n - ∑ j ∈ range k, (n.choose j : ℤ) * w ^ (n - j) =
      ∑ j ∈ Ico k (n + 1), (n.choose j : ℤ) * w ^ (n - j) := by
  have h := add_pow (1 : ℤ) w n
  rw [sub_eq_iff_eq_add, add_comm (∑ j ∈ Ico k (n + 1), _), sum_range_add_sum_Ico _ hk,
    add_comm w 1, h]
  refine sum_congr rfl (fun j _ => ?_)
  ring

theorem T_zero (n : ℕ) (hn : 1 ≤ n) : T n 0 = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro f hf
  have := Fintype.mem_piFinset.1 hf ⟨0, hn⟩
  simp at this

theorem sup_le_iff' {n : ℕ} (f : Fin n → ℕ) (y : ℕ) : maxRoll f ≤ y ↔ ∀ i, f i ≤ y := by
  unfold maxRoll
  simp [sup_le_iff]

/-- The rolls of `T n n` with maximum n + 1 - k satisfying the condition. -/
theorem fiber (n : ℕ) (hn : 1 ≤ n) (k : ℕ) (hk : k ∈ Icc 1 n) :
    {f ∈ rolls n | n - maxRoll f + 1 ≤ ones f ∧ n + 1 - maxRoll f = k} =
      {f ∈ T n (n + 1 - k) | k ≤ ones f} \ {f ∈ T n (n - k) | k ≤ ones f} := by
  rw [mem_Icc] at hk
  ext f
  simp only [rolls, T, mem_filter, mem_sdiff, Fintype.mem_piFinset,
    mem_Icc, forall_and]
  have hA := sup_le_iff' f n
  have hB := sup_le_iff' f (n + 1 - k)
  have hC := sup_le_iff' f (n - k)
  have hD : ∀ i, f i ≤ maxRoll f := fun i => le_sup (f := f) (mem_univ i)
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨⟨⟨h1, hB.1 (by omega)⟩, by omega⟩, ?_⟩
    rintro ⟨⟨_, h5⟩, _⟩
    have := hC.2 h5
    omega
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    have hm1 : 1 ≤ maxRoll f := le_trans (h1 ⟨0, hn⟩) (hD ⟨0, hn⟩)
    have hle : maxRoll f ≤ n + 1 - k := hB.2 h2
    have hgt : ¬ maxRoll f ≤ n - k := by
      intro h; exact h4 ⟨⟨h1, hC.1 h⟩, h3⟩
    refine ⟨⟨h1, hA.1 (by omega)⟩, by omega, by omega⟩

theorem T_mono (n y z : ℕ) (h : y ≤ z) (k : ℕ) :
    {f ∈ T n y | k ≤ ones f} ⊆ {f ∈ T n z | k ≤ ones f} := by
  intro f hf
  simp only [T, mem_filter, Fintype.mem_piFinset, mem_Icc] at hf ⊢
  exact ⟨fun i => ⟨(hf.1 i).1, le_trans (hf.1 i).2 h⟩, hf.2⟩

theorem a_split (n : ℕ) (hn : 1 ≤ n) :
    (a n : ℤ) = ∑ k ∈ Icc 1 n,
      (((#{f ∈ T n (n + 1 - k) | k ≤ ones f} : ℕ) : ℤ) - ((#{f ∈ T n (n - k) | k ≤ ones f} : ℕ) : ℤ)) := by
  unfold a
  rw [card_eq_sum_card_fiberwise (f := fun f => n + 1 - maxRoll f) (t := Icc 1 n)]
  · push_cast
    refine sum_congr rfl (fun k hk => ?_)
    rw [filter_filter, fiber n hn k hk, card_sdiff_of_subset (T_mono n _ _ (by omega) k)]
    rw [Nat.cast_sub (card_le_card (T_mono n _ _ (by omega) k))]
  · intro f hf
    simp only [coe_filter, Set.mem_setOf_eq, rolls, Fintype.mem_piFinset,
      mem_Icc] at hf
    simp only [coe_Icc, Set.mem_Icc]
    have hD : ∀ i, f i ≤ maxRoll f := fun i => le_sup (f := f) (mem_univ i)
    have hm1 : 1 ≤ maxRoll f := le_trans (hf.1 ⟨0, hn⟩).1 (hD ⟨0, hn⟩)
    have hmn : maxRoll f ≤ n := (sup_le_iff' f n).2 (fun i => (hf.1 i).2)
    omega


theorem q2 : ∀ n : ℕ, 1 ≤ n →
        (a n : ℤ) = (∑ k ∈ Finset.Icc 1 n,
          (((n : ℤ) - k + 1) ^ n
            - ∑ j ∈ Finset.range k, (n.choose j : ℤ) * ((n : ℤ) - k) ^ (n - j)
            - ((n : ℤ) - k) ^ n
            + ∑ j ∈ Finset.range k, (n.choose j : ℤ) * ((n : ℤ) - k - 1) ^ (n - j))) + 1 := by
  intro n hn
  rw [a_split n hn]
  have key : ∀ k ∈ Icc 1 n,
      (((n : ℤ) - k + 1) ^ n
        - ∑ j ∈ range k, (n.choose j : ℤ) * ((n : ℤ) - k) ^ (n - j)
        - ((n : ℤ) - k) ^ n
        + ∑ j ∈ range k, (n.choose j : ℤ) * ((n : ℤ) - k - 1) ^ (n - j)) =
      (((filter (fun f => k ≤ OMA.S_oeis_a386642_c2.ones f) (T n (n + 1 - k))).card : ℤ)
        - ((filter (fun f => k ≤ OMA.S_oeis_a386642_c2.ones f) (T n (n - k))).card : ℤ))
        - (if k = n then 1 else 0) := by
    intro k hk
    rw [mem_Icc] at hk
    have e1 := binom_split n k (by omega) ((n : ℤ) - k)
    have e2 := binom_split n k (by omega) ((n : ℤ) - k - 1)
    have c1 := count_ge n (n + 1 - k) (by omega) k
    have h1 : ((n + 1 - k : ℕ) : ℤ) - 1 = (n : ℤ) - k := by
      push_cast [Nat.cast_sub (show k ≤ n + 1 by omega)]; ring
    rw [h1] at c1
    rcases Nat.lt_or_ge k n with hlt | hge
    · have c2 := count_ge n (n - k) (by omega) k
      have h2 : ((n - k : ℕ) : ℤ) - 1 = (n : ℤ) - k - 1 := by
        push_cast [Nat.cast_sub hlt.le]; ring
      rw [h2] at c2
      rw [if_neg (by omega), c1, c2]
      linear_combination e1 - e2
    · have hkn : k = n := by omega
      have h0 : n - k = 0 := by omega
      rw [if_pos hkn, c1, h0, T_zero n hn, filter_empty, card_empty]
      have h3 : ∑ j ∈ Ico k (n + 1), (n.choose j : ℤ) * ((n : ℤ) - k - 1) ^ (n - j) = 1 := by
        rw [hkn, Nat.Ico_succ_singleton]; simp
      linear_combination e1 - e2 - h3
  rw [sum_congr rfl key]
  simp only [sum_sub_distrib, sum_ite_eq', mem_Icc, hn, le_refl, and_self,
    if_true]
  ring

/-! ## Question 1 (new): the limit of a(n)/n^n. -/

open Filter Topology

/-- Split by the number j of ones: the rolls with j ones that are counted are those whose maximum
exceeds n - j. -/
theorem count_cond (n : ℕ) (j : ℕ) :
    #{f ∈ T n (n - j) | ones f = j} + #{f ∈ rolls n | n - maxRoll f + 1 ≤ ones f ∧ ones f = j} =
      #{f ∈ T n n | ones f = j} := by
  rw [← card_filter_add_card_filter_not (s := {f ∈ T n n | ones f = j})
    (fun f => ∀ i, f i ≤ n - j)]
  have hA : ∀ f : Fin n → ℕ, maxRoll f ≤ n - j ↔ ∀ i, f i ≤ n - j := fun f => sup_le_iff' f (n - j)
  have hB : ∀ f : Fin n → ℕ, maxRoll f ≤ n ↔ ∀ i, f i ≤ n := fun f => sup_le_iff' f n
  congr 2
  · ext f
    simp only [T, mem_filter, Fintype.mem_piFinset, mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨fun i => ⟨(h1 i).1, le_trans (h1 i).2 (Nat.sub_le n j)⟩, h2⟩, fun i => (h1 i).2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨fun i => ⟨(h1 i).1, h3 i⟩, h2⟩
  · ext f
    simp only [rolls, T, mem_filter, Fintype.mem_piFinset, mem_Icc]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨h1, h3⟩, fun h4 => ?_⟩
      have := ones_le f
      have := (hA f).2 h4
      have := (hB f).2 (fun i => (h1 i).2)
      omega
    · rintro ⟨⟨h1, h3⟩, h4⟩
      refine ⟨h1, ?_, h3⟩
      have : ¬ maxRoll f ≤ n - j := fun h => h4 ((hA f).1 h)
      have := (hB f).2 (fun i => (h1 i).2)
      omega

/-- The formula of Christian Sievers (entry, Aug 08 2025), indexed by the number j of ones. -/
theorem a_int (n : ℕ) (hn : 1 ≤ n) :
    (a n : ℤ) = 1 + ∑ j ∈ range n,
      (n.choose j : ℤ) * (((n : ℤ) - 1) ^ (n - j) - ((n : ℤ) - j - 1) ^ (n - j)) := by
  unfold a
  rw [card_eq_sum_card_fiberwise (f := ones) (t := range (n + 1))]
  · push_cast
    rw [sum_range_succ, add_comm]
    congr 1
    · rw [filter_filter]
      have h := count_cond n n
      rw [Nat.sub_self, T_zero n hn, filter_empty, card_empty, zero_add] at h
      rw [h]
      have := count_eq n n hn n
      rw [Nat.choose_self, Nat.sub_self, pow_zero] at this
      exact_mod_cast this
    · refine sum_congr rfl (fun j hj => ?_)
      rw [mem_range] at hj
      rw [filter_filter]
      have h := count_cond n j
      have e1 := count_eq n n hn j
      have e2 := count_eq n (n - j) (by omega) j
      have h3 : (((n - j : ℕ) : ℤ) - 1) = (n : ℤ) - j - 1 := by
        push_cast [Nat.cast_sub hj.le]; ring
      rw [h3] at e2
      have h4 : ((#{f ∈ rolls n | n - maxRoll f + 1 ≤ ones f ∧ ones f = j} : ℕ) : ℤ) =
          (#{f ∈ T n n | ones f = j} : ℕ) - (#{f ∈ T n (n - j) | ones f = j} : ℕ) := by
        rw [← h]; push_cast; ring
      rw [h4, e1, e2]
      ring
  · intro f _
    simp only [coe_range, Set.mem_Iio]
    exact Nat.lt_succ_of_le (ones_le f)

/-- The j-th term of a(n)/n^n. -/
noncomputable def F (n j : ℕ) : ℝ :=
  if j < n then
    (n.choose j : ℝ) * (1 / (n : ℝ)) ^ j *
      ((1 - 1 / (n : ℝ)) ^ (n - j) - (1 - (j + 1) / (n : ℝ)) ^ (n - j))
  else 0

theorem a_div (n : ℕ) (hn : 1 ≤ n) :
    (a n : ℝ) / (n : ℝ) ^ n = 1 / (n : ℝ) ^ n + ∑ j ∈ range n, F n j := by
  have h := a_int n hn
  have hR : (a n : ℝ) = 1 + ∑ j ∈ range n,
      (n.choose j : ℝ) * (((n : ℝ) - 1) ^ (n - j) - ((n : ℝ) - j - 1) ^ (n - j)) := by
    exact_mod_cast h
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [hR, add_div, sum_div]
  congr 1
  refine sum_congr rfl (fun j hj => ?_)
  rw [mem_range] at hj
  rw [F, if_pos hj]
  have e1 : (1 - 1 / (n : ℝ)) = ((n : ℝ) - 1) / n := by field_simp
  have e2 : (1 - (j + 1) / (n : ℝ)) = ((n : ℝ) - j - 1) / n := by field_simp; ring
  have e3 : (n : ℝ) ^ n = (n : ℝ) ^ j * (n : ℝ) ^ (n - j) := by
    rw [← pow_add, Nat.add_sub_cancel' hj.le]
  rw [e1, e2, e3]
  simp only [div_pow, one_pow]
  field_simp

theorem F_bound (n : ℕ) (j : ℕ) : ‖F n j‖ ≤ 1 / (j.factorial : ℝ) := by
  unfold F
  split_ifs with hj
  · have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hc : (n.choose j : ℝ) * (1 / (n : ℝ)) ^ j ≤ 1 / (j.factorial : ℝ) := by
      have := Nat.choose_le_pow_div (α := ℝ) j n
      rw [one_div_pow, ← div_eq_mul_one_div]
      calc (n.choose j : ℝ) / (n : ℝ) ^ j ≤ (n : ℝ) ^ j / j.factorial / (n : ℝ) ^ j := by
            gcongr
        _ = 1 / (j.factorial : ℝ) := by field_simp
    have hc0 : 0 ≤ (n.choose j : ℝ) * (1 / (n : ℝ)) ^ j := by positivity
    have hjn : ((j : ℝ) + 1) ≤ n := by exact_mod_cast hj
    have x0 : 0 ≤ 1 - 1 / (n : ℝ) := by
      rw [sub_nonneg, div_le_one hn]; linarith
    have x1 : 1 - 1 / (n : ℝ) ≤ 1 := by
      have : 0 ≤ 1 / (n : ℝ) := by positivity
      linarith
    have y0 : 0 ≤ 1 - (j + 1) / (n : ℝ) := by
      rw [sub_nonneg, div_le_one hn]; linarith
    have y1 : 1 - (j + 1) / (n : ℝ) ≤ 1 := by
      have : 0 ≤ (j + 1) / (n : ℝ) := by positivity
      linarith
    have hx0 := pow_nonneg x0 (n - j)
    have hx1 := pow_le_one₀ x0 x1 (n := n - j)
    have hy0 := pow_nonneg y0 (n - j)
    have hy1 := pow_le_one₀ y0 y1 (n := n - j)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hc0]
    have hd : |(1 - 1 / (n : ℝ)) ^ (n - j) - (1 - (j + 1) / (n : ℝ)) ^ (n - j)| ≤ 1 :=
      abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
    calc _ ≤ (n.choose j : ℝ) * (1 / (n : ℝ)) ^ j * 1 := by gcongr
      _ ≤ 1 / (j.factorial : ℝ) := by rw [mul_one]; exact hc
  · simp only [norm_zero]; positivity

theorem tendsto_mul_const (c : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ) * (c / (n : ℝ))) atTop (𝓝 c) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  field_simp

/-- The pointwise limit of `F · j`. -/
noncomputable def g (j : ℕ) : ℝ :=
  Real.exp (-1) * 1 ^ j / j.factorial -
    Real.exp (-((j : ℝ) + 1)) * ((j : ℝ) + 1) ^ j / j.factorial / ((j : ℝ) + 1) ^ j

theorem F_tendsto (j : ℕ) : Tendsto (fun n => F n j) atTop (𝓝 (g j)) := by
  have t1 := ProbabilityTheory.tendsto_choose_mul_pow_of_tendsto_mul_atTop j (tendsto_mul_const 1)
  have t2 := ProbabilityTheory.tendsto_choose_mul_pow_of_tendsto_mul_atTop j
    (tendsto_mul_const ((j : ℝ) + 1))
  have t3 := t1.sub (t2.div_const (((j : ℝ) + 1) ^ j))
  refine t3.congr' ?_
  filter_upwards [eventually_gt_atTop j] with n hn
  rw [F, if_pos hn]
  have hj : ((j : ℝ) + 1) ^ j ≠ 0 := by positivity
  have e : ((j + 1 : ℝ) / n) ^ j = ((j : ℝ) + 1) ^ j * (1 / (n : ℝ)) ^ j := by
    rw [← mul_pow]; congr 1; ring
  rw [e]
  field_simp

theorem g_hasSum : HasSum g (1 - Real.exp (1 / Real.exp 1 - 1)) := by
  have h1 := (NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)).mul_left (Real.exp (-1))
  have h2 := (NormedSpace.expSeries_div_hasSum_exp (Real.exp (-1))).mul_left (Real.exp (-1))
  rw [← Real.exp_eq_exp_ℝ] at h1 h2
  have h3 := h1.sub h2
  have hg : g = fun b => Real.exp (-1) * (1 ^ b / (b.factorial : ℝ)) -
      Real.exp (-1) * (Real.exp (-1) ^ b / (b.factorial : ℝ)) := by
    funext j
    rw [g]
    have hj : ((j : ℝ) + 1) ^ j ≠ 0 := by positivity
    have e : Real.exp (-((j : ℝ) + 1)) = Real.exp (-1) * Real.exp (-1) ^ j := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    rw [e]
    field_simp
  have hv : 1 - Real.exp (1 / Real.exp 1 - 1) =
      Real.exp (-1) * Real.exp 1 - Real.exp (-1) * Real.exp (Real.exp (-1)) := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, ← Real.exp_add, one_div, ← Real.exp_neg]
    congr 2
    ring
  rw [hg, hv]
  exact h3

theorem q1 : Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ) ^ n) atTop
    (𝓝 (1 - Real.exp (1 / Real.exp 1 - 1))) := by
  have hT := tendsto_tsum_of_dominated_convergence (f := fun n j => F n j) (g := g)
    (bound := fun j => 1 / (j.factorial : ℝ))
    (by simpa using Real.summable_pow_div_factorial 1) F_tendsto
    (Eventually.of_forall fun n j => F_bound n j)
  rw [g_hasSum.tsum_eq] at hT
  have h0 : Tendsto (fun n : ℕ => 1 / (n : ℝ) ^ n) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_
      tendsto_one_div_atTop_nhds_zero_nat
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h2 : (n : ℝ) ^ 1 ≤ (n : ℝ) ^ n := pow_le_pow_right₀ h1 hn
    rw [pow_one] at h2
    exact one_div_le_one_div_of_le (by linarith) h2
  have := h0.add hT
  rw [zero_add] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [a_div n hn]
  congr 1
  refine (tsum_eq_sum (s := range n) ?_).symm.trans rfl |>.symm
  intro j hj
  rw [mem_range] at hj
  simp [F, hj]

end OMA.P_oeis_a386642_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a386642_c2.main :=
  ⟨OMA.P_oeis_a386642_c2.q1, OMA.P_oeis_a386642_c2.q2⟩
