import OMAStatements.S_mo_468076_c2

/-! # Proof of `OMA.S_mo_468076_c2.main`

Credit: `@pankajarm` (corrected edition and full proofs of the real/rational `[0, 1]`
characterization, `[0, 2]` disproofs, and rapid-growth divergence); preserves `S_mem_Icc`
and `limit_in_Icc` from `proofs/mo-468076.lean` on main (first solved by `@jonradoff`,
PR 134230; shortened on main by `@Cameron-Lyons`).
-/

namespace OMA.S_mo_468076_c2_Proof

open OMA.S_mo_468076_c2 Filter Topology

private lemma S_mem_Icc (σ : ℕ → ℕ) (hσ : StrictMono σ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 ≤ S σ x ∧ S σ x ≤ 1 := by
  have hanti : Antitone (fun n => x ^ σ n) := fun a b hab =>
    pow_le_pow_of_le_one hx0.le hx1.le (hσ.monotone hab)
  have hsum : Summable (fun n => x ^ σ n) :=
    (summable_geometric_of_lt_one hx0.le hx1).comp_injective hσ.injective
  have ht := hsum.tendsto_alternating_series_tsum
  have h1 := hanti.alternating_series_le_tendsto ht 0
  have h2 := hanti.tendsto_le_alternating_series ht 0
  simp only [mul_zero, zero_add, Finset.range_zero, Finset.sum_empty, Finset.sum_range_one,
    pow_zero, one_mul] at h1 h2
  exact ⟨h1, h2.trans (pow_le_one₀ hx0.le hx1.le)⟩

private lemma limit_in_Icc (c : ℝ) (h : IsLimitValue c) : c ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨σ, hσ, ht⟩ := h
  apply isClosed_Icc.mem_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx
  exact S_mem_Icc σ hσ hx.1 hx.2

private def blockStart : ℕ → ℕ
  | 0 => 0
  | k + 1 => blockStart k + (k + 3)

private lemma blockStart_strictMono : StrictMono blockStart :=
  strictMono_nat_of_lt_succ (fun k => by simp [blockStart])

private lemma two_mul_blockStart (k : ℕ) : 2 * blockStart k = k * (k + 5) := by
  induction k with
  | zero => simp [blockStart]
  | succ k ih =>
    simp only [blockStart]
    linarith [show (k + 1) * (k + 1 + 5) = k * (k + 5) + 2 * (k + 3) by ring]

private lemma blockStart_ge (k : ℕ) : k ≤ blockStart k := by
  induction k with
  | zero => simp [blockStart]
  | succ k ih => simp only [blockStart]; omega

private noncomputable def runLen (c : ℝ) (k : ℕ) : ℕ :=
  max 1 (min (k + 2) ⌊c * ((k + 3 : ℕ) : ℝ)⌋₊)

private lemma runLen_bounds (c : ℝ) (k : ℕ) :
    1 ≤ runLen c k ∧ runLen c k ≤ k + 2 := by
  unfold runLen
  omega

private lemma runLen_approx {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (k : ℕ) :
    |(runLen c k : ℝ) - c * ((k + 3 : ℕ) : ℝ)| ≤ 1 := by
  set x : ℝ := c * ((k + 3 : ℕ) : ℝ)
  have hx0 : 0 ≤ x := mul_nonneg hc0 (by positivity)
  have hx_le : x ≤ (k + 3 : ℕ) := by
    dsimp [x]
    calc c * ((k + 3 : ℕ) : ℝ) ≤ 1 * ((k + 3 : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hc1 (by positivity)
      _ = ((k + 3 : ℕ) : ℝ) := one_mul _
  have hfl_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
  have hlt_fl : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  rw [abs_le]
  by_cases h0 : ⌊x⌋₊ = 0
  · have hrun : runLen c k = 1 := by unfold runLen; rw [h0]; simp
    rw [hrun]
    rw [h0] at hlt_fl
    simp only [Nat.cast_one, Nat.cast_zero, zero_add] at hlt_fl ⊢
    constructor <;> linarith
  · by_cases htop : ⌊x⌋₊ ≤ k + 2
    · have hrun : runLen c k = ⌊x⌋₊ := by
        unfold runLen
        rw [min_eq_right htop, max_eq_right (Nat.one_le_iff_ne_zero.mpr h0)]
      rw [hrun]
      constructor <;> linarith
    · have hrun : runLen c k = k + 2 := by
        change max 1 (min (k + 2) ⌊x⌋₊) = k + 2
        rw [min_eq_left (by omega), max_eq_right (by omega)]
      rw [hrun]
      have hge : (k + 3 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
        have : k + 3 ≤ ⌊x⌋₊ := by omega
        exact_mod_cast this
      push_cast at hx_le ⊢
      constructor <;> linarith

private noncomputable def blockSeq (c : ℝ) (n : ℕ) : ℕ :=
  if n % 2 = 0 then blockStart (n / 2) else blockStart (n / 2) + runLen c (n / 2)

private lemma blockSeq_even (c : ℝ) (k : ℕ) : blockSeq c (2 * k) = blockStart k := by
  unfold blockSeq
  simp [Nat.mul_mod_right]

private lemma blockSeq_odd (c : ℝ) (k : ℕ) : blockSeq c (2 * k + 1) = blockStart k + runLen c k := by
  unfold blockSeq
  have h1 : (2 * k + 1) % 2 ≠ 0 := by omega
  have h2 : (2 * k + 1) / 2 = k := by omega
  rw [if_neg h1, h2]

private lemma blockSeq_strictMono (c : ℝ) : StrictMono (blockSeq c) := by
  refine strictMono_nat_of_lt_succ (fun n => ?_)
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [blockSeq_even, blockSeq_odd]
    have := (runLen_bounds c k).1
    omega
  · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, blockSeq_odd, blockSeq_even]
    simp only [blockStart]
    have := (runLen_bounds c k).2
    omega

private noncomputable def blockInd (c : ℝ) (m : ℕ) : ℝ :=
  if ∃ k ≤ m, blockStart k ≤ m ∧ m < blockStart k + runLen c k then 1 else 0

private lemma blockInd_bounds (c : ℝ) (m : ℕ) : 0 ≤ blockInd c m ∧ blockInd c m ≤ 1 := by
  by_cases h : ∃ k ≤ m, blockStart k ≤ m ∧ m < blockStart k + runLen c k <;>
    simp [blockInd, h]

private lemma blockInd_in_block (c : ℝ) (k m : ℕ)
    (hm1 : blockStart k ≤ m) (hm2 : m < blockStart (k + 1)) :
    blockInd c m = if m < blockStart k + runLen c k then 1 else 0 := by
  have hiff : (∃ j ≤ m, blockStart j ≤ m ∧ m < blockStart j + runLen c j) ↔
      m < blockStart k + runLen c k := by
    constructor
    · rintro ⟨j, _, hj1, hj2⟩
      have hjk : j = k := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : blockStart (j + 1) ≤ blockStart k := blockStart_strictMono.monotone (by omega)
          have hrl : runLen c j ≤ j + 2 := (runLen_bounds c j).2
          have : blockStart j + runLen c j < blockStart (j + 1) := by
            simp only [blockStart]; omega
          omega
        · have hle : blockStart (k + 1) ≤ blockStart j := blockStart_strictMono.monotone (by omega)
          omega
      subst hjk
      exact hj2
    · intro h
      exact ⟨k, le_trans (blockStart_ge k) hm1, hm1, h⟩
  by_cases h : m < blockStart k + runLen c k <;> simp [blockInd, hiff, h]

private lemma sum_Ico_blockInd (c : ℝ) (k : ℕ) :
    ∑ m ∈ Finset.Ico (blockStart k) (blockStart (k + 1)), (blockInd c m - c) =
      (runLen c k : ℝ) - c * ((k + 3 : ℕ) : ℝ) := by
  have h1 : blockStart k ≤ blockStart k + runLen c k := Nat.le_add_right _ _
  have h2 : blockStart k + runLen c k ≤ blockStart (k + 1) := by
    simp only [blockStart]; have := (runLen_bounds c k).2; omega
  rw [← Finset.sum_Ico_consecutive _ h1 h2]
  have hs1 : ∑ m ∈ Finset.Ico (blockStart k) (blockStart k + runLen c k), (blockInd c m - c) =
      (runLen c k : ℝ) * (1 - c) := by
    have hcongr : ∀ m ∈ Finset.Ico (blockStart k) (blockStart k + runLen c k),
        blockInd c m - c = 1 - c := by
      intro m hm
      rw [Finset.mem_Ico] at hm
      rw [blockInd_in_block c k m hm.1 (lt_of_lt_of_le hm.2 h2), if_pos hm.2]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Nat.card_Ico,
      Nat.add_sub_cancel_left, nsmul_eq_mul]
  have hs2 : ∑ m ∈ Finset.Ico (blockStart k + runLen c k) (blockStart (k + 1)), (blockInd c m - c) =
      ((k + 3 - runLen c k : ℕ) : ℝ) * (-c) := by
    have hcongr : ∀ m ∈ Finset.Ico (blockStart k + runLen c k) (blockStart (k + 1)),
        blockInd c m - c = -c := by
      intro m hm
      rw [Finset.mem_Ico] at hm
      rw [blockInd_in_block c k m (le_trans h1 hm.1) hm.2, if_neg (not_lt.mpr hm.1), zero_sub]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hsub : blockStart (k + 1) - (blockStart k + runLen c k) = k + 3 - runLen c k := by
      simp only [blockStart]; omega
    rw [hsub]
  rw [hs1, hs2]
  have hle : runLen c k ≤ k + 3 := by have := (runLen_bounds c k).2; omega
  rw [Nat.cast_sub hle]
  ring

private lemma sum_Ico_blockInd_mul_pow (c : ℝ) (k : ℕ) (x : ℝ) :
    (1 - x) * ∑ m ∈ Finset.Ico (blockStart k) (blockStart (k + 1)), blockInd c m * x ^ m =
      x ^ blockStart k - x ^ (blockStart k + runLen c k) := by
  have h1 : blockStart k ≤ blockStart k + runLen c k := Nat.le_add_right _ _
  have h2 : blockStart k + runLen c k ≤ blockStart (k + 1) := by
    simp only [blockStart]; have := (runLen_bounds c k).2; omega
  rw [← Finset.sum_Ico_consecutive _ h1 h2]
  have hs1 : ∑ m ∈ Finset.Ico (blockStart k) (blockStart k + runLen c k), blockInd c m * x ^ m =
      ∑ m ∈ Finset.Ico (blockStart k) (blockStart k + runLen c k), x ^ m := by
    refine Finset.sum_congr rfl (fun m hm => ?_)
    rw [Finset.mem_Ico] at hm
    rw [blockInd_in_block c k m hm.1 (lt_of_lt_of_le hm.2 h2), if_pos hm.2, one_mul]
  have hs2 : ∑ m ∈ Finset.Ico (blockStart k + runLen c k) (blockStart (k + 1)), blockInd c m * x ^ m = 0 := by
    refine Finset.sum_eq_zero (fun m hm => ?_)
    rw [Finset.mem_Ico] at hm
    rw [blockInd_in_block c k m (le_trans h1 hm.1) hm.2, if_neg (not_lt.mpr hm.1), zero_mul]
  rw [hs1, hs2, add_zero]
  have hshift : ∑ m ∈ Finset.Ico (blockStart k) (blockStart k + runLen c k), x ^ m =
      x ^ blockStart k * ∑ j ∈ Finset.range (runLen c k), x ^ j := by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => by rw [pow_add])
  rw [hshift]
  have hgeom : (1 - x) * ∑ j ∈ Finset.range (runLen c k), x ^ j = 1 - x ^ runLen c k := by
    have h := mul_geom_sum x (runLen c k)
    have : (1 - x) * ∑ j ∈ Finset.range (runLen c k), x ^ j =
        -((x - 1) * ∑ j ∈ Finset.range (runLen c k), x ^ j) := by ring
    rw [this, h]; ring
  calc (1 - x) * (x ^ blockStart k * ∑ j ∈ Finset.range (runLen c k), x ^ j)
      = x ^ blockStart k * ((1 - x) * ∑ j ∈ Finset.range (runLen c k), x ^ j) := by ring
    _ = x ^ blockStart k * (1 - x ^ runLen c k) := by rw [hgeom]
    _ = x ^ blockStart k - x ^ (blockStart k + runLen c k) := by rw [pow_add]; ring

private lemma S_blockSeq_eq_abel (c : ℝ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    S (blockSeq c) x = (1 - x) * ∑' m, blockInd c m * x ^ m := by
  have hσ := blockSeq_strictMono c
  have hsum_ind : Summable (fun m : ℕ => blockInd c m * x ^ m) := by
    refine Summable.of_nonneg_of_le (fun m => mul_nonneg (blockInd_bounds c m).1 (pow_nonneg hx0.le m))
      (fun m => ?_) (summable_geometric_of_lt_one hx0.le hx1)
    calc blockInd c m * x ^ m ≤ 1 * x ^ m :=
        mul_le_mul_of_nonneg_right (blockInd_bounds c m).2 (pow_nonneg hx0.le m)
      _ = x ^ m := one_mul _
  have hsum_S : Summable (fun n : ℕ => (-1 : ℝ) ^ n * x ^ blockSeq c n) := by
    refine Summable.of_norm ?_
    have h1 : (fun n : ℕ => ‖(-1 : ℝ) ^ n * x ^ blockSeq c n‖) = (fun n => x ^ blockSeq c n) := by
      funext n
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Real.norm_of_nonneg (pow_nonneg hx0.le _)]
    rw [h1]
    exact (summable_geometric_of_lt_one hx0.le hx1).comp_injective hσ.injective
  have hpart : ∀ K : ℕ,
      (1 - x) * ∑ m ∈ Finset.range (blockStart K), blockInd c m * x ^ m =
        ∑ n ∈ Finset.range (2 * K), (-1 : ℝ) ^ n * x ^ blockSeq c n := by
    intro K
    induction K with
    | zero => simp [blockStart]
    | succ K ih =>
      have hle : blockStart K ≤ blockStart (K + 1) := blockStart_strictMono.monotone (Nat.le_succ K)
      rw [← Finset.sum_range_add_sum_Ico _ hle, mul_add, ih,
        sum_Ico_blockInd_mul_pow c K x,
        show 2 * (K + 1) = 2 * K + 1 + 1 by ring,
        Finset.sum_range_succ, Finset.sum_range_succ, blockSeq_even, blockSeq_odd]
      simp only [pow_mul, pow_succ]
      ring
  have hB_top : Tendsto blockStart atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b, fun k hk => le_trans hk (blockStart_ge k)⟩
  have h2_top : Tendsto (fun K : ℕ => 2 * K) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b, fun k hk => by omega⟩
  have hlhs : Tendsto (fun K : ℕ => (1 - x) * ∑ m ∈ Finset.range (blockStart K), blockInd c m * x ^ m)
      atTop (𝓝 ((1 - x) * ∑' m, blockInd c m * x ^ m)) :=
    tendsto_const_nhds.mul (hsum_ind.hasSum.tendsto_sum_nat.comp hB_top)
  have hrhs : Tendsto (fun K : ℕ => ∑ n ∈ Finset.range (2 * K), (-1 : ℝ) ^ n * x ^ blockSeq c n)
      atTop (𝓝 (S (blockSeq c) x)) :=
    hsum_S.hasSum.tendsto_sum_nat.comp h2_top
  exact tendsto_nhds_unique hrhs (hlhs.congr hpart)

private lemma exists_block_containing (N : ℕ) :
    ∃ K : ℕ, blockStart K ≤ N ∧ N < blockStart (K + 1) := by
  induction N with
  | zero => exact ⟨0, le_rfl, by simp [blockStart]⟩
  | succ N ih =>
    obtain ⟨K, hK1, hK2⟩ := ih
    by_cases h : N + 1 < blockStart (K + 1)
    · exact ⟨K, by omega, h⟩
    · have heq : N + 1 = blockStart (K + 1) := by omega
      exact ⟨K + 1, heq.ge, by rw [heq]; exact blockStart_strictMono (Nat.lt_succ_self _)⟩

private lemma blockInd_cesaro {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    Tendsto (fun N : ℕ => |∑ m ∈ Finset.range N, (blockInd c m - c)| / (N : ℝ)) atTop (𝓝 0) := by
  have hblock_sum : ∀ K : ℕ, |∑ m ∈ Finset.range (blockStart K), (blockInd c m - c)| ≤ (K : ℝ) := by
    intro K
    induction K with
    | zero => simp [blockStart]
    | succ K ih =>
      have hle : blockStart K ≤ blockStart (K + 1) := blockStart_strictMono.monotone (Nat.le_succ K)
      rw [← Finset.sum_range_add_sum_Ico _ hle, sum_Ico_blockInd]
      calc |∑ m ∈ Finset.range (blockStart K), (blockInd c m - c) +
            ((runLen c K : ℝ) - c * ((K + 3 : ℕ) : ℝ))|
          ≤ |∑ m ∈ Finset.range (blockStart K), (blockInd c m - c)| +
            |(runLen c K : ℝ) - c * ((K + 3 : ℕ) : ℝ)| := abs_add_le _ _
        _ ≤ (K : ℝ) + 1 := add_le_add ih (runLen_approx hc0 hc1 K)
        _ = ((K + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (6 / ε)
  let K₁ := max K₀ 3
  refine ⟨blockStart K₁, fun N hN => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (abs_nonneg _) (Nat.cast_nonneg _))]
  obtain ⟨K, hK1, hK2⟩ := exists_block_containing N
  have hK_ge : K₁ ≤ K := by
    by_contra hlt
    have hle : blockStart (K + 1) ≤ blockStart K₁ := blockStart_strictMono.monotone (by omega)
    omega
  have hK_ge3 : 3 ≤ K := le_trans (le_max_right K₀ 3) hK_ge
  have hK_gt : 6 / ε < (K : ℝ) := lt_of_lt_of_le hK₀ (by exact_mod_cast le_trans (le_max_left K₀ 3) hK_ge)
  have hC_le : |∑ m ∈ Finset.range N, (blockInd c m - c)| ≤ 2 * (K : ℝ) + 3 := by
    rw [← Finset.sum_range_add_sum_Ico _ hK1]
    have htail : |∑ m ∈ Finset.Ico (blockStart K) N, (blockInd c m - c)| ≤ (K : ℝ) + 3 := by
      calc |∑ m ∈ Finset.Ico (blockStart K) N, (blockInd c m - c)|
          ≤ ∑ m ∈ Finset.Ico (blockStart K) N, |blockInd c m - c| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _m ∈ Finset.Ico (blockStart K) N, (1 : ℝ) := Finset.sum_le_sum (fun m _ => by
            have hb := blockInd_bounds c m
            rw [abs_le]; constructor <;> linarith)
        _ = ((N - blockStart K : ℕ) : ℝ) := by simp
        _ ≤ (K : ℝ) + 3 := by
            have hlt : N - blockStart K ≤ K + 3 := by
              simp only [blockStart] at hK2; omega
            have : ((N - blockStart K : ℕ) : ℝ) ≤ ((K + 3 : ℕ) : ℝ) := by exact_mod_cast hlt
            simpa using this
    calc |∑ m ∈ Finset.range (blockStart K), (blockInd c m - c) +
          ∑ m ∈ Finset.Ico (blockStart K) N, (blockInd c m - c)|
        ≤ |∑ m ∈ Finset.range (blockStart K), (blockInd c m - c)| +
          |∑ m ∈ Finset.Ico (blockStart K) N, (blockInd c m - c)| := abs_add_le _ _
      _ ≤ (K : ℝ) + ((K : ℝ) + 3) := add_le_add (hblock_sum K) htail
      _ = 2 * (K : ℝ) + 3 := by ring
  have hN_ge : (K : ℝ) ^ 2 / 2 ≤ (N : ℝ) := by
    have h2B := two_mul_blockStart K
    have hle : K * K ≤ 2 * N := by nlinarith
    have hleR : ((K * K : ℕ) : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by exact_mod_cast hle
    push_cast at hleR
    linarith
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by nlinarith
  rw [div_lt_iff₀ hN_pos]
  have h2K3 : 2 * (K : ℝ) + 3 ≤ 3 * (K : ℝ) := by
    have : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge3
    linarith
  have h6 : 6 < (K : ℝ) * ε := (div_lt_iff₀ hε).mp hK_gt
  nlinarith

private lemma tendsto_abel_of_cesaro {a : ℕ → ℝ} {c : ℝ}
    (ha : ∀ m, 0 ≤ a m ∧ a m ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hces : Tendsto (fun N : ℕ => |∑ m ∈ Finset.range N, (a m - c)| / (N : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun x : ℝ => (1 - x) * ∑' m, a m * x ^ m) (𝓝[<] 1) (𝓝 c) := by
  let C : ℕ → ℝ := fun N => ∑ m ∈ Finset.range N, (a m - c)
  have hC_bound : ∀ m : ℕ, |C m| ≤ (m : ℝ) := by
    intro m
    calc |∑ j ∈ Finset.range m, (a j - c)|
        ≤ ∑ j ∈ Finset.range m, |a j - c| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range m, (1 : ℝ) := Finset.sum_le_sum (fun j _ => by
          have hb := ha j; rw [abs_le]; constructor <;> linarith)
      _ = (m : ℝ) := by simp
  have hsum_by_parts : ∀ x : ℝ, 0 < x → x < 1 →
      (1 - x) * ∑' m, a m * x ^ m - c = (1 - x) ^ 2 * ∑' m, C (m + 1) * x ^ m := by
    intro x hx0 hx1
    have hx_norm : ‖x‖ < 1 := by rw [Real.norm_of_nonneg hx0.le]; exact hx1
    have hgeom := hasSum_geometric_of_lt_one hx0.le hx1
    have hsum_a : Summable (fun m : ℕ => a m * x ^ m) := by
      refine Summable.of_nonneg_of_le (fun m => mul_nonneg (ha m).1 (pow_nonneg hx0.le m))
        (fun m => by
          calc a m * x ^ m ≤ 1 * x ^ m := mul_le_mul_of_nonneg_right (ha m).2 (pow_nonneg hx0.le m)
            _ = x ^ m := one_mul _) hgeom.summable
    have hsum_sub : Summable (fun m : ℕ => (a m - c) * x ^ m) := by
      have h1 : (fun m : ℕ => (a m - c) * x ^ m) = fun m => a m * x ^ m - c * x ^ m := by
        funext m; ring
      rw [h1]
      exact hsum_a.sub (hgeom.summable.mul_left c)
    have hsum_m : Summable (fun m : ℕ => ((m + 1 : ℕ) : ℝ) * x ^ m) := by
      have h1 := (hasSum_coe_mul_geometric_of_norm_lt_one hx_norm).summable
      have h2 := hgeom.summable
      have heq : (fun m : ℕ => ((m + 1 : ℕ) : ℝ) * x ^ m) = fun m : ℕ => (m : ℝ) * x ^ m + x ^ m := by
        funext m; push_cast; ring
      rw [heq]
      exact h1.add h2
    have hsum_C : Summable (fun m : ℕ => C (m + 1) * x ^ m) := by
      refine Summable.of_norm_bounded hsum_m (fun m => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hx0.le m)]
      exact mul_le_mul_of_nonneg_right (hC_bound (m + 1)) (pow_nonneg hx0.le m)
    have hpart : ∀ N : ℕ,
        (1 - x) * ∑ m ∈ Finset.range N, (a m - c) * x ^ m =
          (1 - x) ^ 2 * (∑ m ∈ Finset.range N, C (m + 1) * x ^ m) +
            (1 - x) * C N * x ^ N := by
      intro N
      induction N with
      | zero => simp [C]
      | succ N ih =>
        rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ]
        have hstep : C (N + 1) - C N = a N - c := by
          dsimp [C]; rw [Finset.sum_range_succ]; ring
        rw [← hstep, pow_succ]
        ring
    have htail_zero : Tendsto (fun N : ℕ => (1 - x) * C N * x ^ N) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hmx_zero : Tendsto (fun N : ℕ => (N : ℝ) * x ^ N) atTop (𝓝 0) :=
        (hasSum_coe_mul_geometric_of_norm_lt_one hx_norm).summable.tendsto_atTop_zero
      have hupper : Tendsto (fun N : ℕ => (1 - x) * ((N : ℝ) * x ^ N)) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul hmx_zero
      refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_) hupper
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hx1.le),
        abs_of_nonneg (pow_nonneg hx0.le N)]
      have h1 : |C N| * x ^ N ≤ (N : ℝ) * x ^ N :=
        mul_le_mul_of_nonneg_right (hC_bound N) (pow_nonneg hx0.le N)
      have h2 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hx1.le)
      linarith
    have hlhs : Tendsto (fun N : ℕ => (1 - x) * ∑ m ∈ Finset.range N, (a m - c) * x ^ m)
        atTop (𝓝 ((1 - x) * ∑' m, (a m - c) * x ^ m)) :=
      tendsto_const_nhds.mul hsum_sub.hasSum.tendsto_sum_nat
    have hrhs : Tendsto (fun N : ℕ => (1 - x) ^ 2 * (∑ m ∈ Finset.range N, C (m + 1) * x ^ m) +
        (1 - x) * C N * x ^ N) atTop (𝓝 ((1 - x) ^ 2 * ∑' m, C (m + 1) * x ^ m)) := by
      simpa using (tendsto_const_nhds.mul hsum_C.hasSum.tendsto_sum_nat).add htail_zero
    have heq_tsum : (1 - x) * ∑' m, (a m - c) * x ^ m = (1 - x) ^ 2 * ∑' m, C (m + 1) * x ^ m :=
      tendsto_nhds_unique hlhs (hrhs.congr (fun N => (hpart N).symm))
    have hrewrite : (1 - x) * ∑' m, (a m - c) * x ^ m = (1 - x) * ∑' m, a m * x ^ m - c := by
      have h1 : (fun m : ℕ => (a m - c) * x ^ m) = fun m => a m * x ^ m - c * x ^ m := by
        funext m; ring
      rw [h1, hsum_a.tsum_sub (hgeom.summable.mul_left c), tsum_mul_left, hgeom.tsum_eq]
      have h1mx : 1 - x ≠ 0 := by linarith
      field_simp [h1mx]
    rwa [hrewrite] at heq_tsum
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [Metric.tendsto_atTop] at hces
  obtain ⟨M, hM⟩ := hces (ε / 2) (by linarith)
  let K : ℝ := ∑ m ∈ Finset.range M, |C (m + 1)|
  have hK_nn : 0 ≤ K := Finset.sum_nonneg (fun m _ => abs_nonneg _)
  let δ : ℝ := min (1 / 2) (Real.sqrt (ε / (2 * (K + 1))))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
  filter_upwards [Ioo_mem_nhdsLT (show 1 - δ < 1 by linarith)] with x hx
  have hx0 : 0 < x := by
    have : δ ≤ 1 / 2 := min_le_left _ _
    linarith [hx.1]
  have hx1 : x < 1 := hx.2
  have hx_norm : ‖x‖ < 1 := by rw [Real.norm_of_nonneg hx0.le]; exact hx1
  have h1mx_pos : 0 < 1 - x := by linarith
  have h1mx_lt : 1 - x < Real.sqrt (ε / (2 * (K + 1))) := by
    have : δ ≤ Real.sqrt (ε / (2 * (K + 1))) := min_le_right _ _
    linarith [hx.1]
  rw [Real.dist_eq, hsum_by_parts x hx0 hx1, abs_mul, abs_of_nonneg (sq_nonneg (1 - x))]
  have hsum_m1 : HasSum (fun m : ℕ => ((m + 1 : ℕ) : ℝ) * x ^ m) (1 / (1 - x) ^ 2) := by
    have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hx_norm
    have h2 := hasSum_geometric_of_lt_one hx0.le hx1
    have hadd := h1.add h2
    have hfn : (fun m : ℕ => (m : ℝ) * x ^ m + x ^ m) = fun m : ℕ => ((m + 1 : ℕ) : ℝ) * x ^ m := by
      funext m; push_cast; ring
    have hval : x / (1 - x) ^ 2 + (1 - x)⁻¹ = 1 / (1 - x) ^ 2 := by
      have hsq_ne : (1 - x) ^ 2 ≠ 0 := pow_ne_zero 2 h1mx_pos.ne'
      rw [← one_div, div_add_div _ _ hsq_ne h1mx_pos.ne',
        div_eq_div_iff (mul_ne_zero hsq_ne h1mx_pos.ne') hsq_ne]
      ring
    rwa [hfn, hval] at hadd
  have hsum_C : Summable (fun m : ℕ => C (m + 1) * x ^ m) := by
    refine Summable.of_norm_bounded hsum_m1.summable (fun m => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hx0.le m)]
    exact mul_le_mul_of_nonneg_right (hC_bound (m + 1)) (pow_nonneg hx0.le m)
  rw [← hsum_C.sum_add_tsum_nat_add M]
  have hhead : |∑ m ∈ Finset.range M, C (m + 1) * x ^ m| ≤ K := by
    calc |∑ m ∈ Finset.range M, C (m + 1) * x ^ m|
        ≤ ∑ m ∈ Finset.range M, |C (m + 1) * x ^ m| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.range M, |C (m + 1)| := Finset.sum_le_sum (fun m _ => by
          rw [abs_mul, abs_of_nonneg (pow_nonneg hx0.le m)]
          exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx0.le hx1.le))
      _ = K := rfl
  have htail_sum : Summable (fun m : ℕ => C (m + M + 1) * x ^ (m + M)) := by
    have h := (summable_nat_add_iff M).mpr hsum_C
    simpa [Nat.add_assoc, Nat.add_comm 1 M] using h
  have htail_bound_sum : Summable (fun m : ℕ => (ε / 2) * (((m + M + 1 : ℕ) : ℝ) * x ^ (m + M))) := by
    have h := (summable_nat_add_iff M).mpr hsum_m1.summable
    have h' : Summable (fun m : ℕ => ((m + M + 1 : ℕ) : ℝ) * x ^ (m + M)) := by
      simpa [Nat.add_assoc, Nat.add_comm 1 M] using h
    exact h'.mul_left (ε / 2)
  have htail_le_term : ∀ m : ℕ, |C (m + M + 1) * x ^ (m + M)| ≤
      (ε / 2) * (((m + M + 1 : ℕ) : ℝ) * x ^ (m + M)) := by
    intro m
    rw [abs_mul, abs_of_nonneg (pow_nonneg hx0.le _)]
    have hm_ge : M ≤ m + M + 1 := by omega
    have hstep := hM (m + M + 1) hm_ge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (abs_nonneg _) (Nat.cast_nonneg _))] at hstep
    have hpos : (0 : ℝ) < ((m + M + 1 : ℕ) : ℝ) := by positivity
    have hC_le : |C (m + M + 1)| ≤ (ε / 2) * ((m + M + 1 : ℕ) : ℝ) :=
      (div_lt_iff₀ hpos).mp hstep |>.le
    calc |C (m + M + 1)| * x ^ (m + M)
        ≤ ((ε / 2) * ((m + M + 1 : ℕ) : ℝ)) * x ^ (m + M) :=
          mul_le_mul_of_nonneg_right hC_le (pow_nonneg hx0.le _)
      _ = (ε / 2) * (((m + M + 1 : ℕ) : ℝ) * x ^ (m + M)) := by ring
  have htail : |∑' m, C (m + M + 1) * x ^ (m + M)| ≤ (ε / 2) / (1 - x) ^ 2 := by
    have h1 : |∑' m, C (m + M + 1) * x ^ (m + M)| ≤ ∑' m, |C (m + M + 1) * x ^ (m + M)| := by
      have habs := htail_sum.norm
      have := norm_tsum_le_tsum_norm habs
      simpa [Real.norm_eq_abs] using this
    have h2 : ∑' m, |C (m + M + 1) * x ^ (m + M)| ≤
        ∑' m, (ε / 2) * (((m + M + 1 : ℕ) : ℝ) * x ^ (m + M)) :=
      htail_sum.abs.tsum_le_tsum htail_le_term htail_bound_sum
    have h3 : ∑' m, ((m + M + 1 : ℕ) : ℝ) * x ^ (m + M) ≤ 1 / (1 - x) ^ 2 := by
      have hsplit := hsum_m1.summable.sum_add_tsum_nat_add M
      rw [hsum_m1.tsum_eq] at hsplit
      have hhead_nn : 0 ≤ ∑ i ∈ Finset.range M, ((i + 1 : ℕ) : ℝ) * x ^ i :=
        Finset.sum_nonneg (fun i _ => by positivity)
      have hshift : (∑' i, ((i + M + 1 : ℕ) : ℝ) * x ^ (i + M)) =
          ∑' i, ((i + M + 1 : ℕ) : ℝ) * x ^ (i + M) := rfl
      have heq : (∑' i, ((i + M + 1 : ℕ) : ℝ) * x ^ (i + M)) =
          ∑' i, ((i + M + 1 : ℕ) : ℝ) * x ^ (i + M) := rfl
      have hsplit' : ∑ i ∈ Finset.range M, ((i + 1 : ℕ) : ℝ) * x ^ i +
          ∑' i, ((i + M + 1 : ℕ) : ℝ) * x ^ (i + M) = 1 / (1 - x) ^ 2 := by
        convert hsplit using 2
      linarith
    calc |∑' m, C (m + M + 1) * x ^ (m + M)|
        ≤ ∑' m, (ε / 2) * (((m + M + 1 : ℕ) : ℝ) * x ^ (m + M)) := le_trans h1 h2
      _ = (ε / 2) * ∑' m, ((m + M + 1 : ℕ) : ℝ) * x ^ (m + M) := tsum_mul_left
      _ ≤ (ε / 2) * (1 / (1 - x) ^ 2) := mul_le_mul_of_nonneg_left h3 (by linarith)
      _ = (ε / 2) / (1 - x) ^ 2 := by ring
  have h1mx_sq : (1 - x) ^ 2 < ε / (2 * (K + 1)) := by
    have hsq := pow_lt_pow_left₀ h1mx_lt h1mx_pos.le (show 2 ≠ 0 by norm_num)
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have hhead_eps : (1 - x) ^ 2 * K < ε / 2 := by
    have h1 : (1 - x) ^ 2 * (K + 1) < ε / 2 := by
      have := mul_lt_mul_of_pos_right h1mx_sq (show 0 < K + 1 by positivity)
      have hne : K + 1 ≠ 0 := by positivity
      have heq : ε / (2 * (K + 1)) * (K + 1) = ε / 2 := by field_simp [hne]
      rwa [heq] at this
    nlinarith [sq_nonneg (1 - x)]
  have hsplit_abs : |∑ m ∈ Finset.range M, C (m + 1) * x ^ m +
      ∑' m, C (m + M + 1) * x ^ (m + M)| ≤ K + (ε / 2) / (1 - x) ^ 2 := by
    calc |∑ m ∈ Finset.range M, C (m + 1) * x ^ m + ∑' m, C (m + M + 1) * x ^ (m + M)|
        ≤ |∑ m ∈ Finset.range M, C (m + 1) * x ^ m| +
          |∑' m, C (m + M + 1) * x ^ (m + M)| := abs_add_le _ _
      _ ≤ K + (ε / 2) / (1 - x) ^ 2 := add_le_add hhead htail
  have htail_eq : ∑' m, C (m + M + 1) * x ^ (m + M) = ∑' m, C (m + M + 1) * x ^ (m + M) := rfl
  have hmul_le : (1 - x) ^ 2 * |∑ m ∈ Finset.range M, C (m + 1) * x ^ m +
      ∑' m, C (m + M + 1) * x ^ (m + M)| ≤ (1 - x) ^ 2 * K + ε / 2 := by
    have h := mul_le_mul_of_nonneg_left hsplit_abs (sq_nonneg (1 - x))
    have hne : (1 - x) ^ 2 ≠ 0 := pow_ne_zero 2 h1mx_pos.ne'
    have hr : (1 - x) ^ 2 * (K + (ε / 2) / (1 - x) ^ 2) = (1 - x) ^ 2 * K + ε / 2 := by
      field_simp [hne]
    rwa [hr] at h
  have hsame : (∑ m ∈ Finset.range M, C (m + 1) * x ^ m + ∑' i, C (i + M + 1) * x ^ (i + M)) =
      (∑ m ∈ Finset.range M, C (m + 1) * x ^ m + ∑' i, C (i + M + 1) * x ^ (i + M)) := rfl
  have hfin : (1 - x) ^ 2 * |∑ m ∈ Finset.range M, C (m + 1) * x ^ m +
      ∑' i, C (i + M + 1) * x ^ (i + M)| < ε := by linarith
  convert hfin using 3

private lemma isLimitValue_of_mem_Icc {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) : IsLimitValue c := by
  refine ⟨blockSeq c, blockSeq_strictMono c, ?_⟩
  have ht := tendsto_abel_of_cesaro (blockInd_bounds c) hc.1 hc.2 (blockInd_cesaro hc.1 hc.2)
  refine ht.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx
  exact (S_blockSeq_eq_abel c hx.1 hx.2).symm

private lemma isLimitValue_iff (c : ℝ) : IsLimitValue c ↔ c ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨limit_in_Icc c, isLimitValue_of_mem_Icc⟩

private def fastSeq : ℕ → ℕ
  | 0 => 1
  | n + 1 => 16 * (n + 2) * fastSeq n

private lemma fastSeq_pos (n : ℕ) : 0 < fastSeq n := by
  induction n with
  | zero => simp [fastSeq]
  | succ n ih => simp only [fastSeq]; positivity

private lemma fastSeq_strictMono : StrictMono fastSeq := by
  refine strictMono_nat_of_lt_succ (fun n => ?_)
  have hpos := fastSeq_pos n
  simp only [fastSeq]
  nlinarith

private lemma fastSeq_ge (n : ℕ) : n + 1 ≤ fastSeq n := by
  induction n with
  | zero => simp [fastSeq]
  | succ n ih => simp only [fastSeq]; nlinarith

private lemma half_rpow_ge_one_sub {a : ℝ} (ha0 : 0 ≤ a) :
    1 - a ≤ (1 / 2 : ℝ) ^ a := by
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have h1 : (1 / 2 : ℝ) ^ a = Real.exp (-(a * Real.log 2)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    congr 1
    rw [one_div, Real.log_inv]
    ring
  rw [h1]
  have h2 := Real.add_one_le_exp (-(a * Real.log 2))
  nlinarith

private lemma half_rpow_quarter_gt : (4 / 5 : ℝ) < (1 / 2 : ℝ) ^ ((1 / 4 : ℝ)) := by
  have h4 : (4 / 5 : ℝ) ^ (4 : ℕ) < ((1 / 2 : ℝ) ^ ((1 / 4 : ℝ))) ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast ((1 / 2 : ℝ) ^ (1 / 4 : ℝ)) 4,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  exact lt_of_pow_lt_pow_left₀ 4 (Real.rpow_nonneg (by norm_num) _) h4

private lemma exists_divergent_seq :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ¬ ∃ c : ℝ, Tendsto (S σ) (𝓝[<] 1) (𝓝 c) := by
  refine ⟨fastSeq, fastSeq_strictMono, ?_⟩
  rintro ⟨c, hc⟩
  let xSeq : ℕ → ℝ := fun m => (1 / 2 : ℝ) ^ (1 / (4 * (fastSeq (2 * m) : ℝ)))
  let ySeq : ℕ → ℝ := fun m => (1 / 2 : ℝ) ^ (1 / (4 * (fastSeq (2 * m + 1) : ℝ)))
  have hx_Ioo : ∀ m : ℕ, xSeq m ∈ Set.Ioo (0 : ℝ) 1 := by
    intro m
    have hpos : 0 < (fastSeq (2 * m) : ℝ) := by exact_mod_cast fastSeq_pos (2 * m)
    exact ⟨Real.rpow_pos_of_pos (by norm_num) _,
      Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)⟩
  have hy_Ioo : ∀ m : ℕ, ySeq m ∈ Set.Ioo (0 : ℝ) 1 := by
    intro m
    have hpos : 0 < (fastSeq (2 * m + 1) : ℝ) := by exact_mod_cast fastSeq_pos (2 * m + 1)
    exact ⟨Real.rpow_pos_of_pos (by norm_num) _,
      Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)⟩
  have hx_tendsto : Tendsto xSeq atTop (𝓝[<] 1) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall (fun m => (hx_Ioo m).2)⟩
    have hexp : Tendsto (fun m : ℕ => (1 : ℝ) / (4 * (fastSeq (2 * m) : ℝ))) atTop (𝓝 0) := by
      refine squeeze_zero (fun m => by positivity) (fun m => ?_)
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have hge : (m : ℝ) + 1 ≤ 4 * (fastSeq (2 * m) : ℝ) := by
        have := fastSeq_ge (2 * m)
        have : ((m + 1 : ℕ) : ℝ) ≤ (fastSeq (2 * m) : ℝ) := by exact_mod_cast (show m + 1 ≤ fastSeq (2 * m) by omega)
        push_cast at this
        linarith
      exact one_div_le_one_div_of_le (by positivity) hge
    have hcont : ContinuousAt (fun t : ℝ => (1 / 2 : ℝ) ^ t) 0 :=
      ContinuousAt.rpow continuousAt_const continuousAt_id (Or.inl (by norm_num))
    have hcomp := hcont.tendsto.comp hexp
    rw [Real.rpow_zero] at hcomp
    exact hcomp
  have hy_tendsto : Tendsto ySeq atTop (𝓝[<] 1) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall (fun m => (hy_Ioo m).2)⟩
    have hexp : Tendsto (fun m : ℕ => (1 : ℝ) / (4 * (fastSeq (2 * m + 1) : ℝ))) atTop (𝓝 0) := by
      refine squeeze_zero (fun m => by positivity) (fun m => ?_)
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have hge : (m : ℝ) + 1 ≤ 4 * (fastSeq (2 * m + 1) : ℝ) := by
        have := fastSeq_ge (2 * m + 1)
        have : ((m + 1 : ℕ) : ℝ) ≤ (fastSeq (2 * m + 1) : ℝ) := by exact_mod_cast (show m + 1 ≤ fastSeq (2 * m + 1) by omega)
        push_cast at this
        linarith
      exact one_div_le_one_div_of_le (by positivity) hge
    have hcont : ContinuousAt (fun t : ℝ => (1 / 2 : ℝ) ^ t) 0 :=
      ContinuousAt.rpow continuousAt_const continuousAt_id (Or.inl (by norm_num))
    have hcomp := hcont.tendsto.comp hexp
    rw [Real.rpow_zero] at hcomp
    exact hcomp
  have hS_x_ge : ∀ m : ℕ, 1 ≤ m → (11 / 20 : ℝ) ≤ S fastSeq (xSeq m) := by
    intro m hm
    set x := xSeq m
    have hx0 : 0 < x := (hx_Ioo m).1
    have hx1 : x < 1 := (hx_Ioo m).2
    have hanti : Antitone (fun n => x ^ fastSeq n) := fun a b hab =>
      pow_le_pow_of_le_one hx0.le hx1.le (fastSeq_strictMono.monotone hab)
    have hsum : Summable (fun n => x ^ fastSeq n) :=
      (summable_geometric_of_lt_one hx0.le hx1).comp_injective fastSeq_strictMono.injective
    have ht := hsum.tendsto_alternating_series_tsum
    have hlow := hanti.alternating_series_le_tendsto ht (m + 1)
    have hpair_sum : ∀ k : ℕ,
        ∑ i ∈ Finset.range (2 * k), (-1 : ℝ) ^ i * x ^ fastSeq i =
          ∑ r ∈ Finset.range k, (x ^ fastSeq (2 * r) - x ^ fastSeq (2 * r + 1)) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
          ih, Finset.sum_range_succ]
        simp only [pow_mul, pow_succ]
        ring
    rw [hpair_sum (m + 1), Finset.sum_range_succ] at hlow
    have hprev_nn : 0 ≤ ∑ r ∈ Finset.range m, (x ^ fastSeq (2 * r) - x ^ fastSeq (2 * r + 1)) :=
      Finset.sum_nonneg (fun r _ => sub_nonneg.mpr (hanti (by omega)))
    have hpow_main : x ^ fastSeq (2 * m) = (1 / 2 : ℝ) ^ (1 / 4 : ℝ) := by
      dsimp [x, xSeq]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      congr 1
      have hne : (fastSeq (2 * m) : ℝ) ≠ 0 := by exact_mod_cast (fastSeq_pos (2 * m)).ne'
      field_simp [hne]
    have hpow_next : x ^ fastSeq (2 * m + 1) ≤ (1 / 4 : ℝ) := by
      dsimp [x, xSeq]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have hexp_ge : (2 : ℝ) ≤ 1 / (4 * (fastSeq (2 * m) : ℝ)) * (fastSeq (2 * m + 1) : ℝ) := by
        have hpos : (0 : ℝ) < (fastSeq (2 * m) : ℝ) := by exact_mod_cast fastSeq_pos (2 * m)
        have hrec : (fastSeq (2 * m + 1) : ℝ) = 16 * ((2 * m + 2 : ℕ) : ℝ) * (fastSeq (2 * m) : ℝ) := by
          simp only [fastSeq]; push_cast; ring
        rw [hrec]
        have hcalc : 1 / (4 * (fastSeq (2 * m) : ℝ)) *
            (16 * ((2 * m + 2 : ℕ) : ℝ) * (fastSeq (2 * m) : ℝ)) = 4 * ((2 * m + 2 : ℕ) : ℝ) := by
          have hne : (fastSeq (2 * m) : ℝ) ≠ 0 := hpos.ne'
          field_simp [hne]
          ring
        rw [hcalc]
        have : (2 : ℝ) ≤ ((2 * m + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ 2 * m + 2 by omega)
        linarith
      calc (1 / 2 : ℝ) ^ (1 / (4 * (fastSeq (2 * m) : ℝ)) * (fastSeq (2 * m + 1) : ℝ))
          ≤ (1 / 2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hexp_ge
        _ = 1 / 4 := by norm_num
    have hgt := half_rpow_quarter_gt
    change ∑' i, (-1 : ℝ) ^ i * x ^ fastSeq i ≥ _ at hlow
    unfold S
    linarith
  have hS_y_le : ∀ m : ℕ, 1 ≤ m → S fastSeq (ySeq m) ≤ (7 / 20 : ℝ) := by
    intro m hm
    set y := ySeq m
    have hy0 : 0 < y := (hy_Ioo m).1
    have hy1 : y < 1 := (hy_Ioo m).2
    have hanti : Antitone (fun n => y ^ fastSeq n) := fun a b hab =>
      pow_le_pow_of_le_one hy0.le hy1.le (fastSeq_strictMono.monotone hab)
    have hsum : Summable (fun n => y ^ fastSeq n) :=
      (summable_geometric_of_lt_one hy0.le hy1).comp_injective fastSeq_strictMono.injective
    have ht := hsum.tendsto_alternating_series_tsum
    have hupp := hanti.tendsto_le_alternating_series ht (m + 1)
    have hpair_sum : ∀ k : ℕ,
        ∑ i ∈ Finset.range (2 * k + 1), (-1 : ℝ) ^ i * y ^ fastSeq i =
          (∑ r ∈ Finset.range k, (y ^ fastSeq (2 * r) - y ^ fastSeq (2 * r + 1))) + y ^ fastSeq (2 * k) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by ring, Finset.sum_range_succ,
          Finset.sum_range_succ, ih, Finset.sum_range_succ]
        simp only [pow_mul, pow_succ]
        ring
    rw [hpair_sum (m + 1), Finset.sum_range_succ] at hupp
    have hpow_main : y ^ fastSeq (2 * m + 1) = (1 / 2 : ℝ) ^ (1 / 4 : ℝ) := by
      dsimp [y, ySeq]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      congr 1
      have hne : (fastSeq (2 * m + 1) : ℝ) ≠ 0 := by exact_mod_cast (fastSeq_pos (2 * m + 1)).ne'
      field_simp [hne]
    have hpow_next : y ^ fastSeq (2 * (m + 1)) ≤ (1 / 16 : ℝ) := by
      dsimp [y, ySeq]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have hexp_ge : (4 : ℝ) ≤ 1 / (4 * (fastSeq (2 * m + 1) : ℝ)) * (fastSeq (2 * (m + 1)) : ℝ) := by
        have hpos : (0 : ℝ) < (fastSeq (2 * m + 1) : ℝ) := by exact_mod_cast fastSeq_pos (2 * m + 1)
        have hrec : (fastSeq (2 * (m + 1)) : ℝ) =
            16 * ((2 * m + 3 : ℕ) : ℝ) * (fastSeq (2 * m + 1) : ℝ) := by
          rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring]
          simp only [fastSeq]; push_cast; ring
        rw [hrec]
        have hcalc : 1 / (4 * (fastSeq (2 * m + 1) : ℝ)) *
            (16 * ((2 * m + 3 : ℕ) : ℝ) * (fastSeq (2 * m + 1) : ℝ)) = 4 * ((2 * m + 3 : ℕ) : ℝ) := by
          have hne : (fastSeq (2 * m + 1) : ℝ) ≠ 0 := hpos.ne'
          field_simp [hne]
          ring
        rw [hcalc]
        have : (1 : ℝ) ≤ ((2 * m + 3 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * m + 3 by omega)
        linarith
      calc (1 / 2 : ℝ) ^ (1 / (4 * (fastSeq (2 * m + 1) : ℝ)) * (fastSeq (2 * (m + 1)) : ℝ))
          ≤ (1 / 2 : ℝ) ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hexp_ge
        _ = 1 / 16 := by norm_num
    have hprev_le : ∑ r ∈ Finset.range m, (y ^ fastSeq (2 * r) - y ^ fastSeq (2 * r + 1)) ≤ 1 / 100 := by
      have hratio : (fastSeq (2 * m - 1) : ℝ) / (4 * (fastSeq (2 * m + 1) : ℝ)) ≤ 1 / (100 * (m : ℝ)) := by
        have h2m : 2 * m = (2 * m - 1) + 1 := by omega
        have hrec1 : (fastSeq (2 * m) : ℝ) = 16 * ((2 * m + 1 : ℕ) : ℝ) * (fastSeq (2 * m - 1) : ℝ) := by
          conv_lhs => rw [h2m]
          simp only [fastSeq]
          have : 2 * m - 1 + 2 = 2 * m + 1 := by omega
          rw [this]; push_cast; ring
        have hrec2 : (fastSeq (2 * m + 1) : ℝ) = 16 * ((2 * m + 2 : ℕ) : ℝ) * (fastSeq (2 * m) : ℝ) := by
          simp only [fastSeq]; push_cast; ring
        have hpos0 : (0 : ℝ) < (fastSeq (2 * m - 1) : ℝ) := by exact_mod_cast fastSeq_pos (2 * m - 1)
        have hpos1 : (0 : ℝ) < (fastSeq (2 * m + 1) : ℝ) := by exact_mod_cast fastSeq_pos (2 * m + 1)
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
        rw [div_le_div_iff₀ (by positivity) (by positivity), hrec2, hrec1]
        have h1 : (2 : ℝ) * (m : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by push_cast; linarith
        have h2 : (2 : ℝ) ≤ ((2 * m + 2 : ℕ) : ℝ) := by push_cast; linarith
        nlinarith
      have hterm_le : ∀ r ∈ Finset.range m, y ^ fastSeq (2 * r) - y ^ fastSeq (2 * r + 1) ≤
          1 / (100 * (m : ℝ)) := by
        intro r hr
        have hr_lt : r < m := Finset.mem_range.mp hr
        have hle1 : y ^ fastSeq (2 * r) ≤ 1 := pow_le_one₀ hy0.le hy1.le
        have hge2 : y ^ fastSeq (2 * m - 1) ≤ y ^ fastSeq (2 * r + 1) := hanti (by omega)
        have hpow_ge : 1 - (fastSeq (2 * m - 1) : ℝ) / (4 * (fastSeq (2 * m + 1) : ℝ)) ≤
            y ^ fastSeq (2 * m - 1) := by
          dsimp [y, ySeq]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          have h1 := half_rpow_ge_one_sub
            (a := 1 / (4 * (fastSeq (2 * m + 1) : ℝ)) * (fastSeq (2 * m - 1) : ℝ))
            (by positivity)
          have hmul : 1 / (4 * (fastSeq (2 * m + 1) : ℝ)) * (fastSeq (2 * m - 1) : ℝ) =
              (fastSeq (2 * m - 1) : ℝ) / (4 * (fastSeq (2 * m + 1) : ℝ)) := by ring
          rwa [hmul] at h1 ⊢
        linarith
      calc ∑ r ∈ Finset.range m, (y ^ fastSeq (2 * r) - y ^ fastSeq (2 * r + 1))
          ≤ ∑ _r ∈ Finset.range m, (1 / (100 * (m : ℝ))) := Finset.sum_le_sum hterm_le
        _ = (m : ℝ) * (1 / (100 * (m : ℝ))) := by simp
        _ = 1 / 100 := by
            have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
            field_simp [hm_ne]
    have h2m_le : y ^ fastSeq (2 * m) ≤ 1 := pow_le_one₀ hy0.le hy1.le
    have hgt := half_rpow_quarter_gt
    unfold S
    linarith
  have hc_ge : (11 / 20 : ℝ) ≤ c :=
    ge_of_tendsto (hc.comp hx_tendsto) (eventually_atTop.mpr ⟨1, hS_x_ge⟩)
  have hc_le : c ≤ (7 / 20 : ℝ) :=
    le_of_tendsto (hc.comp hy_tendsto) (eventually_atTop.mpr ⟨1, hS_y_le⟩)
  linarith

end OMA.S_mo_468076_c2_Proof

theorem OMA.solution : type_of% @OMA.S_mo_468076_c2.main := by
  have hiff := OMA.S_mo_468076_c2_Proof.isLimitValue_iff
  refine ⟨⟨fun c h => (hiff c).mp h, (hiff (3 / 10)).mpr (by norm_num)⟩, hiff, ?_, ?_, ?_, ?_⟩
  · intro q
    exact hiff (q : ℝ)
  · intro hall
    have h2 : OMA.S_mo_468076_c2.IsLimitValue 2 := hall 2 (by norm_num)
    have hle := ((hiff 2).mp h2).2
    norm_num at hle
  · intro hall
    have h2 : OMA.S_mo_468076_c2.IsLimitValue ((2 : ℚ) : ℝ) := hall 2 (by norm_num)
    have hle := ((hiff ((2 : ℚ) : ℝ)).mp h2).2
    norm_num at hle
  · exact OMA.S_mo_468076_c2_Proof.exists_divergent_seq
