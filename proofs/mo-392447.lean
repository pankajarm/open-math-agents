import OMAStatements.S_mo_392447

open Filter Topology Finset

namespace OMA.S_mo_392447

private noncomputable def seqX (k : ℕ) : ℝ :=
  match k % 3 with
  | 0 => 1 / (4 * ((k / 3 : ℕ) : ℝ) + 1)
  | 1 => 1 / (4 * ((k / 3 : ℕ) : ℝ) + 3)
  | _ => 1 / (2 * ((k / 3 : ℕ) : ℝ) + 2)

private noncomputable def seqA (k : ℕ) : ℝ :=
  match k % 3 with
  | 0 => 1 / (2 * ((k / 3 : ℕ) : ℝ) + 1)
  | 1 => 1 / (2 * ((k / 3 : ℕ) : ℝ) + 2)
  | _ => -(1 / (((k / 3 : ℕ) : ℝ) + 1))

private def denomX (k : ℕ) : ℕ :=
  match k % 3 with
  | 0 => 4 * (k / 3) + 1
  | 1 => 4 * (k / 3) + 3
  | _ => 2 * (k / 3) + 2

private lemma seqX_eq_inv_denom (k : ℕ) : seqX k = 1 / (denomX k : ℝ) := by
  unfold seqX denomX
  rcases Nat.mod_lt k (by norm_num : 0 < 3) with h
  interval_cases (k % 3) <;> push_cast <;> rfl

private lemma denomX_pos (k : ℕ) : 0 < denomX k := by
  unfold denomX
  split <;> omega

private lemma denomX_injective : Function.Injective denomX := by
  intro k₁ k₂ h
  unfold denomX at h
  have h1 := Nat.mod_lt k₁ (by norm_num : 0 < 3)
  have h2 := Nat.mod_lt k₂ (by norm_num : 0 < 3)
  have hd1 := Nat.div_add_mod k₁ 3
  have hd2 := Nat.div_add_mod k₂ 3
  interval_cases r1 : k₁ % 3 <;> interval_cases r2 : k₂ % 3 <;> simp_all <;> omega

private lemma seqX_injective : Function.Injective seqX := by
  intro k₁ k₂ h
  rw [seqX_eq_inv_denom, seqX_eq_inv_denom] at h
  have h1 : (denomX k₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (denomX_pos k₁).ne'
  have h2 : (denomX k₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (denomX_pos k₂).ne'
  have heq : (denomX k₁ : ℝ) = (denomX k₂ : ℝ) := by
    field_simp [h1, h2] at h
    exact h.symm
  exact denomX_injective (Nat.cast_injective heq)

private lemma seqX_pos (k : ℕ) : 0 < seqX k := by
  rw [seqX_eq_inv_denom]
  exact div_pos one_pos (Nat.cast_pos.mpr (denomX_pos k))

private lemma seqA_ne_zero (k : ℕ) : seqA k ≠ 0 := by
  unfold seqA
  split
  · positivity
  · positivity
  · exact neg_ne_zero.mpr (by positivity)

private lemma seqX_mem_range_of_pos (d : ℕ) (hd : 0 < d) : ∃ k, denomX k = d := by
  by_cases he : d % 2 = 0
  · refine ⟨3 * (d / 2 - 1) + 2, ?_⟩
    unfold denomX
    have : (3 * (d / 2 - 1) + 2) % 3 = 2 := by omega
    have : (3 * (d / 2 - 1) + 2) / 3 = d / 2 - 1 := by omega
    simp_all; omega
  · by_cases h4 : d % 4 = 1
    · refine ⟨3 * (d / 4), ?_⟩
      unfold denomX
      have : (3 * (d / 4)) % 3 = 0 := by omega
      have : (3 * (d / 4)) / 3 = d / 4 := by omega
      simp_all; omega
    · refine ⟨3 * (d / 4) + 1, ?_⟩
      unfold denomX
      have : (3 * (d / 4) + 1) % 3 = 1 := by omega
      have : (3 * (d / 4) + 1) / 3 = d / 4 := by omega
      simp_all; omega

open Classical in
private noncomputable def fnF (t : ℝ) : ℝ :=
  if h : ∃ j : ℕ, 1 / (2 * j + 2 : ℝ) ≤ t ∧ t < 1 / (2 * j + 1 : ℝ) then
    -(1 / (((Classical.choose h : ℕ) : ℝ) + 1))
  else 0

private lemma fnF_eq_of_mem {t : ℝ} {j : ℕ}
    (h1 : 1 / (2 * j + 2 : ℝ) ≤ t) (h2 : t < 1 / (2 * j + 1 : ℝ)) :
    fnF t = -(1 / (j + 1 : ℝ)) := by
  have hex : ∃ i : ℕ, 1 / (2 * i + 2 : ℝ) ≤ t ∧ t < 1 / (2 * i + 1 : ℝ) := ⟨j, h1, h2⟩
  unfold fnF
  rw [dif_pos hex]
  congr 1
  have hc := Classical.choose_spec hex
  have heq : Classical.choose hex = j := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (2 * Classical.choose hex + 2 : ℝ) ≤ 2 * j + 1 := by
        exact_mod_cast (show 2 * Classical.choose hex + 2 ≤ 2 * j + 1 by omega)
      have hdiv : 1 / (2 * j + 1 : ℝ) ≤ 1 / (2 * Classical.choose hex + 2 : ℝ) :=
        one_div_le_one_div_of_le (by positivity) hle
      linarith [hc.1, h2]
    · have hle : (2 * j + 2 : ℝ) ≤ 2 * Classical.choose hex + 1 := by
        exact_mod_cast (show 2 * j + 2 ≤ 2 * Classical.choose hex + 1 by omega)
      have hdiv : 1 / (2 * Classical.choose hex + 1 : ℝ) ≤ 1 / (2 * j + 2 : ℝ) :=
        one_div_le_one_div_of_le (by positivity) hle
      linarith [hc.2, h1]
  rw [heq]

private lemma fnF_eq_zero_of_not_mem {t : ℝ}
    (h : ∀ j : ℕ, ¬(1 / (2 * j + 2 : ℝ) ≤ t ∧ t < 1 / (2 * j + 1 : ℝ))) :
    fnF t = 0 := by
  unfold fnF
  rw [dif_neg]
  rintro ⟨j, hj⟩
  exact h j hj

private lemma fnF_eq_zero_of_le_zero {t : ℝ} (ht : t ≤ 0) : fnF t = 0 := by
  apply fnF_eq_zero_of_not_mem
  intro j ⟨h1, _⟩
  have : (0 : ℝ) < 1 / (2 * j + 2 : ℝ) := by positivity
  linarith

private lemma fnF_eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ t) : fnF t = 0 := by
  apply fnF_eq_zero_of_not_mem
  intro j ⟨_, h2⟩
  have : 1 / (2 * j + 1 : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  linarith

private lemma fnF_eq_zero_of_even_interval {t : ℝ} {j : ℕ}
    (h1 : 1 / (2 * j + 3 : ℝ) ≤ t) (h2 : t < 1 / (2 * j + 2 : ℝ)) :
    fnF t = 0 := by
  apply fnF_eq_zero_of_not_mem
  intro i ⟨hi1, hi2⟩
  by_cases hij : i ≤ j
  · have hle : (2 * i + 2 : ℝ) ≤ 2 * j + 2 := by
      exact_mod_cast (show 2 * i + 2 ≤ 2 * j + 2 by omega)
    have : 1 / (2 * j + 2 : ℝ) ≤ 1 / (2 * i + 2 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) hle
    linarith
  · have hle : (2 * j + 3 : ℝ) ≤ 2 * i + 1 := by
      exact_mod_cast (show 2 * j + 3 ≤ 2 * i + 1 by omega)
    have : 1 / (2 * i + 1 : ℝ) ≤ 1 / (2 * j + 3 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) hle
    linarith

private lemma hasJump_odd (j : ℕ) :
    HasJump fnF (1 / (2 * j + 1 : ℝ)) (1 / (j + 1 : ℝ)) := by
  have hft : fnF (1 / (2 * j + 1 : ℝ)) = 0 := by
    cases j with
    | zero =>
      simp only [Nat.cast_zero, mul_zero, zero_add, div_one]
      exact fnF_eq_zero_of_one_le le_rfl
    | succ j' =>
      apply fnF_eq_zero_of_even_interval (j := j')
      · apply le_of_eq; push_cast; ring_nf
      · apply one_div_lt_one_div_of_lt (by positivity)
        push_cast; linarith
  constructor
  · rw [hft, zero_sub]
    apply tendsto_const_nhds.congr'
    have hlt : 1 / (2 * j + 2 : ℝ) < 1 / (2 * j + 1 : ℝ) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    filter_upwards [Ioo_mem_nhdsLT hlt] with s hs
    exact (fnF_eq_of_mem hs.1.le hs.2).symm
  · rw [hft]
    apply tendsto_const_nhds.congr'
    cases j with
    | zero =>
      simp only [Nat.cast_zero, mul_zero, zero_add, div_one]
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (fnF_eq_zero_of_one_le (le_of_lt hs)).symm
    | succ j' =>
      have hlt : 1 / (2 * (j' + 1 : ℕ) + 1 : ℝ) < 1 / (2 * j' + 2 : ℝ) := by
        apply one_div_lt_one_div_of_lt (by positivity)
        push_cast; linarith
      filter_upwards [Ioo_mem_nhdsGT hlt] with s hs
      have h1 : 1 / (2 * j' + 3 : ℝ) ≤ s := by
        have heq : (2 * (j' + 1 : ℕ) + 1 : ℝ) = 2 * j' + 3 := by push_cast; ring
        rw [← heq]; exact hs.1.le
      exact (fnF_eq_zero_of_even_interval h1 hs.2).symm

private lemma hasJump_even (j : ℕ) :
    HasJump fnF (1 / (2 * j + 2 : ℝ)) (-(1 / (j + 1 : ℝ))) := by
  have hlt1 : 1 / (2 * j + 2 : ℝ) < 1 / (2 * j + 1 : ℝ) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hft : fnF (1 / (2 * j + 2 : ℝ)) = -(1 / (j + 1 : ℝ)) :=
    fnF_eq_of_mem le_rfl hlt1
  constructor
  · rw [hft, sub_self]
    apply tendsto_const_nhds.congr'
    have hlt2 : 1 / (2 * j + 3 : ℝ) < 1 / (2 * j + 2 : ℝ) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    filter_upwards [Ioo_mem_nhdsLT hlt2] with s hs
    exact (fnF_eq_zero_of_even_interval hs.1.le hs.2).symm
  · rw [hft]
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT hlt1] with s hs
    exact (fnF_eq_of_mem hs.1.le hs.2).symm

private lemma seq_hasJump (k : ℕ) : HasJump fnF (seqX k) (seqA k) := by
  unfold seqX seqA
  have h := Nat.mod_lt k (by norm_num : 0 < 3)
  interval_cases (k % 3)
  · have h1 := hasJump_odd (2 * (k / 3))
    convert h1 using 1 <;> push_cast <;> ring
  · have h1 := hasJump_odd (2 * (k / 3) + 1)
    convert h1 using 1 <;> push_cast <;> ring
  · exact hasJump_even (k / 3)

private lemma continuousAt_fnF_zero : ContinuousAt fnF 0 := by
  rw [ContinuousAt, fnF_eq_zero_of_le_zero le_rfl, Metric.tendsto_nhds_nhds]
  intro ε hε
  refine ⟨ε / 2, by linarith, ?_⟩
  intro s hs
  rw [Real.dist_eq, sub_zero] at hs ⊢
  by_cases h : ∃ j : ℕ, 1 / (2 * j + 2 : ℝ) ≤ s ∧ s < 1 / (2 * j + 1 : ℝ)
  · obtain ⟨j, hj1, hj2⟩ := h
    rw [fnF_eq_of_mem hj1 hj2]
    have hpos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    rw [abs_neg, abs_of_pos (one_div_pos.mpr hpos)]
    have h2 : 1 / ((j : ℝ) + 1) ≤ 2 * s := by
      have : 1 / ((j : ℝ) + 1) = 2 * (1 / (2 * (j : ℝ) + 2)) := by
        field_simp
      rw [this]
      linarith
    have hs_pos : 0 < s := lt_of_lt_of_le (by positivity) hj1
    rw [abs_of_pos hs_pos] at hs
    linarith
  · push Not at h
    rw [fnF_eq_zero_of_not_mem (fun j ⟨h1, h2⟩ => not_le.mpr h2 (h j h1)), abs_zero]
    exact hε

private lemma continuousAt_fnF_of_not_mem (t : ℝ) (ht : t ∉ Set.range seqX) :
    ContinuousAt fnF t := by
  rcases lt_trichotomy t 0 with hneg | rfl | hpos
  · apply (continuousAt_const (y := (0 : ℝ))).congr
    filter_upwards [Iio_mem_nhds hneg] with s hs
    exact (fnF_eq_zero_of_le_zero (le_of_lt hs)).symm
  · exact continuousAt_fnF_zero
  · by_cases h1 : 1 < t
    · apply (continuousAt_const (y := (0 : ℝ))).congr
      filter_upwards [Ioi_mem_nhds h1] with s hs
      exact (fnF_eq_zero_of_one_le (le_of_lt hs)).symm
    · push Not at h1
      have hinv : 1 ≤ 1 / t := (one_le_div hpos).mpr h1
      set d := Nat.floor (1 / t) with hd_def
      have hd_pos : 0 < d := Nat.floor_pos.mpr hinv
      have hd_le : (d : ℝ) ≤ 1 / t := Nat.floor_le (by positivity)
      have hd_lt : 1 / t < (d : ℝ) + 1 := Nat.lt_floor_add_one (1 / t)
      have ht_le : t ≤ 1 / (d : ℝ) := (le_div_iff₀ (Nat.cast_pos.mpr hd_pos)).mpr (by
        rw [mul_comm]; exact (le_div_iff₀ hpos).mp hd_le)
      have ht_ne : t ≠ 1 / (d : ℝ) := by
        intro heq
        obtain ⟨k, hk⟩ := seqX_mem_range_of_pos d hd_pos
        exact ht ⟨k, by rw [seqX_eq_inv_denom, hk, heq]⟩
      have ht_lt : t < 1 / (d : ℝ) := lt_of_le_of_ne ht_le ht_ne
      have ht_gt : 1 / ((d : ℝ) + 1) < t := (div_lt_iff₀ (by positivity)).mpr (by
        rw [mul_comm]; exact (div_lt_iff₀ hpos).mp hd_lt)
      rcases Nat.even_or_odd d with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hm_pos : 0 < m := by omega
        have heq_d : (d : ℝ) = 2 * (m - 1 : ℕ) + 2 := by
          have : d = 2 * (m - 1) + 2 := by omega
          exact_mod_cast this
        have heq_d1 : (d : ℝ) + 1 = 2 * (m - 1 : ℕ) + 3 := by linarith
        apply (continuousAt_const (y := (0 : ℝ))).congr
        filter_upwards [Ioo_mem_nhds ht_gt ht_lt] with s hs
        exact (fnF_eq_zero_of_even_interval (j := m - 1) (by rw [← heq_d1]; exact hs.1.le) (by rw [← heq_d]; exact hs.2)).symm
      · have heq_d : (d : ℝ) = 2 * m + 1 := by exact_mod_cast hm
        have heq_d1 : (d : ℝ) + 1 = 2 * m + 2 := by linarith
        apply (continuousAt_const (y := -(1 / (m + 1 : ℝ)))).congr
        filter_upwards [Ioo_mem_nhds ht_gt ht_lt] with s hs
        exact (fnF_eq_of_mem (j := m) (by rw [← heq_d1]; exact hs.1.le) (by rw [← heq_d]; exact hs.2)).symm

private lemma sum_seqA_mul_three (M : ℕ) :
    ∑ k ∈ Finset.range (3 * M), seqA k =
      ∑ j ∈ Finset.range (2 * M), ((-1 : ℝ) ^ j) / (j + 1 : ℝ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have h1 : 3 * (M + 1) = 3 * M + 3 := by ring
    have h2 : 2 * (M + 1) = 2 * M + 2 := by ring
    rw [h1, h2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Finset.sum_range_succ, Finset.sum_range_succ]
    have ha0 : seqA (3 * M) = 1 / (2 * M + 1 : ℝ) := by
      unfold seqA
      have : (3 * M) % 3 = 0 := by omega
      have : (3 * M) / 3 = M := by omega
      simp_all
    have ha1 : seqA (3 * M + 1) = 1 / (2 * M + 2 : ℝ) := by
      unfold seqA
      have : (3 * M + 1) % 3 = 1 := by omega
      have : (3 * M + 1) / 3 = M := by omega
      simp_all
    have ha2 : seqA (3 * M + 2) = -(1 / (M + 1 : ℝ)) := by
      unfold seqA
      have : (3 * M + 2) % 3 = 2 := by omega
      have : (3 * M + 2) / 3 = M := by omega
      simp_all
    rw [ha0, ha1, ha2]
    have hpow0 : (-1 : ℝ) ^ (2 * M) = 1 := by rw [pow_mul]; norm_num
    have hpow1 : (-1 : ℝ) ^ (2 * M + 1) = -1 := by rw [pow_succ, hpow0]; norm_num
    rw [hpow0, hpow1]
    push_cast
    have hm1 : (M : ℝ) + 1 ≠ 0 := by positivity
    have hm2 : 2 * (M : ℝ) + 1 ≠ 0 := by positivity
    have hm3 : 2 * (M : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hm1, hm2, hm3]
    ring

private lemma alt_harmonic_eq_integral (N : ℕ) :
    ∑ j ∈ Finset.range (2 * N), ((-1 : ℝ) ^ j) / (j + 1 : ℝ) =
      Real.log 2 - ∫ x in (0 : ℝ)..1, x ^ (2 * N) / (1 + x) := by
  have hgeom : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      ∑ j ∈ Finset.range (2 * N), (-x) ^ j = 1 / (1 + x) - x ^ (2 * N) / (1 + x) := by
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    have h1x : 1 + x ≠ 0 := by linarith [hx.1]
    have hsum := geom_sum_mul (-x) (2 * N)
    have hpow : (-x) ^ (2 * N) = x ^ (2 * N) := by
      rw [neg_eq_neg_one_mul, mul_pow, show (-1 : ℝ) ^ (2 * N) = 1 by rw [pow_mul]; norm_num, one_mul]
    rw [hpow] at hsum
    have hsub : -x - 1 = -(1 + x) := by ring
    rw [hsub] at hsum
    field_simp [h1x]
    linarith
  have hint_eq : ∫ x in (0 : ℝ)..1, ∑ j ∈ Finset.range (2 * N), (-x) ^ j =
      ∫ x in (0 : ℝ)..1, (1 / (1 + x) - x ^ (2 * N) / (1 + x)) :=
    intervalIntegral.integral_congr hgeom
  have hint_lhs : ∫ x in (0 : ℝ)..1, ∑ j ∈ Finset.range (2 * N), (-x) ^ j =
      ∑ j ∈ Finset.range (2 * N), ((-1 : ℝ) ^ j) / (j + 1 : ℝ) := by
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro j _
      have : (fun x : ℝ => (-x) ^ j) = fun x : ℝ => (-1 : ℝ) ^ j * x ^ j := by
        ext x; rw [neg_eq_neg_one_mul, mul_pow]
      rw [this, intervalIntegral.integral_const_mul, integral_pow]
      simp [div_eq_mul_inv]
    · intro j _
      exact (continuous_neg.pow j).intervalIntegrable 0 1
  have hcont1 : ContinuousOn (fun x : ℝ => 1 / (1 + x)) (Set.uIcc 0 1) := by
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    exact (continuousAt_const.div (continuousAt_const.add continuousAt_id) (by dsimp only [Pi.add_apply, id]; linarith [hx.1])).continuousWithinAt
  have hcont2 : ContinuousOn (fun x : ℝ => x ^ (2 * N) / (1 + x)) (Set.uIcc 0 1) := by
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    exact ((continuousAt_id.pow _).div (continuousAt_const.add continuousAt_id) (by dsimp only [Pi.add_apply, id]; linarith [hx.1])).continuousWithinAt
  have hint_log : ∫ x in (0 : ℝ)..1, (1 / (1 + x) : ℝ) = Real.log 2 := by
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + x)) x := by
      intro x hx
      rw [Set.uIcc_of_le zero_le_one] at hx
      have hd := (hasDerivAt_id x).const_add 1
      simpa [one_div] using hd.log (by dsimp only [id]; linarith [hx.1])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont1.intervalIntegrable)]
    norm_num
  rw [← hint_lhs, hint_eq, intervalIntegral.integral_sub hcont1.intervalIntegrable hcont2.intervalIntegrable, hint_log]

private lemma tendsto_sum_seqA :
    Tendsto (fun N => ∑ k ∈ Finset.range N, seqA k) atTop (𝓝 (Real.log 2)) := by
  have h3 : Tendsto (fun M => ∑ k ∈ Finset.range (3 * M), seqA k) atTop (𝓝 (Real.log 2)) := by
    have hint_zero : Tendsto (fun M : ℕ => ∫ x in (0 : ℝ)..1, x ^ (2 * M) / (1 + x)) atTop (𝓝 0) := by
      apply squeeze_zero
      · intro M
        apply intervalIntegral.integral_nonneg zero_le_one
        intro x hx
        exact div_nonneg (pow_nonneg hx.1 _) (by linarith [hx.1])
      · intro M
        have hle : ∫ x in (0 : ℝ)..1, x ^ (2 * M) / (1 + x) ≤ ∫ x in (0 : ℝ)..1, x ^ (2 * M) := by
          apply intervalIntegral.integral_mono_on zero_le_one
          · apply ContinuousOn.intervalIntegrable
            intro x hx
            rw [Set.uIcc_of_le zero_le_one] at hx
            exact ((continuousAt_id.pow _).div (continuousAt_const.add continuousAt_id) (by dsimp only [Pi.add_apply, id]; linarith [hx.1])).continuousWithinAt
          · exact (continuous_pow (2 * M)).intervalIntegrable 0 1
          · intro x hx
            exact div_le_self (pow_nonneg hx.1 _) (by linarith [hx.1])
        calc ∫ x in (0 : ℝ)..1, x ^ (2 * M) / (1 + x)
            ≤ ∫ x in (0 : ℝ)..1, x ^ (2 * M) := hle
          _ = 1 / ((2 * M : ℕ) + 1 : ℝ) := by rw [integral_pow]; simp
      · have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        exact h1.comp (tendsto_atTop_mono (fun M => show M ≤ 2 * M by omega) tendsto_id)
    have : (fun M => ∑ k ∈ Finset.range (3 * M), seqA k) =
        fun M => Real.log 2 - ∫ x in (0 : ℝ)..1, x ^ (2 * M) / (1 + x) := by
      ext M; rw [sum_seqA_mul_three, alt_harmonic_eq_integral]
    rw [this]
    simpa using tendsto_const_nhds.sub hint_zero
  rw [Metric.tendsto_atTop] at h3 ⊢
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := h3 (ε / 2) (by linarith)
  obtain ⟨M₁, hM₁⟩ := exists_nat_gt (4 / ε)
  refine ⟨3 * max M₀ M₁, ?_⟩
  intro N hN
  set M := N / 3
  have hM_ge0 : M₀ ≤ M := by omega
  have hM_ge1 : M₁ ≤ M := by omega
  have hdist3 := hM₀ M hM_ge0
  have hN_eq : N = 3 * M + N % 3 := (Nat.div_add_mod N 3).symm
  have hrem_lt : N % 3 < 3 := Nat.mod_lt N (by norm_num)
  have hdiff : |∑ k ∈ Finset.range N, seqA k - ∑ k ∈ Finset.range (3 * M), seqA k| < ε / 2 := by
    have hM_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    have h4M : 2 / ((M : ℝ) + 1) < ε / 2 := by
      have hM1_lt : 4 / ε < (M : ℝ) + 1 := by
        have : (M₁ : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hM_ge1
        linarith
      rw [div_lt_iff₀ hM_pos]
      have := (div_lt_iff₀ hε).mp hM1_lt
      linarith
    interval_cases r : N % 3
    · have : N = 3 * M := by omega
      rw [this, sub_self, abs_zero]; linarith
    · have : N = 3 * M + 1 := by omega
      rw [this, Finset.sum_range_succ, add_sub_cancel_left]
      have ha : seqA (3 * M) = 1 / (2 * M + 1 : ℝ) := by
        unfold seqA
        have : (3 * M) % 3 = 0 := by omega
        have : (3 * M) / 3 = M := by omega
        simp_all
      rw [ha, abs_of_pos (by positivity)]
      have : 1 / (2 * (M : ℝ) + 1) ≤ 2 / ((M : ℝ) + 1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      linarith
    · have : N = 3 * M + 2 := by omega
      rw [this, Finset.sum_range_succ, Finset.sum_range_succ, add_assoc, add_sub_cancel_left]
      have ha0 : seqA (3 * M) = 1 / (2 * M + 1 : ℝ) := by
        unfold seqA
        have : (3 * M) % 3 = 0 := by omega
        have : (3 * M) / 3 = M := by omega
        simp_all
      have ha1 : seqA (3 * M + 1) = 1 / (2 * M + 2 : ℝ) := by
        unfold seqA
        have : (3 * M + 1) % 3 = 1 := by omega
        have : (3 * M + 1) / 3 = M := by omega
        simp_all
      rw [ha0, ha1, abs_of_pos (by positivity)]
      have hle1 : 1 / (2 * (M : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have hle2 : 1 / (2 * (M : ℝ) + 2) ≤ 1 / ((M : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have hsum2 : 1 / ((M : ℝ) + 1) + 1 / ((M : ℝ) + 1) = 2 / ((M : ℝ) + 1) := by ring
      linarith
  rw [Real.dist_eq] at hdist3 ⊢
  calc |∑ k ∈ Finset.range N, seqA k - Real.log 2|
      = |(∑ k ∈ Finset.range N, seqA k - ∑ k ∈ Finset.range (3 * M), seqA k) +
          (∑ k ∈ Finset.range (3 * M), seqA k - Real.log 2)| := by ring_nf
    _ ≤ |∑ k ∈ Finset.range N, seqA k - ∑ k ∈ Finset.range (3 * M), seqA k| +
          |∑ k ∈ Finset.range (3 * M), seqA k - Real.log 2| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hdiff hdist3
    _ = ε := by ring

private lemma tail_sum_eq_neg_fnF {t : ℝ} {M₀ : ℕ}
    (hM₀ : 1 / (2 * M₀ + 1 : ℝ) < t) :
    ∑ k ∈ (Finset.range (3 * M₀)).filter (fun k => t < seqX k), seqA k = -fnF t := by
  have hsplit : ∑ k ∈ (Finset.range (3 * M₀)).filter (fun k => t < seqX k), seqA k =
      ∑ k ∈ Finset.range (3 * M₀), if t < seqX k then seqA k else 0 := by
    rw [Finset.sum_filter]
  rw [hsplit]
  have hgroup : ∀ M : ℕ,
      ∑ k ∈ Finset.range (3 * M), (if t < seqX k then seqA k else 0) =
      (∑ j ∈ Finset.range (2 * M), if t < 1 / (2 * j + 1 : ℝ) then 1 / (j + 1 : ℝ) else 0) +
      (∑ j ∈ Finset.range M, if t < 1 / (2 * j + 2 : ℝ) then -(1 / (j + 1 : ℝ)) else 0) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [show 3 * (M + 1) = 3 * M + 3 by ring, show 2 * (M + 1) = 2 * M + 2 by ring,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
          Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      have hx0 : seqX (3 * M) = 1 / (2 * (2 * M : ℕ) + 1 : ℝ) := by
        unfold seqX
        have : (3 * M) % 3 = 0 := by omega
        have : (3 * M) / 3 = M := by omega
        simp_all; ring_nf
      have ha0 : seqA (3 * M) = 1 / ((2 * M : ℕ) + 1 : ℝ) := by
        unfold seqA
        have : (3 * M) % 3 = 0 := by omega
        have : (3 * M) / 3 = M := by omega
        simp_all
      have hx1 : seqX (3 * M + 1) = 1 / (2 * (2 * M + 1 : ℕ) + 1 : ℝ) := by
        unfold seqX
        have : (3 * M + 1) % 3 = 1 := by omega
        have : (3 * M + 1) / 3 = M := by omega
        simp_all; ring_nf
      have ha1 : seqA (3 * M + 1) = 1 / ((2 * M + 1 : ℕ) + 1 : ℝ) := by
        unfold seqA
        have : (3 * M + 1) % 3 = 1 := by omega
        have : (3 * M + 1) / 3 = M := by omega
        simp_all; ring_nf
      have hx2 : seqX (3 * M + 2) = 1 / (2 * M + 2 : ℝ) := by
        unfold seqX
        have : (3 * M + 2) % 3 = 2 := by omega
        have : (3 * M + 2) / 3 = M := by omega
        simp_all
      have ha2 : seqA (3 * M + 2) = -(1 / (M + 1 : ℝ)) := by
        unfold seqA
        have : (3 * M + 2) % 3 = 2 := by omega
        have : (3 * M + 2) / 3 = M := by omega
        simp_all
      rw [hx0, ha0, hx1, ha1, hx2, ha2]
      ring
  rw [hgroup M₀]
  have htrunc : ∑ j ∈ Finset.range (2 * M₀), (if t < 1 / (2 * j + 1 : ℝ) then 1 / (j + 1 : ℝ) else 0) =
      ∑ j ∈ Finset.range M₀, (if t < 1 / (2 * j + 1 : ℝ) then 1 / (j + 1 : ℝ) else 0) := by
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro j hj hj_not
    rw [Finset.mem_range] at hj hj_not
    have hge : M₀ ≤ j := by omega
    have hle : 1 / (2 * j + 1 : ℝ) ≤ 1 / (2 * M₀ + 1 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (show 2 * M₀ + 1 ≤ 2 * j + 1 by omega))
    rw [if_neg (by linarith)]
  rw [htrunc, ← Finset.sum_add_distrib]
  by_cases hex : ∃ j : ℕ, 1 / (2 * j + 2 : ℝ) ≤ t ∧ t < 1 / (2 * j + 1 : ℝ)
  · obtain ⟨j₀, hj1, hj2⟩ := hex
    rw [fnF_eq_of_mem hj1 hj2, neg_neg]
    have hj0_lt : j₀ < M₀ := by
      by_contra hge
      push Not at hge
      have hle : 1 / (2 * j₀ + 1 : ℝ) ≤ 1 / (2 * M₀ + 1 : ℝ) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (show 2 * M₀ + 1 ≤ 2 * j₀ + 1 by omega))
      linarith
    rw [Finset.sum_eq_single j₀]
    · rw [if_pos hj2, if_neg (not_lt.mpr hj1), add_zero]
    · intro j _ hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : (2 * j + 2 : ℝ) ≤ 2 * j₀ + 1 := by
          exact_mod_cast (show 2 * j + 2 ≤ 2 * j₀ + 1 by omega)
        have h1 : 1 / (2 * j₀ + 1 : ℝ) ≤ 1 / (2 * j + 2 : ℝ) :=
          one_div_le_one_div_of_le (by positivity) hle
        have h2 : 1 / (2 * j + 2 : ℝ) < 1 / (2 * j + 1 : ℝ) :=
          one_div_lt_one_div_of_lt (by positivity) (by linarith)
        rw [if_pos (by linarith), if_pos (by linarith), add_neg_cancel]
      · have hle : (2 * j₀ + 2 : ℝ) ≤ 2 * j + 1 := by
          exact_mod_cast (show 2 * j₀ + 2 ≤ 2 * j + 1 by omega)
        have h1 : 1 / (2 * j + 1 : ℝ) ≤ 1 / (2 * j₀ + 2 : ℝ) :=
          one_div_le_one_div_of_le (by positivity) hle
        have h2 : 1 / (2 * j + 2 : ℝ) < 1 / (2 * j + 1 : ℝ) :=
          one_div_lt_one_div_of_lt (by positivity) (by linarith)
        rw [if_neg (by linarith), if_neg (by linarith), add_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr hj0_lt) hnot
  · push Not at hex
    rw [fnF_eq_zero_of_not_mem (fun j ⟨h1, h2⟩ => not_le.mpr h2 (hex j h1)), neg_zero]
    apply Finset.sum_eq_zero
    intro j _
    by_cases h1 : t < 1 / (2 * j + 2 : ℝ)
    · have h2 : 1 / (2 * j + 2 : ℝ) < 1 / (2 * j + 1 : ℝ) :=
        one_div_lt_one_div_of_lt (by positivity) (by linarith)
      rw [if_pos (lt_trans h1 h2), if_pos h1, add_neg_cancel]
    · push Not at h1
      rw [if_neg (not_lt.mpr (hex j h1)), if_neg (not_lt.mpr h1), add_zero]

private lemma tendsto_partialSum (t : ℝ) :
    Tendsto (partialSum seqX seqA t) atTop (𝓝 (fnF t + if 0 < t then Real.log 2 else 0)) := by
  by_cases ht : 0 < t
  · rw [if_pos ht]
    obtain ⟨M₀, hM₀_gt⟩ := exists_nat_gt (1 / t)
    have hM₀ : 1 / (2 * M₀ + 1 : ℝ) < t := by
      have : 1 / t < 2 * (M₀ : ℝ) + 1 := by linarith
      exact (div_lt_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact (div_lt_iff₀ ht).mp this)
    have hev : ∀ᶠ N in atTop,
        partialSum seqX seqA t N =
          (∑ k ∈ Finset.range N, seqA k) -
          ∑ k ∈ (Finset.range (3 * M₀)).filter (fun k => t < seqX k), seqA k := by
      filter_upwards [eventually_ge_atTop (3 * M₀)] with N hN
      unfold partialSum
      have hterm : ∀ k, seqA k * heaviside (t - seqX k) =
          seqA k - if t < seqX k then seqA k else 0 := by
        intro k
        unfold heaviside
        by_cases h : t < seqX k
        · rw [if_neg (by linarith), if_pos h]; ring
        · rw [if_pos (by linarith), if_neg h]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_filter]
      congr 1
      symm
      apply Finset.sum_subset
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
        exact ⟨lt_of_lt_of_le hk.1 hN, hk.2⟩
      · intro k hk hk_not
        simp only [Finset.mem_filter, Finset.mem_range] at hk hk_not
        have hk_ge : 3 * M₀ ≤ k := by
          by_contra hlt
          exact hk_not ⟨by omega, hk.2⟩
        have hkm : M₀ ≤ k / 3 := by omega
        have hxk : seqX k ≤ 1 / (2 * M₀ + 1 : ℝ) := by
          rw [seqX_eq_inv_denom]
          apply one_div_le_one_div_of_le (by positivity)
          have hden : 2 * M₀ + 1 ≤ denomX k := by
            unfold denomX
            split <;> omega
          exact_mod_cast hden
        linarith [hk.2]
    rw [tendsto_congr' hev, tail_sum_eq_neg_fnF hM₀]
    simpa [sub_neg_eq_add, add_comm] using tendsto_sum_seqA.add (tendsto_const_nhds (x := fnF t))
  · rw [if_neg ht, add_zero, fnF_eq_zero_of_le_zero (not_lt.mp ht)]
    have hzero : partialSum seqX seqA t = fun _ => 0 := by
      ext N
      unfold partialSum heaviside
      apply Finset.sum_eq_zero
      intro k _
      have : t - seqX k < 0 := by linarith [seqX_pos k, not_lt.mp ht]
      rw [if_neg (not_le.mpr this), mul_zero]
    rw [hzero]
    exact tendsto_const_nhds

end OMA.S_mo_392447

theorem OMA.solution : type_of% @OMA.S_mo_392447.main := by
  refine ⟨OMA.S_mo_392447.seqX, OMA.S_mo_392447.seqA, OMA.S_mo_392447.fnF,
    OMA.S_mo_392447.seqX_injective, ?_, OMA.S_mo_392447.continuousAt_fnF_of_not_mem,
    OMA.S_mo_392447.tendsto_partialSum⟩
  intro k
  exact ⟨OMA.S_mo_392447.seqX_pos k, OMA.S_mo_392447.seqA_ne_zero k, OMA.S_mo_392447.seq_hasJump k⟩
