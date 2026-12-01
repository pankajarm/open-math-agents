import OMAStatements.S_mo_407034
import Mathlib
namespace W196T

open MeasureTheory

noncomputable abbrev L2R := Lp ℝ 2 (volume : Measure ℝ)

lemma vol_ne (m : ℤ) : (volume : Measure ℝ) (Set.Ioc (m : ℝ) (m + 1)) ≠ ⊤ := by
  simp [Real.volume_Ioc]

noncomputable def phi (m : ℤ) : L2R :=
  indicatorConstLp 2 (measurableSet_Ioc : MeasurableSet (Set.Ioc (m : ℝ) (m + 1))) (vol_ne m) (1 : ℝ)

lemma inner_phi (m : ℤ) (h : L2R) :
    inner ℝ (phi m) h = ∫ x in Set.Ioc (m : ℝ) (m + 1), h x :=
  L2.inner_indicatorConstLp_one _ _ h

lemma orth : Orthonormal ℝ phi := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  unfold phi
  rw [L2.inner_indicatorConstLp_indicatorConstLp _ _ (vol_ne i) (vol_ne j)]
  simp only [inner_self_eq_norm_sq_to_K, norm_one]
  rw [Set.Ioc_inter_Ioc, Real.volume_real_Ioc]
  split_ifs with hij
  · subst hij; simp
  · have : ((max (i : ℝ) j) ≥ min ((i : ℝ) + 1) (j + 1)) := by
      rcases lt_or_gt_of_ne hij with h | h
      · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
        simp only [ge_iff_le, min_le_iff, le_max_iff]; right; left; linarith [le_max_right (i:ℝ) j]
      · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
        simp only [ge_iff_le, min_le_iff, le_max_iff]; left; right; linarith [le_max_left (i:ℝ) j]
    simp [max_eq_right (by linarith : min ((i : ℝ) + 1) (j + 1) - max (i : ℝ) j ≤ 0)]

lemma translate_inner (n m : ℤ) (h : L2R) :
    inner ℝ (phi m) (OMA.S_mo_407034.translateLp n h) = inner ℝ (phi (m - n)) h := by
  rw [inner_phi, inner_phi]
  have h1 : ∫ x in Set.Ioc (m : ℝ) (m + 1), (OMA.S_mo_407034.translateLp n h) x =
      ∫ x in Set.Ioc (m : ℝ) (m + 1), h (x - n) :=
    integral_congr_ae (ae_restrict_of_ae (MemLp.coeFn_toLp _))
  rw [h1, ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_comp_sub_right,
    ← intervalIntegral.integral_of_le (by push_cast; linarith)]
  push_cast
  ring_nf

noncomputable def c (k : ℤ) : ℝ := if 0 ≤ k then (((k : ℝ) + 1) ^ (3 / 4 : ℝ))⁻¹ else 0

lemma c_nonneg (k : ℤ) : 0 ≤ c k := by
  unfold c; split_ifs with h
  · have : (0 : ℝ) ≤ k := by exact_mod_cast h
    positivity
  · rfl

lemma c_anti (i j : ℤ) (hi : 0 ≤ i) (hij : i ≤ j) : c j ≤ c i := by
  unfold c
  rw [if_pos hi, if_pos (le_trans hi hij)]
  have : (0 : ℝ) ≤ i := by exact_mod_cast hi
  have : (i : ℝ) ≤ j := by exact_mod_cast hij
  apply inv_anti₀ (by positivity)
  exact Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)

lemma c_sq_nat (k : ℕ) : c k ^ 2 = (((k : ℝ) + 1) ^ (3 / 2 : ℝ))⁻¹ := by
  unfold c
  rw [if_pos (by positivity)]
  push_cast
  rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

lemma c_summable : Summable (fun n : ℤ => c n ^ 2) := by
  have hnat : Summable (fun n : ℕ => c n ^ 2) := by
    have h1 : Summable (fun n : ℕ => (((n : ℝ)) ^ (3 / 2 : ℝ))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by norm_num)
    have h2 : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
      (summable_nat_add_iff 1).mpr h1
    refine h2.congr (fun n => ?_)
    rw [c_sq_nat]
    push_cast
    rfl
  have hneg : Summable (fun n : ℕ => c (-(n : ℤ)) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_) hnat
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp only [Nat.cast_zero, neg_zero, le_refl]
    · have : c (-(n : ℤ)) = 0 := by
        unfold c
        rw [if_neg (by omega)]
      rw [this]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact sq_nonneg _
  exact Summable.of_nat_of_neg hnat hneg

lemma f_summable : Summable (fun k : ℤ => c k • phi k) := by
  have := (orth.orthogonalFamily).summable_iff_norm_sq_summable (fun k : ℤ => c k)
  simp only [LinearIsometry.toSpanSingleton_apply, Real.norm_eq_abs, sq_abs] at this
  exact this.mpr c_summable

noncomputable def f0 : L2R := ∑' k : ℤ, c k • phi k

lemma inner_f0 (j : ℤ) : inner ℝ (phi j) f0 = c j := by
  classical
  unfold f0
  rw [← innerSL_apply_apply (𝕜 := ℝ), ContinuousLinearMap.map_tsum _ f_summable]
  simp only [innerSL_apply_apply, inner_smul_right, orthonormal_iff_ite.mp orth, mul_ite, mul_one,
    mul_zero]
  simp_rw [eq_comm (a := j)]
  rw [tsum_ite_eq]

end W196T

open W196T in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_407034.main) := by
  intro H
  obtain ⟨g, hg⟩ := H f0 c c_summable
  have hlow : ∀ m : ℕ, ((m : ℝ) + 1) * c m ^ 2 ≤ inner ℝ (phi m) g := by
    intro m
    have ht := ((innerSL ℝ (phi m)).continuous.tendsto g).comp hg
    refine ge_of_tendsto ht ?_
    rw [Filter.eventually_atTop]
    refine ⟨m, fun N hN => ?_⟩
    simp only [Function.comp_apply, innerSL_apply_apply, inner_sum, inner_smul_right,
      translate_inner, inner_f0]
    calc ((m : ℝ) + 1) * c m ^ 2 = ∑ n ∈ Finset.Icc (0 : ℤ) m, c m * c m := by
          rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
          simp only [sub_zero]
          rw [show ((m : ℤ) + 1).toNat = m + 1 by omega]
          push_cast; ring
      _ ≤ ∑ n ∈ Finset.Icc (0 : ℤ) m, c n * c (m - n) := by
          apply Finset.sum_le_sum
          intro n hn
          simp only [Finset.mem_Icc] at hn
          exact mul_le_mul (c_anti _ _ hn.1 hn.2) (c_anti _ _ (by omega) (by omega))
            (c_nonneg _) (c_nonneg _)
      _ ≤ ∑ n ∈ Finset.Icc (-(N : ℤ)) N, c n * c (m - n) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
          · intro n _ _; exact mul_nonneg (c_nonneg _) (c_nonneg _)
  have hsq : ∀ m : ℕ, 1 / ((m : ℝ) + 1) ≤ ‖inner ℝ (phi m) g‖ ^ 2 := by
    intro m
    have h1 := hlow m
    have h0 : 0 ≤ ((m : ℝ) + 1) * c m ^ 2 := by have := c_nonneg m; positivity
    have h2 : (((m : ℝ) + 1) * c m ^ 2) ^ 2 = 1 / ((m : ℝ) + 1) := by
      rw [c_sq_nat]
      have hp : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have : ((((m : ℝ) + 1) ^ (3 / 2 : ℝ))) ^ 2 = ((m : ℝ) + 1) ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp.le]; norm_num
      rw [mul_pow, inv_pow, this]
      field_simp
    rw [← h2, Real.norm_eq_abs, sq_abs]
    exact pow_le_pow_left₀ h0 h1 2
  have horth : Orthonormal ℝ (fun m : ℕ => phi m) := orth.comp _ Nat.cast_injective
  have hb : ∀ M : ℕ, ∑ m ∈ Finset.range M, 1 / ((m : ℝ) + 1) ≤ ‖g‖ ^ 2 := by
    intro M
    exact (Finset.sum_le_sum (fun m _ => hsq m)).trans (horth.sum_inner_products_le g)
  have := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_gt_atTop (‖g‖ ^ 2)).exists
  obtain ⟨M, hM⟩ := this
  linarith [hb M]

