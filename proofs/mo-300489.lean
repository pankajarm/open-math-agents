import OMAStatements.S_mo_300489
import Mathlib

namespace OMA_H_S

variable {p : ℕ} [Fact p.Prime]

noncomputable def dg (x : ℤ_[p]) (i : ℕ) : ℕ := (x.appr (i+1) - x.appr i) / p ^ i

lemma dg_spec (x : ℤ_[p]) (i : ℕ) : x.appr (i+1) = x.appr i + p ^ i * dg x i := by
  have h := PadicInt.dvd_appr_sub_appr x i (i+1) (Nat.le_succ i)
  have m : x.appr i ≤ x.appr (i+1) := x.appr_mono (Nat.le_succ i)
  unfold dg
  rw [Nat.mul_div_cancel' h]; omega

lemma dg_lt (x : ℤ_[p]) (i : ℕ) : dg x i < p := by
  have h1 := PadicInt.appr_lt x (i+1)
  rw [dg_spec, pow_succ] at h1
  exact Nat.lt_of_mul_lt_mul_left (a := p ^ i) (by omega)

lemma appr_eq (x y : ℤ_[p]) (n : ℕ) (h : ∀ i < n, dg x i = dg y i) : x.appr n = y.appr n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [dg_spec x, dg_spec y, ih (fun i hi => h i (by omega)), h n (by omega)]

lemma dist_eq (x y : ℤ_[p]) (n : ℕ) (h : ∀ i < n, dg x i = dg y i) (hn : dg x n ≠ dg y n) :
    ‖x - y‖ = ((p:ℝ)⁻¹) ^ n ∧ ‖(((dg x n : ℤ) - (dg y n : ℤ) : ℤ) : ℤ_[p])‖ = 1 := by
  have hp : p.Prime := Fact.out
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hu : ‖(((dg x n : ℤ) - (dg y n : ℤ) : ℤ) : ℤ_[p])‖ = 1 := by
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.mp fun hlt => ?_)
    rw [PadicInt.norm_int_lt_one_iff_dvd] at hlt
    have h1 := dg_lt x n
    have h2 := dg_lt y n
    have := Int.eq_zero_of_abs_lt_dvd hlt (by rw [abs_lt]; omega)
    omega
  refine ⟨?_, hu⟩
  have e := appr_eq x y n h
  set d : ℤ_[p] := (((dg x n : ℤ) - (dg y n : ℤ) : ℤ) : ℤ_[p]) with hd
  have hdec : x - y = (p:ℤ_[p]) ^ n * d +
      ((x - (x.appr (n+1) : ℤ_[p])) - (y - (y.appr (n+1) : ℤ_[p]))) := by
    rw [hd, dg_spec x, dg_spec y, e]; push_cast; ring
  have h1 : ‖(p:ℤ_[p]) ^ n * d‖ = ((p:ℝ)⁻¹) ^ n := by
    rw [norm_mul, hu, mul_one, norm_pow, PadicInt.norm_p]
  have h2 : ‖(x - (x.appr (n+1) : ℤ_[p])) - (y - (y.appr (n+1) : ℤ_[p]))‖ ≤ ((p:ℝ)⁻¹) ^ (n+1) := by
    have := (PadicInt.norm_le_pow_iff_mem_span_pow _ (n+1)).mpr
      (Ideal.sub_mem _ (PadicInt.appr_spec (n+1) x) (PadicInt.appr_spec (n+1) y))
    rwa [zpow_neg, zpow_natCast, ← inv_pow] at this
  have h3 : ((p:ℝ)⁻¹) ^ (n+1) < ((p:ℝ)⁻¹) ^ n :=
    pow_lt_pow_right_of_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hp1) (Nat.lt_succ_self n)
  have h4 := h2.trans_lt h3
  rw [← h1] at h4
  rw [hdec, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h4.ne', max_eq_left h4.le, h1]

noncomputable def tm (x : ℤ_[p]) (i : ℕ) : ℚ_[p] := (dg x i : ℚ_[p]) * (p:ℚ_[p]) ^ (2*i)

lemma nat_le (k : ℕ) : ‖(k : ℚ_[p])‖ ≤ 1 := by
  exact_mod_cast Padic.norm_int_le_one (p := p) k

lemma summ (x : ℤ_[p]) : Summable (tm x) := by
  have hp : p.Prime := Fact.out
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hr : ((p:ℝ)⁻¹)^2 < 1 := pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hp1) two_ne_zero
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (by positivity) hr) (fun i => ?_)
  unfold tm
  rw [norm_mul, norm_pow, Padic.norm_p, pow_mul]
  exact mul_le_of_le_one_left (by positivity) (nat_le _)

lemma main_est (x y : ℤ_[p]) : ‖(∑' i, tm x i) - ∑' i, tm y i‖ = ‖x - y‖ ^ 2 := by
  classical
  have hp : p.Prime := Fact.out
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  by_cases hxy : x = y
  · simp [hxy]
  have hex : ∃ n, dg x n ≠ dg y n := by
    by_contra hc
    push Not at hc
    apply hxy
    have : ∀ n : ℕ, ‖x - y‖ ≤ ((p:ℝ)⁻¹) ^ n := by
      intro n
      have e := appr_eq x y n (fun i _ => hc i)
      have := (PadicInt.norm_le_pow_iff_mem_span_pow _ n).mpr
        (Ideal.sub_mem _ (PadicInt.appr_spec n x) (PadicInt.appr_spec n y))
      rw [e, sub_sub_sub_cancel_right, zpow_neg, zpow_natCast, ← inv_pow] at this
      exact this
    have l := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (p:ℝ)⁻¹) (by positivity)
      (inv_lt_one_of_one_lt₀ hp1)
    have := ge_of_tendsto' l this
    exact sub_eq_zero.mp (norm_le_zero_iff.mp this)
  set n := Nat.find hex with hndef
  have hn : dg x n ≠ dg y n := Nat.find_spec hex
  have hlt : ∀ i < n, dg x i = dg y i := fun i hi => not_not.mp (Nat.find_min hex hi)
  obtain ⟨h1, h2⟩ := dist_eq x y n hlt hn
  have hs := (summ x).sub (summ y)
  rw [← (summ x).tsum_sub (summ y), ← hs.sum_add_tsum_nat_add (n+1), Finset.sum_range_succ,
    Finset.sum_eq_zero (fun i hi => by
      unfold tm; rw [hlt i (Finset.mem_range.mp hi), sub_self]), zero_add]
  have t1 : ‖tm x n - tm y n‖ = ((p:ℝ)⁻¹) ^ (2*n) := by
    have : tm x n - tm y n = (((((dg x n : ℤ) - (dg y n : ℤ) : ℤ) : ℤ_[p])) : ℚ_[p])
        * (p:ℚ_[p]) ^ (2*n) := by
      unfold tm; push_cast; ring
    rw [this, norm_mul, ← PadicInt.norm_def, h2, one_mul, norm_pow, Padic.norm_p]
  have t2 : ‖∑' i, (tm x (i+(n+1)) - tm y (i+(n+1)))‖ ≤ ((p:ℝ)⁻¹) ^ (2*(n+1)) := by
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) (fun i => ?_)
    unfold tm
    rw [← sub_mul, norm_mul, norm_pow, Padic.norm_p]
    have a : ‖(dg x (i+(n+1)) : ℚ_[p]) - (dg y (i+(n+1)) : ℚ_[p])‖ ≤ 1 := by
      have := Padic.norm_int_le_one (p := p)
        ((dg x (i+(n+1)) : ℤ) - (dg y (i+(n+1)) : ℤ))
      push_cast at this
      exact this
    refine (mul_le_of_le_one_left (by positivity) a).trans ?_
    exact pow_le_pow_of_le_one (by positivity) (inv_lt_one_of_one_lt₀ hp1).le (by omega)
  have t3 : ((p:ℝ)⁻¹) ^ (2*(n+1)) < ((p:ℝ)⁻¹) ^ (2*n) :=
    pow_lt_pow_right_of_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hp1) (by omega)
  have t4 := t2.trans_lt t3
  rw [← t1] at t4
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm t4.ne', max_eq_left t4.le, t1, h1,
    ← pow_mul, mul_comm]

end OMA_H_S

open Topology in
theorem OMA.solution : type_of% @OMA.S_mo_300489.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ _
    classical
    obtain ⟨c, hc0, hc1⟩ := NormedField.exists_norm_lt_one K
    let f : ℕ → K → K := fun n x => if ‖x‖ = ‖c‖ ^ n then 1 else 0
    refine ⟨f, ?_, ?_⟩
    · intro n x
      have hev : f n =ᶠ[𝓝 x] fun _ => f n x := by
        by_cases hx : x = 0
        · subst hx
          filter_upwards [Metric.ball_mem_nhds (0:K) (pow_pos hc0 n)] with y hy
          rw [mem_ball_zero_iff] at hy
          simp only [f, norm_zero]
          rw [if_neg hy.ne, if_neg (pow_pos hc0 n).ne]
        · filter_upwards [Metric.ball_mem_nhds x (norm_pos_iff.mpr hx)] with y hy
          rw [Metric.mem_ball, dist_eq_norm] at hy
          have : ‖y‖ = ‖x‖ := by
            have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hy.ne
            rwa [sub_add_cancel, max_eq_right hy.le] at this
          simp only [f, this]
      exact (hasStrictDerivAt_const x (f n x)).congr_of_eventuallyEq hev.symm
    · rw [linearIndependent_iff']
      intro s g hg i hi
      have := congrFun hg (c ^ i)
      rw [Finset.sum_apply, Finset.sum_eq_single i] at this
      · simpa [f, norm_pow] using this
      · intro j _ hj
        have : ‖c‖ ^ i ≠ ‖c‖ ^ j := fun h =>
          hj ((pow_right_strictAnti₀ hc0 hc1).injective h).symm
        simp [f, norm_pow, this]
      · exact fun h => absurd hi h
  · intro K _ f hf x y
    exact is_const_of_deriv_eq_zero (fun x => (hf x).differentiableAt) (fun x => (hf x).deriv) x y
  · intro p _
    let F : ℚ_[p] → ℚ_[p] := fun x => if h : ‖x‖ ≤ 1 then ∑' i, OMA_H_S.tm ⟨x, h⟩ i else 0
    have est : ∀ x y : ℚ_[p], ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖F x - F y‖ = ‖x - y‖ ^ 2 := by
      intro x y hx hy
      simp only [F, dif_pos hx, dif_pos hy]
      exact OMA_H_S.main_est ⟨x, hx⟩ ⟨y, hy⟩
    refine ⟨F, ?_, ?_, est⟩
    · intro x
      have near : ∀ᶠ y in 𝓝 x, ‖y - x‖ < 1 := by
        filter_upwards [Metric.ball_mem_nhds x one_pos] with y hy
        rwa [Metric.mem_ball, dist_eq_norm] at hy
      by_cases hx : ‖x‖ ≤ 1
      · have hb : ∀ᶠ y in 𝓝 x, ‖y‖ ≤ 1 := by
          filter_upwards [near] with y hy
          have := IsUltrametricDist.norm_add_le_max (y - x) x
          rw [sub_add_cancel] at this
          exact this.trans (max_le hy.le hx)
        rw [hasStrictDerivAt_iff_hasStrictFDerivAt]
        refine .of_isLittleO ?_
        simp only [ContinuousLinearMap.toSpanSingleton_zero, ContinuousLinearMap.zero_apply, sub_zero]
        rw [Asymptotics.isLittleO_iff]
        intro c hc
        have hd : ∀ᶠ q in 𝓝 (x, x), ‖q.1 - q.2‖ < c := by
          have : Filter.Tendsto (fun q : ℚ_[p] × ℚ_[p] => ‖q.1 - q.2‖) (𝓝 (x,x)) (𝓝 0) := by
            have h : Continuous (fun q : ℚ_[p] × ℚ_[p] => ‖q.1 - q.2‖) := by fun_prop
            simpa using h.tendsto (x,x)
          exact this.eventually_lt_const hc
        rw [nhds_prod_eq] at hd ⊢
        filter_upwards [hd, hb.prod_mk hb] with q h1 h2
        rw [est _ _ h2.1 h2.2, sq]
        exact mul_le_mul_of_nonneg_right h1.le (norm_nonneg _)
      · have hev : F =ᶠ[𝓝 x] fun _ => 0 := by
          filter_upwards [near] with y hy
          have : ¬ ‖y‖ ≤ 1 := by
            intro h
            apply hx
            have := IsUltrametricDist.norm_add_le_max (x - y) y
            rw [sub_add_cancel, norm_sub_rev] at this
            exact this.trans (max_le hy.le h)
          simp only [F, dif_neg this]
        exact (hasStrictDerivAt_const x (0:ℚ_[p])).congr_of_eventuallyEq hev.symm
    · intro x hx y hy h
      have := est x y hx hy
      rw [h, sub_self, norm_zero] at this
      exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this.symm))
