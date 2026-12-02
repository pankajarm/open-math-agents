import OMAStatements.S_mo_89446
import Mathlib

namespace OMA.P89446

open Real Finset

noncomputable def G (τ : ℝ) : ℝ := if τ ≤ 1 then 4 - 2 * τ else 2 / τ

theorem G_le (τ : ℝ) (hτ : 0 < τ) : G τ ≤ 4 := by
  unfold G
  split_ifs with h
  · linarith
  · rw [div_le_iff₀ hτ]; push Not at h; linarith

theorem sum_min_le (K : ℕ) : ∀ τ : ℝ, 0 < τ →
    ∑ k ∈ range K, min ((2:ℝ) ^ k * τ) (((2:ℝ) ^ k)⁻¹ / τ) ≤ G τ := by
  induction K with
  | zero =>
    intro τ hτ
    simp only [range_zero, sum_empty]
    unfold G
    split_ifs with h
    · linarith
    · positivity
  | succ K ih =>
    intro τ hτ
    rw [sum_range_succ']
    have hshift : ∀ k ∈ range K, min ((2:ℝ) ^ (k + 1) * τ) (((2:ℝ) ^ (k + 1))⁻¹ / τ) =
        min ((2:ℝ) ^ k * (2 * τ)) (((2:ℝ) ^ k)⁻¹ / (2 * τ)) := by
      intro k _
      congr 1
      · rw [pow_succ]; ring
      · rw [pow_succ]
        field_simp
    rw [sum_congr rfl hshift]
    have h1 := ih (2 * τ) (by linarith)
    simp only [pow_zero, one_mul, inv_one]
    unfold G at h1 ⊢
    split_ifs at h1 ⊢ with ha hb hb
    · have := min_le_left τ (1 / τ)
      linarith
    · have := min_le_left τ (1 / τ)
      have e : 2 / (2 * τ) = 1 / τ := by field_simp
      rw [e] at h1
      have hk : τ + 1 / τ ≤ 4 - 2 * τ := by
        rw [← sub_nonneg]
        have : 4 - 2 * τ - (τ + 1 / τ) = (3 * τ - 1) * (1 - τ) / τ := by
          field_simp; ring
        rw [this]
        apply div_nonneg _ hτ.le
        apply mul_nonneg <;> linarith
      linarith
    · linarith
    · have := min_le_right τ (1 / τ)
      have e : 2 / (2 * τ) = 1 / τ := by field_simp
      rw [e] at h1
      have e2 : 2 / τ = 1 / τ + 1 / τ := by ring
      rw [e2]
      linarith

theorem geo (K : ℕ) (h : ℝ) (hh : 0 ≤ h) :
    ∑ k ∈ range K, ((2:ℝ) ^ k)⁻¹ * min 2 (2 * π * 4 ^ k * h) ≤ 8 * √(π * h) := by
  rcases hh.lt_or_eq with hpos | hzero
  · set τ := √(π * h) with hτdef
    have hτ : 0 < τ := Real.sqrt_pos.mpr (by positivity)
    have hτ2 : τ ^ 2 = π * h := Real.sq_sqrt (by positivity)
    have hterm : ∀ k ∈ range K, ((2:ℝ) ^ k)⁻¹ * min 2 (2 * π * 4 ^ k * h) =
        2 * τ * min ((2:ℝ) ^ k * τ) (((2:ℝ) ^ k)⁻¹ / τ) := by
      intro k _
      have h2k : (0:ℝ) < 2 ^ k := by positivity
      rw [mul_min_of_nonneg _ _ (by positivity), mul_min_of_nonneg _ _ (by positivity)]
      have e4 : (4:ℝ) ^ k = 2 ^ k * 2 ^ k := by
        rw [← mul_pow]; norm_num
      rw [min_comm]
      congr 1
      · rw [e4]
        field_simp
        rw [← hτ2]
      · field_simp
    rw [sum_congr rfl hterm, ← mul_sum]
    have := sum_min_le K τ hτ
    have := G_le τ hτ
    nlinarith
  · subst hzero
    simp

theorem telesc : ∀ (n : ℕ) (t : Fin (n + 1) → ℝ),
    ∑ i : Fin n, (t i.succ - t i.castSucc) = t (Fin.last n) - t 0 := by
  intro n
  induction n with
  | zero => intro t; simp
  | succ n ih =>
    intro t
    rw [Fin.sum_univ_castSucc]
    have := ih (fun i => t i.castSucc)
    simp only [Fin.succ_castSucc, Fin.succ_last]
    rw [this]
    simp

noncomputable def ω (k : ℕ) : ℝ := 2 * π * 4 ^ k

noncomputable def amp (n k : ℕ) : ℝ := ((2:ℝ) ^ k)⁻¹ / (n + 1)

noncomputable def X (n : ℕ) (t : ℝ) : ℝ := ∑ k ∈ range ((n + 1) ^ 2), amp n k * cos (ω k * t)

noncomputable def Y (n : ℕ) (t : ℝ) : ℝ := ∑ k ∈ range ((n + 1) ^ 2), amp n k * sin (ω k * t)

noncomputable def curve (n : ℕ) (t : ℝ) : ℂ := (X n t : ℂ) + (Y n t : ℂ) * Complex.I

theorem curve_re (n : ℕ) (t : ℝ) : (curve n t).re = X n t := by simp [curve]

theorem curve_im (n : ℕ) (t : ℝ) : (curve n t).im = Y n t := by simp [curve]

theorem X_contDiff (n : ℕ) : ContDiff ℝ ⊤ (X n) := by
  unfold X
  apply ContDiff.sum
  intro k _
  exact contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))

theorem Y_contDiff (n : ℕ) : ContDiff ℝ ⊤ (Y n) := by
  unfold Y
  apply ContDiff.sum
  intro k _
  exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))

theorem curve_contDiff (n : ℕ) : ContDiff ℝ ⊤ (curve n) := by
  unfold curve
  have h1 : ContDiff ℝ ⊤ (fun t => (X n t : ℂ)) := Complex.ofRealCLM.contDiff.comp (X_contDiff n)
  have h2 : ContDiff ℝ ⊤ (fun t => (Y n t : ℂ)) := Complex.ofRealCLM.contDiff.comp (Y_contDiff n)
  exact h1.add (h2.mul contDiff_const)

theorem X_deriv (n : ℕ) (t : ℝ) :
    deriv (X n) t = ∑ k ∈ range ((n + 1) ^ 2), -(amp n k * ω k * sin (ω k * t)) := by
  apply HasDerivAt.deriv
  unfold X
  apply HasDerivAt.fun_sum
  intro k _
  have := (((hasDerivAt_id t).const_mul (ω k)).cos).const_mul (amp n k)
  refine this.congr_deriv ?_
  simp only [id, mul_one]
  ring

theorem Y_deriv (n : ℕ) (t : ℝ) :
    deriv (Y n) t = ∑ k ∈ range ((n + 1) ^ 2), amp n k * ω k * cos (ω k * t) := by
  apply HasDerivAt.deriv
  unfold Y
  apply HasDerivAt.fun_sum
  intro k _
  have := (((hasDerivAt_id t).const_mul (ω k)).sin).const_mul (amp n k)
  refine this.congr_deriv ?_
  simp only [id, mul_one]
  ring

theorem intcos (k l : ℕ) :
    ∫ t in (0:ℝ)..1, cos ((ω l - ω k) * t) = if l = k then 1 else 0 := by
  split_ifs with h
  · subst h; simp
  · have hne : ω l - ω k ≠ 0 := by
      unfold ω
      intro h0
      have : (4:ℝ) ^ l = 4 ^ k := by
        have hpi := Real.pi_pos
        nlinarith [h0]
      have : (4:ℕ) ^ l = 4 ^ k := by exact_mod_cast this
      exact h (Nat.pow_right_injective (le_refl 2) (by simpa using this))
    rw [intervalIntegral.integral_comp_mul_left (fun x => cos x) hne, integral_cos]
    have hs : sin ((ω l - ω k) * 1) = 0 := by
      have : (ω l - ω k) * 1 = ((2 * ((4:ℤ) ^ l - 4 ^ k) : ℤ) : ℝ) * π := by
        unfold ω; push_cast; ring
      rw [this, Real.sin_int_mul_pi]
    rw [mul_one] at hs
    simp [hs]

theorem area_eq (n : ℕ) : OMA.S_mo_89446.enclosedArea (curve n) = π := by
  unfold OMA.S_mo_89446.enclosedArea
  have hre : (fun s => (curve n s).re) = X n := funext (curve_re n)
  have him : (fun s => (curve n s).im) = Y n := funext (curve_im n)
  rw [hre, him]
  set S := range ((n + 1) ^ 2) with hS
  have hint : ∀ t, (curve n t).re * deriv (Y n) t - (curve n t).im * deriv (X n) t =
      ∑ k ∈ S, ∑ l ∈ S, amp n k * amp n l * ω l * cos ((ω l - ω k) * t) := by
    intro t
    rw [curve_re, curve_im, X_deriv, Y_deriv]
    unfold X Y
    rw [← hS, sum_mul_sum, sum_mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro l _
    rw [sub_mul, Real.cos_sub]
    ring
  simp_rw [hint]
  rw [intervalIntegral.integral_finsetSum]
  · have hin : ∀ k ∈ S, ∫ t in (0:ℝ)..1, ∑ l ∈ S, amp n k * amp n l * ω l * cos ((ω l - ω k) * t)
        = amp n k * amp n k * ω k := by
      intro k hk
      rw [intervalIntegral.integral_finsetSum]
      · simp_rw [intervalIntegral.integral_const_mul, intcos]
        simp [hk]
      · intro l _
        exact (continuous_const.mul (Real.continuous_cos.comp
          (continuous_const.mul continuous_id))).intervalIntegrable _ _
    rw [sum_congr rfl hin]
    have hc : ∀ k ∈ S, amp n k * amp n k * ω k = 2 * π / ((n:ℝ) + 1) ^ 2 := by
      intro k _
      unfold amp ω
      have e4 : (4:ℝ) ^ k = 2 ^ k * 2 ^ k := by
        rw [← mul_pow]; norm_num
      rw [e4]
      field_simp
    rw [sum_congr rfl hc, sum_const, hS, card_range, nsmul_eq_mul]
    push_cast
    field_simp
  · intro k _
    apply Continuous.intervalIntegrable
    exact continuous_finsetSum _ (fun l _ => continuous_const.mul (Real.continuous_cos.comp
          (continuous_const.mul continuous_id)))

theorem holder (n : ℕ) (s t : ℝ) (hst : s ≤ t) :
    ‖curve n t - curve n s‖ ≤ 16 * √(π * (t - s)) / ((n:ℝ) + 1) := by
  have hn : (0:ℝ) < n + 1 := by positivity
  set h := t - s with hh
  have hh0 : 0 ≤ h := by linarith
  have hcos : ∀ k : ℕ, |cos (ω k * t) - cos (ω k * s)| ≤ min 2 (2 * π * 4 ^ k * h) := by
    intro k
    apply le_min
    · have := abs_sub (cos (ω k * t)) (cos (ω k * s))
      have := abs_cos_le_one (ω k * t)
      have := abs_cos_le_one (ω k * s)
      linarith
    · have := abs_cos_sub_cos_le (ω k * t) (ω k * s)
      have e : |ω k * t - ω k * s| = 2 * π * 4 ^ k * h := by
        rw [← mul_sub, abs_mul, abs_of_nonneg hh0, abs_of_nonneg (by unfold ω; positivity)]
        unfold ω; ring
      linarith
  have hsin : ∀ k : ℕ, |sin (ω k * t) - sin (ω k * s)| ≤ min 2 (2 * π * 4 ^ k * h) := by
    intro k
    apply le_min
    · have := abs_sub (sin (ω k * t)) (sin (ω k * s))
      have := abs_sin_le_one (ω k * t)
      have := abs_sin_le_one (ω k * s)
      linarith
    · have := abs_sin_sub_sin_le (ω k * t) (ω k * s)
      have e : |ω k * t - ω k * s| = 2 * π * 4 ^ k * h := by
        rw [← mul_sub, abs_mul, abs_of_nonneg hh0, abs_of_nonneg (by unfold ω; positivity)]
        unfold ω; ring
      linarith
  have hamp : ∀ k, 0 ≤ amp n k := fun k => by unfold amp; positivity
  have hX : |X n t - X n s| ≤ ∑ k ∈ range ((n + 1) ^ 2), amp n k * min 2 (2 * π * 4 ^ k * h) := by
    unfold X
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg (hamp k)]
    exact mul_le_mul_of_nonneg_left (hcos k) (hamp k)
  have hY : |Y n t - Y n s| ≤ ∑ k ∈ range ((n + 1) ^ 2), amp n k * min 2 (2 * π * 4 ^ k * h) := by
    unfold Y
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg (hamp k)]
    exact mul_le_mul_of_nonneg_left (hsin k) (hamp k)
  have hsum : ∑ k ∈ range ((n + 1) ^ 2), amp n k * min 2 (2 * π * 4 ^ k * h) =
      (∑ k ∈ range ((n + 1) ^ 2), ((2:ℝ) ^ k)⁻¹ * min 2 (2 * π * 4 ^ k * h)) / ((n:ℝ) + 1) := by
    rw [sum_div]
    apply sum_congr rfl
    intro k _
    unfold amp
    ring
  have hg := geo ((n + 1) ^ 2) h hh0
  have hnorm := Complex.norm_le_abs_re_add_abs_im (curve n t - curve n s)
  rw [Complex.sub_re, Complex.sub_im, curve_re, curve_re, curve_im, curve_im] at hnorm
  rw [hsum] at hX hY
  have : (∑ k ∈ range ((n + 1) ^ 2), ((2:ℝ) ^ k)⁻¹ * min 2 (2 * π * 4 ^ k * h)) / ((n:ℝ) + 1)
      ≤ 8 * √(π * h) / ((n:ℝ) + 1) := div_le_div_of_nonneg_right hg hn.le
  have e : 16 * √(π * h) / ((n:ℝ) + 1) = 8 * √(π * h) / ((n:ℝ) + 1) + 8 * √(π * h) / ((n:ℝ) + 1) := by
    ring
  rw [e]
  linarith

theorem pvar_le (n : ℕ) :
    OMA.S_mo_89446.pVariation 2 (curve n) ≤ ENNReal.ofReal (16 * √π / ((n:ℝ) + 1)) := by
  unfold OMA.S_mo_89446.pVariation
  refine iSup_le fun m => iSup_le fun t => iSup_le fun hmono => iSup_le fun h0 => iSup_le fun h1 => ?_
  apply ENNReal.ofReal_le_ofReal
  have hn : (0:ℝ) < n + 1 := by positivity
  have hS : ∑ i : Fin m, ‖curve n (t i.succ) - curve n (t i.castSucc)‖ ^ (2:ℝ) ≤
      (16 * √π / ((n:ℝ) + 1)) ^ 2 := by
    have hterm : ∀ i : Fin m, ‖curve n (t i.succ) - curve n (t i.castSucc)‖ ^ (2:ℝ) ≤
        (16 * √π / ((n:ℝ) + 1)) ^ 2 * (t i.succ - t i.castSucc) := by
      intro i
      have hle : t i.castSucc ≤ t i.succ := hmono (Fin.castSucc_le_succ i)
      have hb := holder n (t i.castSucc) (t i.succ) hle
      rw [Real.rpow_two]
      have hnn := norm_nonneg (curve n (t i.succ) - curve n (t i.castSucc))
      have hsq := pow_le_pow_left₀ hnn hb 2
      refine hsq.trans (le_of_eq ?_)
      rw [div_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by have := Real.pi_pos; nlinarith),
        Real.sq_sqrt Real.pi_pos.le]
      ring
    refine (sum_le_sum fun i _ => hterm i).trans (le_of_eq ?_)
    rw [← mul_sum, telesc, h0, h1]
    ring
  rw [← Real.sqrt_eq_rpow]
  calc √(∑ i : Fin m, ‖curve n (t i.succ) - curve n (t i.castSucc)‖ ^ (2:ℝ))
      ≤ √((16 * √π / ((n:ℝ) + 1)) ^ 2) := Real.sqrt_le_sqrt hS
    _ = 16 * √π / ((n:ℝ) + 1) := Real.sqrt_sq (by positivity)

end OMA.P89446

open OMA.P89446 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_89446.main := by
  refine ⟨curve, ?_, ?_, ?_⟩
  · intro n
    refine ⟨⟨1, ![0, 1], ?_, rfl, rfl, ?_⟩, ?_⟩
    · intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all
    · intro i
      exact (curve_contDiff n).contDiffOn.of_le le_top
    · apply Complex.ext
      · rw [curve_re, curve_re]
        unfold X
        apply Finset.sum_congr rfl
        intro k _
        have : ω k * 1 = ((4 ^ k : ℕ) : ℝ) * (2 * Real.pi) := by unfold ω; push_cast; ring
        rw [this, Real.cos_nat_mul_two_pi]
        simp
      · rw [curve_im, curve_im]
        unfold Y
        apply Finset.sum_congr rfl
        intro k _
        have : ω k * 1 = ((2 * 4 ^ k : ℕ) : ℝ) * Real.pi := by unfold ω; push_cast; ring
        rw [this, Real.sin_nat_mul_pi]
        simp
  · have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (16 * √Real.pi / ((n:ℝ) + 1))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      apply ENNReal.tendsto_ofReal
      have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have h2 := this.const_mul (16 * √Real.pi)
      simp only [mul_zero] at h2
      refine h2.congr (fun n => ?_)
      ring
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => bot_le) (fun n => pvar_le n)
  · refine ⟨Real.pi, Real.pi_pos, Filter.Eventually.of_forall fun n => ?_⟩
    rw [area_eq]
