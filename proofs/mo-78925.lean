import OMAStatements.S_mo_78925

open Real MeasureTheory Filter Set
open scoped Topology Interval

open OMA.S_mo_78925

private noncomputable def gFun (τ : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..π, kernel π τ (π / 2) y

private noncomputable def term (τ : ℝ) (k : ℕ) : ℝ :=
  exp (-(((2 * (k : ℝ) + 1) ^ 2) * τ)) / (2 * (k : ℝ) + 1)

private lemma term_pos {τ : ℝ} (k : ℕ) : 0 < term τ k := by
  unfold term
  positivity

private lemma term_antitone {τ : ℝ} (hτ : 0 < τ) (k : ℕ) : term τ (k + 1) ≤ term τ k := by
  unfold term
  have h1 : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
  have h2 : 2 * (k : ℝ) + 1 ≤ 2 * ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
  have hexp : exp (-(((2 * ((k + 1 : ℕ) : ℝ) + 1) ^ 2) * τ)) ≤
      exp (-(((2 * (k : ℝ) + 1) ^ 2) * τ)) := by
    apply exp_le_exp.mpr
    have hsq : (2 * (k : ℝ) + 1) ^ 2 ≤ (2 * ((k + 1 : ℕ) : ℝ) + 1) ^ 2 := by nlinarith
    nlinarith
  exact div_le_div₀ (exp_nonneg _) hexp h1 h2

private lemma summable_exp_sq {τ : ℝ} (hτ : 0 < τ) :
    Summable (fun n : ℕ => exp (-(((n : ℝ) + 1) ^ 2 * τ))) := by
  have hgeom : Summable (fun n : ℕ => (exp (-τ)) ^ n) :=
    summable_geometric_of_lt_one (exp_nonneg _) (exp_lt_one_iff.mpr (by linarith))
  refine Summable.of_nonneg_of_le (fun _ => exp_nonneg _) (fun n => ?_) hgeom
  rw [← exp_nat_mul]
  apply exp_le_exp.mpr
  have h1 : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
  nlinarith

private lemma summable_term {τ : ℝ} (hτ : 0 < τ) : Summable (term τ) := by
  have hgeom : Summable (fun k : ℕ => (exp (-τ)) ^ k) :=
    summable_geometric_of_lt_one (exp_nonneg _) (exp_lt_one_iff.mpr (by linarith))
  refine Summable.of_nonneg_of_le (fun k => le_of_lt (term_pos k)) (fun k => ?_) hgeom
  unfold term
  rw [← exp_nat_mul]
  have hden : (1 : ℝ) ≤ 2 * (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  calc exp (-(((2 * (k : ℝ) + 1) ^ 2) * τ)) / (2 * (k : ℝ) + 1)
      ≤ exp (-(((2 * (k : ℝ) + 1) ^ 2) * τ)) := div_le_self (exp_nonneg _) hden
    _ ≤ exp ((k : ℝ) * -τ) := by
        apply exp_le_exp.mpr
        have h1 : (k : ℝ) ≤ (2 * (k : ℝ) + 1) ^ 2 := by nlinarith
        nlinarith

private lemma gFun_eq_tsum {τ : ℝ} (hτ : 0 < τ) :
    gFun τ = (4 / π) * ∑' k : ℕ, (-1 : ℝ) ^ k * term τ k := by
  unfold gFun kernel
  simp only [hτ, ↓reduceIte, div_self (ne_of_gt pi_pos), mul_one]
  rw [intervalIntegral.integral_const_mul]
  have hswap : (∫ y in (0 : ℝ)..π,
      ∑' n : ℕ, exp (-(((n : ℝ) + 1) ^ 2) * τ) * sin (((n : ℝ) + 1) * (π / 2)) *
        sin (((n : ℝ) + 1) * y)) =
      ∑' n : ℕ, ∫ y in (0 : ℝ)..π,
        exp (-(((n : ℝ) + 1) ^ 2) * τ) * sin (((n : ℝ) + 1) * (π / 2)) *
          sin (((n : ℝ) + 1) * y) := by
    simp_rw [intervalIntegral.integral_of_le (le_of_lt pi_pos)]
    symm
    refine integral_tsum_of_summable_integral_norm
      (fun n => (Continuous.intervalIntegrable (by fun_prop) 0 π |>
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt pi_pos)).mp)) ?_
    have hbd : ∀ n : ℕ, (∫ y in Ioc (0 : ℝ) π,
        ‖exp (-(((n : ℝ) + 1) ^ 2) * τ) * sin (((n : ℝ) + 1) * (π / 2)) *
          sin (((n : ℝ) + 1) * y)‖) ≤ π * exp (-(((n : ℝ) + 1) ^ 2 * τ)) := by
      intro n
      rw [← intervalIntegral.integral_of_le (le_of_lt pi_pos)]
      calc (∫ y in (0 : ℝ)..π,
            ‖exp (-(((n : ℝ) + 1) ^ 2) * τ) * sin (((n : ℝ) + 1) * (π / 2)) *
              sin (((n : ℝ) + 1) * y)‖)
          ≤ ∫ _ in (0 : ℝ)..π, exp (-(((n : ℝ) + 1) ^ 2 * τ)) := by
            apply intervalIntegral.integral_mono_on (le_of_lt pi_pos)
              (Continuous.intervalIntegrable (by fun_prop) 0 π) intervalIntegrable_const
            intro y _
            rw [norm_mul, norm_mul, Real.norm_of_nonneg (exp_nonneg _)]
            have hs1 : ‖sin (((n : ℝ) + 1) * (π / 2))‖ ≤ 1 := by
              rw [Real.norm_eq_abs]; exact abs_sin_le_one _
            have hs2 : ‖sin (((n : ℝ) + 1) * y)‖ ≤ 1 := by
              rw [Real.norm_eq_abs]; exact abs_sin_le_one _
            rw [neg_mul]
            have hmul : ‖sin (((n : ℝ) + 1) * (π / 2))‖ * ‖sin (((n : ℝ) + 1) * y)‖ ≤ 1 := by
              nlinarith [norm_nonneg (sin (((n : ℝ) + 1) * (π / 2))), norm_nonneg (sin (((n : ℝ) + 1) * y))]
            rw [mul_assoc]
            nlinarith [exp_nonneg (-(((n : ℝ) + 1) ^ 2 * τ))]
        _ = π * exp (-(((n : ℝ) + 1) ^ 2 * τ)) := by
            simp [intervalIntegral.integral_const]
    exact Summable.of_nonneg_of_le
      (fun n => setIntegral_nonneg measurableSet_Ioc (fun _ _ => norm_nonneg _))
      hbd ((summable_exp_sq hτ).mul_left π)
  rw [hswap]
  have hterm_int : ∀ n : ℕ,
      (∫ y in (0 : ℝ)..π,
        exp (-(((n : ℝ) + 1) ^ 2) * τ) * sin (((n : ℝ) + 1) * (π / 2)) *
          sin (((n : ℝ) + 1) * y)) =
      if Even n then 2 * (-1 : ℝ) ^ (n / 2) * term τ (n / 2) else 0 := by
    intro n
    rw [intervalIntegral.integral_const_mul]
    have hsin_int : (∫ y in (0 : ℝ)..π, sin (((n : ℝ) + 1) * y)) =
        (1 - cos (((n : ℝ) + 1) * π)) / ((n : ℝ) + 1) := by
      have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
      have hderiv : ∀ y ∈ uIcc (0 : ℝ) π,
          HasDerivAt (fun t => -cos (((n : ℝ) + 1) * t) / ((n : ℝ) + 1))
            (sin (((n : ℝ) + 1) * y)) y := by
        intro y _
        have h1 : HasDerivAt (fun t => ((n : ℝ) + 1) * t) ((n : ℝ) + 1) y := by
          simpa using (hasDerivAt_id y).const_mul ((n : ℝ) + 1)
        have h2 := (Real.hasDerivAt_cos (((n : ℝ) + 1) * y)).comp y h1
        simpa [hne] using h2.neg.div_const ((n : ℝ) + 1)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) 0 π)]
      simp only [mul_zero, cos_zero]
      ring
    rw [hsin_int]
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hev : Even (k + k) := ⟨k, rfl⟩
      simp only [hev, ↓reduceIte]
      have hdiv : (k + k) / 2 = k := by omega
      rw [hdiv]
      have hcast : ((k + k : ℕ) : ℝ) + 1 = 2 * (k : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have hcos : cos ((2 * (k : ℝ) + 1) * π) = -1 := by
        rw [show (2 * (k : ℝ) + 1) * π = (2 * k + 1 : ℕ) * π by push_cast; ring,
          Real.cos_nat_mul_pi]
        simp [pow_add, pow_mul]
      have hsin : sin ((2 * (k : ℝ) + 1) * (π / 2)) = (-1 : ℝ) ^ k := by
        rw [show (2 * (k : ℝ) + 1) * (π / 2) = (k : ℝ) * π + π / 2 by ring,
          Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]
      rw [hcos, hsin]
      unfold term
      ring
    · have hnot : ¬ Even (2 * k + 1) := by
        rw [Nat.not_even_iff_odd]; exact ⟨k, rfl⟩
      simp only [hnot, ↓reduceIte]
      have hcast : ((2 * k + 1 : ℕ) : ℝ) + 1 = 2 * ((k + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast]
      have hsin : sin (2 * ((k + 1 : ℕ) : ℝ) * (π / 2)) = 0 := by
        rw [show 2 * ((k + 1 : ℕ) : ℝ) * (π / 2) = ((k + 1 : ℕ) : ℝ) * π by ring,
          Real.sin_nat_mul_pi]
      rw [hsin, mul_zero, zero_mul]
  simp_rw [hterm_int]
  have htsum_even : (∑' n : ℕ, if Even n then 2 * (-1 : ℝ) ^ (n / 2) * term τ (n / 2) else 0) =
      ∑' k : ℕ, 2 * (-1 : ℝ) ^ k * term τ k := by
    have hsum_alt : Summable (fun k : ℕ => 2 * (-1 : ℝ) ^ k * term τ k) := by
      refine Summable.of_norm ?_
      have : (fun k : ℕ => ‖2 * (-1 : ℝ) ^ k * term τ k‖) = fun k => 2 * term τ k := by
        ext k
        rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one,
          Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (le_of_lt (term_pos k))]
      rw [this]
      exact (summable_term hτ).mul_left 2
    have hsum_even_fn : Summable (fun k : ℕ => if Even (2 * k) then 2 * (-1 : ℝ) ^ ((2 * k) / 2) * term τ ((2 * k) / 2) else 0) := by
      convert hsum_alt using 1
      ext k
      have hev : Even (2 * k) := ⟨k, by omega⟩
      have hdiv : (2 * k) / 2 = k := by omega
      simp [hev, hdiv]
    have hsum_odd_fn : Summable (fun k : ℕ => if Even (2 * k + 1) then 2 * (-1 : ℝ) ^ ((2 * k + 1) / 2) * term τ ((2 * k + 1) / 2) else 0) := by
      have : (fun k : ℕ => if Even (2 * k + 1) then 2 * (-1 : ℝ) ^ ((2 * k + 1) / 2) * term τ ((2 * k + 1) / 2) else 0) = fun _ => 0 := by
        ext k
        have hnot : ¬ Even (2 * k + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨k, rfl⟩
        simp [hnot]
      rw [this]
      exact summable_zero
    rw [← tsum_even_add_odd (f := fun n : ℕ => if Even n then 2 * (-1 : ℝ) ^ (n / 2) * term τ (n / 2) else 0)
      hsum_even_fn hsum_odd_fn]
    have hodd : (∑' k : ℕ, if Even (2 * k + 1) then 2 * (-1 : ℝ) ^ ((2 * k + 1) / 2) * term τ ((2 * k + 1) / 2) else 0) = 0 := by
      have : (fun k : ℕ => if Even (2 * k + 1) then 2 * (-1 : ℝ) ^ ((2 * k + 1) / 2) * term τ ((2 * k + 1) / 2) else 0) = fun _ => 0 := by
        ext k
        have hnot : ¬ Even (2 * k + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨k, rfl⟩
        simp [hnot]
      rw [this, tsum_zero]
    rw [hodd, add_zero]
    congr 1
    ext k
    have hev : Even (2 * k) := ⟨k, by omega⟩
    have hdiv : (2 * k) / 2 = k := by omega
    simp [hev, hdiv]
  rw [htsum_even]
  have : (fun k : ℕ => 2 * (-1 : ℝ) ^ k * term τ k) = fun k => 2 * ((-1 : ℝ) ^ k * term τ k) := by
    ext k; ring
  rw [this, tsum_mul_left]
  ring

private lemma gFun_bounds {τ : ℝ} (hτ : 0 < τ) :
    (4 / π) * (term τ 0 - term τ 1) ≤ gFun τ ∧ gFun τ ≤ 4 / π := by
  rw [gFun_eq_tsum hτ]
  have hsum : Summable (fun k : ℕ => (-1 : ℝ) ^ k * term τ k) := by
    refine Summable.of_norm ?_
    have : (fun k : ℕ => ‖(-1 : ℝ) ^ k * term τ k‖) = term τ := by
      ext k
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Real.norm_of_nonneg (le_of_lt (term_pos k))]
    rw [this]
    exact summable_term hτ
  have h2 : Function.Injective (fun m : ℕ => 2 * m) := fun a b h => by dsimp at h; omega
  have h21 : Function.Injective (fun m : ℕ => 2 * m + 1) := fun a b h => by dsimp at h; omega
  have hev : Summable (fun m : ℕ => (-1 : ℝ) ^ (2 * m) * term τ (2 * m)) :=
    hsum.comp_injective h2
  have hodd : Summable (fun m : ℕ => (-1 : ℝ) ^ (2 * m + 1) * term τ (2 * m + 1)) :=
    hsum.comp_injective h21
  have hpair : (∑' k : ℕ, (-1 : ℝ) ^ k * term τ k) =
      ∑' m : ℕ, (term τ (2 * m) - term τ (2 * m + 1)) := by
    rw [← tsum_even_add_odd (f := fun k : ℕ => (-1 : ℝ) ^ k * term τ k) hev hodd,
      ← Summable.tsum_add hev hodd]
    congr 1
    ext m
    simp [pow_add, pow_mul, sub_eq_add_neg]
  have hpair_nonneg : ∀ m : ℕ, 0 ≤ term τ (2 * m) - term τ (2 * m + 1) := fun m =>
    sub_nonneg.mpr (term_antitone hτ (2 * m))
  have hsum_pair : Summable (fun m : ℕ => term τ (2 * m) - term τ (2 * m + 1)) := by
    have := hev.add hodd
    convert this using 1
    ext m
    simp [pow_add, pow_mul, sub_eq_add_neg]
  constructor
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [hpair]
    have h0 := Summable.le_tsum hsum_pair 0 (fun m _ => hpair_nonneg m)
    simpa using h0
  · have hupper : (∑' k : ℕ, (-1 : ℝ) ^ k * term τ k) ≤ 1 := by
      rw [Summable.tsum_eq_zero_add hsum]
      have hshift : Summable (fun k : ℕ => (-1 : ℝ) ^ (k + 1) * term τ (k + 1)) :=
        hsum.comp_injective Nat.succ_injective
      have hshift_nonpos : (∑' k : ℕ, (-1 : ℝ) ^ (k + 1) * term τ (k + 1)) ≤ 0 := by
        have hev' : Summable (fun m : ℕ => (-1 : ℝ) ^ (2 * m + 1) * term τ (2 * m + 1)) :=
          hshift.comp_injective h2
        have hodd' : Summable (fun m : ℕ => (-1 : ℝ) ^ (2 * m + 1 + 1) * term τ (2 * m + 1 + 1)) :=
          hshift.comp_injective h21
        rw [← tsum_even_add_odd (f := fun k : ℕ => (-1 : ℝ) ^ (k + 1) * term τ (k + 1)) hev' hodd',
          ← Summable.tsum_add hev' hodd']
        apply tsum_nonpos
        intro m
        have h1 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by simp [pow_add, pow_mul]
        have h2 : (-1 : ℝ) ^ (2 * m + 1 + 1) = 1 := by
          rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega]; simp [pow_mul]
        rw [h1, h2]
        linarith [term_antitone hτ (2 * m + 1)]
      have ht0 : (-1 : ℝ) ^ 0 * term τ 0 ≤ 1 := by
        simp only [pow_zero, one_mul, term, Nat.cast_zero, mul_zero, zero_add, one_pow, one_mul,
          div_one]
        exact exp_le_one_iff.mpr (by linarith)
      linarith
    calc (4 / π) * ∑' k : ℕ, (-1 : ℝ) ^ k * term τ k
        ≤ (4 / π) * 1 := mul_le_mul_of_nonneg_left hupper (by positivity)
      _ = 4 / π := mul_one _

private lemma gFun_lower_on_Ioc {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    (8 / (3 * π)) * exp (-1) ≤ gFun τ := by
  have h1 := (gFun_bounds hτ).1
  have hdiff : (2 / 3 : ℝ) * exp (-1) ≤ term τ 0 - term τ 1 := by
    unfold term
    simp only [Nat.cast_zero, mul_zero, zero_add, one_pow, one_mul, div_one, Nat.cast_one]
    have h9 : exp (-(9 * τ)) ≤ exp (-τ) := exp_le_exp.mpr (by linarith)
    have he1 : exp (-1) ≤ exp (-τ) := exp_le_exp.mpr (by linarith)
    norm_num
    linarith
  calc (8 / (3 * π)) * exp (-1)
      = (4 / π) * ((2 / 3) * exp (-1)) := by ring
    _ ≤ (4 / π) * (term τ 0 - term τ 1) := mul_le_mul_of_nonneg_left hdiff (by positivity)
    _ ≤ gFun τ := h1

private lemma gFun_measurable : Measurable gFun := by
  have h1 : ∀ τ, gFun τ = if 0 < τ then (4 / π) * ∑' k : ℕ, (-1 : ℝ) ^ k * term τ k else 0 := by
    intro τ
    split_ifs with hτ
    · exact gFun_eq_tsum hτ
    · unfold gFun kernel
      simp [hτ]
  rw [funext h1]
  refine Measurable.ite (measurableSet_Ioi) ?_ measurable_const
  refine Measurable.const_mul ?_ _
  refine Measurable.tsum (fun k => ?_)
  unfold term
  fun_prop

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_78925.main) := by
  intro hmain
  obtain ⟨f, hf⟩ := hmain π pi_pos (π / 2) (by positivity) (by linarith [pi_pos])
  have hfg : ∀ t : ℝ, 0 < t → (∫ s in (0 : ℝ)..t, f s * gFun (t - s)) = 1 := by
    intro t ht
    have h1 := hf t ht
    have hrew : (fun s => ∫ y in (0 : ℝ)..π, f s * kernel π (t - s) (π / 2) y) =
        fun s => f s * gFun (t - s) := by
      ext s
      rw [intervalIntegral.integral_const_mul]
      rfl
    rw [hrew] at h1
    exact h1
  -- At t = 1, s ↦ f s * gFun (1 - s) must be IntervalIntegrable on 0..1
  have hint1 : IntervalIntegrable (fun s => f s * gFun (1 - s)) volume 0 1 := by
    by_contra hnot
    have h0 := intervalIntegral.integral_undef hnot
    linarith [hfg 1 one_pos]
  have hint_Ioc : IntegrableOn (fun s => f s * gFun (1 - s)) (Ioc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint1
  -- Deduce IntegrableOn f (Ioc 0 1) volume
  let c : ℝ := (8 / (3 * π)) * exp (-1)
  have hc_pos : 0 < c := by positivity
  have hf_int : IntegrableOn f (Ioc 0 1) volume := by
    have hmeas : AEStronglyMeasurable f (volume.restrict (Ioc 0 1)) := by
      have hg_meas : Measurable (fun s : ℝ => (gFun (1 - s))⁻¹) :=
        (gFun_measurable.comp (measurable_const.sub measurable_id)).inv
      have hprod : AEStronglyMeasurable (fun s => (f s * gFun (1 - s)) * (gFun (1 - s))⁻¹)
          (volume.restrict (Ioc 0 1)) :=
        hint_Ioc.aestronglyMeasurable.mul hg_meas.aestronglyMeasurable
      refine hprod.congr ?_
      have hne1 : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) 1)), s ≠ 1 := by
        rw [ae_restrict_iff' measurableSet_Ioc]
        have hsing : volume ({(1 : ℝ)} : Set ℝ) = 0 := volume_singleton
        filter_upwards [compl_mem_ae_iff.mpr hsing] with s hs _
        exact hs
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hne1] with s hs hs1
      have hpos : 0 < 1 - s := by
        have := hs.2
        have : s < 1 := lt_of_le_of_ne hs.2 hs1
        linarith
      have hle : 1 - s ≤ 1 := by linarith [hs.1]
      have hg_pos : 0 < gFun (1 - s) := lt_of_lt_of_le hc_pos (gFun_lower_on_Ioc hpos hle)
      exact mul_inv_cancel_right₀ (ne_of_gt hg_pos) (f s)
    refine Integrable.mono' (hint_Ioc.norm.const_mul c⁻¹) hmeas ?_
    have hne1 : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) 1)), s ≠ 1 := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      have hsing : volume ({(1 : ℝ)} : Set ℝ) = 0 := volume_singleton
      filter_upwards [compl_mem_ae_iff.mpr hsing] with s hs _
      exact hs
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hne1] with s hs hs1
    have hpos : 0 < 1 - s := by
      have : s < 1 := lt_of_le_of_ne hs.2 hs1
      linarith
    have hle : 1 - s ≤ 1 := by linarith [hs.1]
    have hlow : c ≤ gFun (1 - s) := gFun_lower_on_Ioc hpos hle
    have hg_pos : 0 < gFun (1 - s) := lt_of_lt_of_le hc_pos hlow
    rw [norm_mul, Real.norm_of_nonneg (le_of_lt hg_pos),
      show c⁻¹ * (‖f s‖ * gFun (1 - s)) = ‖f s‖ * (c⁻¹ * gFun (1 - s)) by ring]
    have hge1 : 1 ≤ c⁻¹ * gFun (1 - s) := by
      calc (1 : ℝ) = c⁻¹ * c := (inv_mul_cancel₀ (ne_of_gt hc_pos)).symm
        _ ≤ c⁻¹ * gFun (1 - s) := mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr (le_of_lt hc_pos))
    nlinarith [norm_nonneg (f s)]
  -- Now let t_n = 1 / (n + 1) → 0+ and get 1 ≤ (4 / π) * ∫ s in Ioc 0 t_n, ‖f s‖ → 0
  have hle_n : ∀ n : ℕ, 1 ≤ (4 / π) * ∫ s in Ioc (0 : ℝ) (1 / ((n : ℝ) + 1)), ‖f s‖ := by
    intro n
    let t : ℝ := 1 / ((n : ℝ) + 1)
    have ht_pos : 0 < t := by positivity
    have ht_le : t ≤ 1 := by
      dsimp [t]
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have h1 := hfg t ht_pos
    rw [intervalIntegral.integral_of_le (le_of_lt ht_pos)] at h1
    have hsub : Ioc (0 : ℝ) t ⊆ Ioc 0 1 := Ioc_subset_Ioc_right ht_le
    have hf_t : IntegrableOn f (Ioc 0 t) volume := hf_int.mono_set hsub
    calc (1 : ℝ) = ‖∫ s in Ioc (0 : ℝ) t, f s * gFun (t - s)‖ := by rw [h1]; norm_num
      _ ≤ ∫ s in Ioc (0 : ℝ) t, ‖f s * gFun (t - s)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ s in Ioc (0 : ℝ) t, (4 / π) * ‖f s‖ := by
          apply integral_mono_ae
          · have hint_t : IntervalIntegrable (fun s => f s * gFun (t - s)) volume 0 t := by
              by_contra hnot
              linarith [intervalIntegral.integral_undef hnot, hfg t ht_pos]
            exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt ht_pos)).mp hint_t).norm
          · exact hf_t.norm.const_mul (4 / π)
          · have hnet : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) t)), s ≠ t := by
              rw [ae_restrict_iff' measurableSet_Ioc]
              filter_upwards [compl_mem_ae_iff.mpr (volume_singleton (a := t))] with s hs _
              exact hs
            filter_upwards [ae_restrict_mem measurableSet_Ioc, hnet] with s hs hst
            have hpos : 0 < t - s := by
              have : s < t := lt_of_le_of_ne hs.2 hst
              linarith
            have hup : gFun (t - s) ≤ 4 / π := (gFun_bounds hpos).2
            have hlow : 0 ≤ gFun (t - s) := by
              have := gFun_lower_on_Ioc hpos (by linarith [hs.1, ht_le])
              linarith [hc_pos]
            rw [norm_mul, Real.norm_of_nonneg hlow, mul_comm]
            exact mul_le_mul_of_nonneg_right hup (norm_nonneg _)
      _ = (4 / π) * ∫ s in Ioc (0 : ℝ) t, ‖f s‖ := integral_const_mul _ _
  have htend : Tendsto (fun n : ℕ => ∫ s in Ioc (0 : ℝ) (1 / ((n : ℝ) + 1)), ‖f s‖) atTop (𝓝 0) := by
    have hrew : (fun n : ℕ => ∫ s in Ioc (0 : ℝ) (1 / ((n : ℝ) + 1)), ‖f s‖) =
        fun n : ℕ => ∫ s in Ioc (0 : ℝ) 1,
          (Ioc (0 : ℝ) (1 / ((n : ℝ) + 1))).indicator (fun x => ‖f x‖) s := by
      ext n
      rw [setIntegral_indicator measurableSet_Ioc]
      have ht_le : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
      rw [inter_eq_right.mpr (Ioc_subset_Ioc_right ht_le)]
    rw [hrew]
    have h0 : 𝓝 (0 : ℝ) = 𝓝 (∫ _ in Ioc (0 : ℝ) 1, (0 : ℝ)) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun s => ‖f s‖)
      (fun n => hf_int.norm.aestronglyMeasurable.indicator measurableSet_Ioc)
      hf_int.norm
      (fun n => Eventually.of_forall fun s => by
        by_cases hs : s ∈ Ioc (0 : ℝ) (1 / ((n : ℝ) + 1))
        · rw [Set.indicator_of_mem hs, norm_norm]
        · rw [Set.indicator_of_notMem hs, norm_zero]
          exact norm_nonneg _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs_pos : 0 < s := hs.1
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / s)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hlt : 1 / ((n : ℝ) + 1) < s := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 1 / s < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
      have h2 : 1 < (n : ℝ) * s := (div_lt_iff₀ hs_pos).mp h1
      nlinarith
    have hnot : s ∉ Ioc (0 : ℝ) (1 / ((n : ℝ) + 1)) := fun h => by linarith [h.2]
    rw [Set.indicator_of_notMem hnot]
  have hlim := htend.const_mul (4 / π)
  rw [mul_zero] at hlim
  have h10 : (1 : ℝ) ≤ 0 := ge_of_tendsto hlim (Eventually.of_forall hle_n)
  linarith
