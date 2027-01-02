import OMAStatements.S_mo_226067_c2

namespace OMA.S_mo_226067_c2_Proof

open OMA.S_mo_226067_c2 Filter Topology

private lemma chi4_even (χ : DirichletCharacter ℂ 4) (m : ℕ) :
    χ ((2 * m : ℕ) : ZMod 4) = 0 := by
  refine MulChar.map_nonunit χ ?_
  rw [ZMod.isUnit_iff_coprime]
  intro h
  have h2 : 2 ∣ Nat.gcd (2 * m) 4 := Nat.dvd_gcd ⟨m, rfl⟩ ⟨2, rfl⟩
  rw [h] at h2
  exact absurd h2 (by decide)

private lemma chi4_odd (χ : DirichletCharacter ℂ 4) (hχ : χ (-1) = -1) (m : ℕ) :
    χ ((2 * m + 1 : ℕ) : ZMod 4) = (-1) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : ((2 * (m + 1) + 1 : ℕ) : ZMod 4) = -1 * ((2 * m + 1 : ℕ) : ZMod 4) := by
      push_cast
      linear_combination ((m : ZMod 4) + 1) * (by decide : (4 : ZMod 4) = 0)
    rw [e, map_mul, hχ, ih]
    ring

private lemma partial4_even (χ : DirichletCharacter ℂ 4) (hχ : χ (-1) = -1) (m : ℕ) :
    partialL χ (2 * m) =
      ((∑ i ∈ Finset.range m, (-1 : ℝ) ^ i / (2 * (i : ℝ) + 1) : ℝ) : ℂ) := by
  induction m with
  | zero => simp [partialL]
  | succ m ih =>
    have e : 2 * (m + 1) = 2 * m + 1 + 1 := by ring
    unfold partialL at ih ⊢
    rw [e, Finset.sum_range_succ, Finset.sum_range_succ, ih, chi4_even, chi4_odd χ hχ,
      Finset.sum_range_succ, zero_div, add_zero]
    push_cast
    ring

private lemma partial4_eq (χ : DirichletCharacter ℂ 4) (hχ : χ (-1) = -1) (N : ℕ) :
    partialL χ N =
      ((∑ i ∈ Finset.range (N / 2), (-1 : ℝ) ^ i / (2 * (i : ℝ) + 1) : ℝ) : ℂ) := by
  rcases Nat.even_or_odd' N with ⟨m, rfl | rfl⟩
  · rw [partial4_even χ hχ m, Nat.mul_div_cancel_left m (by norm_num : 0 < 2)]
  · have hdiv : (2 * m + 1) / 2 = m := by omega
    rw [hdiv, ← partial4_even χ hχ m]
    unfold partialL
    rw [Finset.sum_range_succ, chi4_even, zero_div, add_zero]

private lemma conjunct1 :
    ∀ χ : DirichletCharacter ℂ 4, χ (-1) = -1 →
      Tendsto (partialL χ) atTop (𝓝 ((Real.pi / 4 : ℝ) : ℂ)) ∧
        ¬ Tendsto (partialL χ) atTop (𝓝 ((Real.pi / (2 * Real.sqrt 2) : ℝ) : ℂ)) := by
  intro χ hχ
  have hhalf : Tendsto (fun N : ℕ => N / 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨2 * b, fun n hn => by omega⟩
  have hlim : Tendsto (partialL χ) atTop (𝓝 ((Real.pi / 4 : ℝ) : ℂ)) := by
    have h1 := (Complex.continuous_ofReal.tendsto (Real.pi / 4)).comp
      (Real.tendsto_sum_pi_div_four.comp hhalf)
    refine h1.congr fun N => ?_
    exact (partial4_eq χ hχ N).symm
  refine ⟨hlim, fun h2 => ?_⟩
  have heq := tendsto_nhds_unique hlim h2
  have hreal : Real.pi / 4 = Real.pi / (2 * Real.sqrt 2) := by exact_mod_cast heq
  have hpi := Real.pi_pos
  rw [div_eq_div_iff (by norm_num) (by positivity)] at hreal
  have hs := mul_left_cancel₀ hpi.ne' (show Real.pi * Real.sqrt 2 = Real.pi * 2 by linarith)
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  rw [hs] at hsq
  norm_num at hsq

private lemma eta5_eq_phi_sq : eta5 = phi ^ 2 ∧ eta5 ≠ phi := by
  have hsin3 : Real.sin (3 * Real.pi / 5) = Real.sin (2 * Real.pi / 5) := by
    rw [show 3 * Real.pi / 5 = Real.pi - 2 * Real.pi / 5 by ring, Real.sin_pi_sub]
  have hsin4 : Real.sin (4 * Real.pi / 5) = Real.sin (Real.pi / 5) := by
    rw [show 4 * Real.pi / 5 = Real.pi - Real.pi / 5 by ring, Real.sin_pi_sub]
  have hsin2 : Real.sin (2 * Real.pi / 5) = 2 * Real.sin (Real.pi / 5) * Real.cos (Real.pi / 5) := by
    rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.sin_two_mul]
  have hsin1_pos : 0 < Real.sin (Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have heq : eta5 = phi ^ 2 := by
    unfold eta5 phi
    rw [hsin3, hsin4, hsin2, Real.cos_pi_div_five]
    have hne : Real.sin (Real.pi / 5) ≠ 0 := hsin1_pos.ne'
    field_simp [hne]
    ring
  refine ⟨heq, ?_⟩
  intro hbad
  rw [heq] at hbad
  have hphi_gt : 1 < phi := by
    unfold phi
    have h5 : (1 : ℝ) < Real.sqrt 5 := by
      have : (1 : ℝ) ^ 2 < Real.sqrt 5 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg 5) this
    linarith
  nlinarith

private lemma integral_pow_unit (k : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ k = 1 / ((k : ℝ) + 1) := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => t ^ (k + 1) / ((k : ℝ) + 1)) (x ^ k) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => t ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * x ^ k) x :=
      hasDerivAt_pow (k + 1) x
    have h2 := h1.div_const ((k : ℝ) + 1)
    have hne : ((k : ℝ) + 1) ≠ 0 := by positivity
    refine h2.congr_deriv ?_
    push_cast
    exact mul_div_cancel_left₀ _ hne
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp

private lemma integral_mod5_value :
    ∫ t in (0 : ℝ)..1, (1 - t ^ 2) / (1 + t + t ^ 2 + t ^ 3 + t ^ 4) =
      Real.log (phi ^ 2) / Real.sqrt 5 := by
  set a : ℝ := (1 + Real.sqrt 5) / 2
  set b : ℝ := (1 - Real.sqrt 5) / 2
  have h5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have ha_add_b : a + b = 1 := by dsimp [a, b]; ring
  have ha_sub_b : a - b = Real.sqrt 5 := by dsimp [a, b]; ring
  have hab : a * b = -1 := by dsimp [a, b]; nlinarith [h5_sq]
  have hfac : ∀ t : ℝ, (t ^ 2 + a * t + 1) * (t ^ 2 + b * t + 1) = 1 + t + t ^ 2 + t ^ 3 + t ^ 4 := by
    intro t
    have h1 : (t ^ 2 + a * t + 1) * (t ^ 2 + b * t + 1) =
        t ^ 4 + (a + b) * t ^ 3 + (2 + a * b) * t ^ 2 + (a + b) * t + 1 := by ring
    rw [h1, ha_add_b, hab]
    ring
  have hpos_a : ∀ t : ℝ, 0 < t ^ 2 + a * t + 1 := by
    intro t
    have ha_sq : a ^ 2 < 4 := by dsimp [a]; nlinarith [h5_sq, h5_pos]
    nlinarith [sq_nonneg (t + a / 2)]
  have hpos_b : ∀ t : ℝ, 0 < t ^ 2 + b * t + 1 := by
    intro t
    have hb_sq : b ^ 2 < 4 := by dsimp [b]; nlinarith [h5_sq, h5_pos]
    nlinarith [sq_nonneg (t + b / 2)]
  let F : ℝ → ℝ := fun t => (Real.log (t ^ 2 + a * t + 1) - Real.log (t ^ 2 + b * t + 1)) / Real.sqrt 5
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F ((1 - t ^ 2) / (1 + t + t ^ 2 + t ^ 3 + t ^ 4)) t := by
    intro t _
    have hd1 : HasDerivAt (fun x : ℝ => x ^ 2 + a * x + 1) (2 * t + a) t := by
      have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have h2 : HasDerivAt (fun x : ℝ => a * x) a t := by
        simpa using (hasDerivAt_id t).const_mul a
      have h3 := (h1.add h2).add (hasDerivAt_const t (1 : ℝ))
      exact h3.congr_deriv (by ring)
    have hd2 : HasDerivAt (fun x : ℝ => x ^ 2 + b * x + 1) (2 * t + b) t := by
      have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have h2 : HasDerivAt (fun x : ℝ => b * x) b t := by
        simpa using (hasDerivAt_id t).const_mul b
      have h3 := (h1.add h2).add (hasDerivAt_const t (1 : ℝ))
      exact h3.congr_deriv (by ring)
    have hlog1 : HasDerivAt (fun x : ℝ => Real.log (x ^ 2 + a * x + 1))
        ((2 * t + a) / (t ^ 2 + a * t + 1)) t := hd1.log (hpos_a t).ne'
    have hlog2 : HasDerivAt (fun x : ℝ => Real.log (x ^ 2 + b * x + 1))
        ((2 * t + b) / (t ^ 2 + b * t + 1)) t := hd2.log (hpos_b t).ne'
    have hF : HasDerivAt F
        (((2 * t + a) / (t ^ 2 + a * t + 1) - (2 * t + b) / (t ^ 2 + b * t + 1)) / Real.sqrt 5) t :=
      (hlog1.sub hlog2).div_const (Real.sqrt 5)
    refine hF.congr_deriv ?_
    have hpa : t ^ 2 + a * t + 1 ≠ 0 := (hpos_a t).ne'
    have hpb : t ^ 2 + b * t + 1 ≠ 0 := (hpos_b t).ne'
    rw [← hfac t, div_sub_div _ _ hpa hpb, div_div,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero hpa hpb) h5_pos.ne') (mul_ne_zero hpa hpb)]
    have hnum : (2 * t + a) * (t ^ 2 + b * t + 1) - (2 * t + b) * (t ^ 2 + a * t + 1) =
        (a - b) * (1 - t ^ 2) := by ring
    linear_combination hnum * ((t ^ 2 + a * t + 1) * (t ^ 2 + b * t + 1)) +
      (1 - t ^ 2) * ((t ^ 2 + a * t + 1) * (t ^ 2 + b * t + 1)) * ha_sub_b
  have hint : IntervalIntegrable (fun t : ℝ => (1 - t ^ 2) / (1 + t + t ^ 2 + t ^ 3 + t ^ 4))
      MeasureTheory.volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.div (by fun_prop) (by fun_prop) (fun t _ => ?_)
    rw [← hfac t]
    exact mul_ne_zero (hpos_a t).ne' (hpos_b t).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0, sub_zero]
  dsimp [F]
  rw [← Real.log_div (hpos_a 1).ne' (hpos_b 1).ne']
  congr 2
  unfold phi
  rw [div_eq_iff (hpos_b 1).ne']
  dsimp [a, b]
  nlinarith [h5_sq]

private lemma chi5_values (χ' : DirichletCharacter ℂ 5)
    (hneg1 : χ' (-1) = 1) (h2 : χ' 2 = -1) (h3 : χ' 3 = -1) (k : ℕ) :
    χ' ((5 * k : ℕ) : ZMod 5) = 0 ∧
    χ' ((5 * k + 1 : ℕ) : ZMod 5) = 1 ∧
    χ' ((5 * k + 2 : ℕ) : ZMod 5) = -1 ∧
    χ' ((5 * k + 3 : ℕ) : ZMod 5) = -1 ∧
    χ' ((5 * k + 4 : ℕ) : ZMod 5) = 1 := by
  have h5z : (5 : ZMod 5) = 0 := by decide
  have h50 : ((5 * k : ℕ) : ZMod 5) = 0 := by push_cast; rw [h5z, zero_mul]
  have h51 : ((5 * k + 1 : ℕ) : ZMod 5) = 1 := by push_cast; rw [h5z, zero_mul, zero_add]
  have h52 : ((5 * k + 2 : ℕ) : ZMod 5) = 2 := by push_cast; rw [h5z, zero_mul, zero_add]
  have h53 : ((5 * k + 3 : ℕ) : ZMod 5) = 3 := by push_cast; rw [h5z, zero_mul, zero_add]
  have h54 : ((5 * k + 4 : ℕ) : ZMod 5) = -1 := by
    push_cast
    rw [h5z, zero_mul, zero_add]
    decide
  rw [h50, h51, h52, h53, h54]
  have : Nontrivial (ZMod 5) := ZMod.nontrivial_iff.mpr (by decide)
  exact ⟨MulChar.map_zero χ', map_one χ', h2, h3, hneg1⟩

private lemma partial5_five_mul (χ' : DirichletCharacter ℂ 5)
    (hneg1 : χ' (-1) = 1) (h2 : χ' 2 = -1) (h3 : χ' 3 = -1) (m : ℕ) :
    partialLMod 5 χ' (5 * m) =
      ((∑ k ∈ Finset.range m,
        (1 / (5 * (k : ℝ) + 1) - 1 / (5 * (k : ℝ) + 2) -
          1 / (5 * (k : ℝ) + 3) + 1 / (5 * (k : ℝ) + 4)) : ℝ) : ℂ) := by
  induction m with
  | zero => simp [partialLMod]
  | succ m ih =>
    unfold partialLMod at ih ⊢
    have hsplit : 5 * (m + 1) = 5 * m + 1 + 1 + 1 + 1 + 1 := by ring
    rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    obtain ⟨c0, c1, c2, c3, c4⟩ := chi5_values χ' hneg1 h2 h3 m
    have c2' : χ' ((5 * m + 1 + 1 : ℕ) : ZMod 5) = -1 := by simpa [add_assoc] using c2
    have c3' : χ' ((5 * m + 1 + 1 + 1 : ℕ) : ZMod 5) = -1 := by simpa [add_assoc] using c3
    have c4' : χ' ((5 * m + 1 + 1 + 1 + 1 : ℕ) : ZMod 5) = 1 := by simpa [add_assoc] using c4
    rw [c0, c1, c2', c3', c4']
    push_cast
    ring

private lemma partial5_five_mul_integral (m : ℕ) :
    (∑ k ∈ Finset.range m,
      (1 / (5 * (k : ℝ) + 1) - 1 / (5 * (k : ℝ) + 2) -
        1 / (5 * (k : ℝ) + 3) + 1 / (5 * (k : ℝ) + 4))) =
    (∫ t in (0 : ℝ)..1, (1 - t ^ 2) / (1 + t + t ^ 2 + t ^ 3 + t ^ 4)) -
      (∫ t in (0 : ℝ)..1, (1 - t ^ 2) * t ^ (5 * m) / (1 + t + t ^ 2 + t ^ 3 + t ^ 4)) := by
  have hterm : ∀ k : ℕ,
      1 / (5 * (k : ℝ) + 1) - 1 / (5 * (k : ℝ) + 2) -
        1 / (5 * (k : ℝ) + 3) + 1 / (5 * (k : ℝ) + 4) =
      ∫ t in (0 : ℝ)..1, (1 - t - t ^ 2 + t ^ 3) * t ^ (5 * k) := by
    intro k
    have hexp : ∀ t : ℝ, (1 - t - t ^ 2 + t ^ 3) * t ^ (5 * k) =
        t ^ (5 * k) - t ^ (5 * k + 1) - t ^ (5 * k + 2) + t ^ (5 * k + 3) := by
      intro t; ring
    simp_rw [hexp]
    have hi0 : IntervalIntegrable (fun t : ℝ => t ^ (5 * k)) MeasureTheory.volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hi1 : IntervalIntegrable (fun t : ℝ => t ^ (5 * k + 1)) MeasureTheory.volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hi2 : IntervalIntegrable (fun t : ℝ => t ^ (5 * k + 2)) MeasureTheory.volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hi3 : IntervalIntegrable (fun t : ℝ => t ^ (5 * k + 3)) MeasureTheory.volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_add ((hi0.sub hi1).sub hi2) hi3,
      intervalIntegral.integral_sub (hi0.sub hi1) hi2,
      intervalIntegral.integral_sub hi0 hi1,
      integral_pow_unit, integral_pow_unit, integral_pow_unit, integral_pow_unit]
    push_cast
    ring
  simp_rw [hterm]
  rw [← intervalIntegral.integral_finsetSum (fun k _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hden_pos : ∀ t ∈ Set.uIcc (0 : ℝ) 1, 0 < 1 + t + t ^ 2 + t ^ 3 + t ^ 4 := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have h0 : 0 ≤ t := ht.1
    nlinarith [sq_nonneg t, pow_nonneg h0 3, pow_nonneg h0 4]
  have hf1 : IntervalIntegrable (fun t : ℝ => (1 - t ^ 2) / (1 + t + t ^ 2 + t ^ 3 + t ^ 4))
      MeasureTheory.volume 0 1 :=
    ContinuousOn.intervalIntegrable (ContinuousOn.div (by fun_prop) (by fun_prop)
      (fun t ht => (hden_pos t ht).ne'))
  have hf2 : IntervalIntegrable (fun t : ℝ => (1 - t ^ 2) * t ^ (5 * m) / (1 + t + t ^ 2 + t ^ 3 + t ^ 4))
      MeasureTheory.volume 0 1 :=
    ContinuousOn.intervalIntegrable (ContinuousOn.div (by fun_prop) (by fun_prop)
      (fun t ht => (hden_pos t ht).ne'))
  rw [← intervalIntegral.integral_sub hf1 hf2]
  refine intervalIntegral.integral_congr (fun t ht => ?_)
  have hne : 1 + t + t ^ 2 + t ^ 3 + t ^ 4 ≠ 0 := (hden_pos t ht).ne'
  rw [← Finset.mul_sum]
  have hgeom : (1 - t ^ 5) * (∑ k ∈ Finset.range m, t ^ (5 * k)) = 1 - t ^ (5 * m) := by
    have h1 : ∀ k, t ^ (5 * k) = (t ^ 5) ^ k := fun k => pow_mul t 5 k
    simp_rw [h1]
    have h2 := mul_geom_sum (t ^ 5) m
    rw [← pow_mul] at h2
    have hneg : (1 - t ^ 5) * ∑ k ∈ Finset.range m, (t ^ 5) ^ k =
        -((t ^ 5 - 1) * ∑ k ∈ Finset.range m, (t ^ 5) ^ k) := by ring
    rw [hneg, h2]
    ring
  have hprod : (1 - t - t ^ 2 + t ^ 3) * (1 + t + t ^ 2 + t ^ 3 + t ^ 4) =
      (1 - t ^ 2) * (1 - t ^ 5) := by ring
  rw [div_sub_div_same, eq_div_iff hne]
  calc (1 - t - t ^ 2 + t ^ 3) * (∑ k ∈ Finset.range m, t ^ (5 * k)) *
        (1 + t + t ^ 2 + t ^ 3 + t ^ 4)
      = ((1 - t - t ^ 2 + t ^ 3) * (1 + t + t ^ 2 + t ^ 3 + t ^ 4)) *
          (∑ k ∈ Finset.range m, t ^ (5 * k)) := by ring
    _ = (1 - t ^ 2) * ((1 - t ^ 5) * ∑ k ∈ Finset.range m, t ^ (5 * k)) := by rw [hprod]; ring
    _ = (1 - t ^ 2) * (1 - t ^ (5 * m)) := by rw [hgeom]
    _ = (1 - t ^ 2) - (1 - t ^ 2) * t ^ (5 * m) := by ring

private lemma tendsto_mod5_five_mul :
    Tendsto (fun m : ℕ =>
      ∑ k ∈ Finset.range m,
        (1 / (5 * (k : ℝ) + 1) - 1 / (5 * (k : ℝ) + 2) -
          1 / (5 * (k : ℝ) + 3) + 1 / (5 * (k : ℝ) + 4)))
      atTop (𝓝 (Real.log (phi ^ 2) / Real.sqrt 5)) := by
  have hrem_zero : Tendsto (fun m : ℕ =>
      ∫ t in (0 : ℝ)..1, (1 - t ^ 2) * t ^ (5 * m) / (1 + t + t ^ 2 + t ^ 3 + t ^ 4))
      atTop (𝓝 0) := by
    have hupper : Tendsto (fun m : ℕ => 1 / ((5 * m : ℕ) + 1 : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 : Tendsto (fun m : ℕ => 5 * m) atTop atTop :=
        tendsto_atTop_atTop.mpr fun b => ⟨b, fun m hm => by omega⟩
      refine (h1.comp h2).congr (fun m => by simp)
    refine squeeze_zero (fun m => ?_) (fun m => ?_) hupper
    · refine intervalIntegral.integral_nonneg (by norm_num) (fun t ht => ?_)
      have h0 : 0 ≤ t := ht.1
      have h1 : t ≤ 1 := ht.2
      have hnum : 0 ≤ (1 - t ^ 2) * t ^ (5 * m) := mul_nonneg (by nlinarith) (pow_nonneg h0 _)
      have hden : 0 ≤ 1 + t + t ^ 2 + t ^ 3 + t ^ 4 := by
        nlinarith [sq_nonneg t, pow_nonneg h0 3, pow_nonneg h0 4]
      exact div_nonneg hnum hden
    · rw [← integral_pow_unit (5 * m)]
      have hden_pos : ∀ t ∈ Set.uIcc (0 : ℝ) 1, 0 < 1 + t + t ^ 2 + t ^ 3 + t ^ 4 := by
        intro t ht
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        nlinarith [ht.1, sq_nonneg t, pow_nonneg ht.1 3, pow_nonneg ht.1 4]
      have hf : IntervalIntegrable
          (fun t : ℝ => (1 - t ^ 2) * t ^ (5 * m) / (1 + t + t ^ 2 + t ^ 3 + t ^ 4))
          MeasureTheory.volume 0 1 :=
        ContinuousOn.intervalIntegrable (ContinuousOn.div (by fun_prop) (by fun_prop)
          (fun t ht => (hden_pos t ht).ne'))
      refine intervalIntegral.integral_mono_on (by norm_num) hf
        (Continuous.intervalIntegrable (by fun_prop) _ _) (fun t ht => ?_)
      have h0 : 0 ≤ t := ht.1
      have h1 : t ≤ 1 := ht.2
      have hd_ge1 : 1 ≤ 1 + t + t ^ 2 + t ^ 3 + t ^ 4 := by
        nlinarith [sq_nonneg t, pow_nonneg h0 3, pow_nonneg h0 4]
      rw [div_le_iff₀ (by linarith)]
      have hpow : 0 ≤ t ^ (5 * m) := pow_nonneg h0 _
      have h1mt : 1 - t ^ 2 ≤ 1 := by nlinarith
      calc (1 - t ^ 2) * t ^ (5 * m) ≤ 1 * t ^ (5 * m) := mul_le_mul_of_nonneg_right h1mt hpow
        _ = t ^ (5 * m) := one_mul _
        _ ≤ t ^ (5 * m) * (1 + t + t ^ 2 + t ^ 3 + t ^ 4) := le_mul_of_one_le_right hpow hd_ge1
  have hsub := (tendsto_const_nhds (x := Real.log (phi ^ 2) / Real.sqrt 5)).sub hrem_zero
  rw [sub_zero] at hsub
  refine hsub.congr (fun m => ?_)
  rw [partial5_five_mul_integral, integral_mod5_value]

private lemma tendsto_partial_of_block {N : ℕ} (hN : 1 < N) (χ : DirichletCharacter ℂ N)
    (L : ℂ) (hblock : Tendsto (fun m : ℕ => partialLMod N χ (N * m)) atTop (𝓝 L)) :
    Tendsto (partialLMod N χ) atTop (𝓝 L) := by
  have hNpos : 0 < N := by omega
  have : NeZero N := ⟨by omega⟩
  have : Nontrivial (ZMod N) := ZMod.nontrivial_iff.mpr (by omega)
  have hdiv : Tendsto (fun M : ℕ => M / N) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨N * b, fun M hM => (Nat.le_div_iff_mul_le hNpos).mpr (by linarith)⟩
  have hmain : Tendsto (fun M : ℕ => partialLMod N χ (N * (M / N))) atTop (𝓝 L) :=
    hblock.comp hdiv
  have hdiff_zero : Tendsto (fun M : ℕ => partialLMod N χ M - partialLMod N χ (N * (M / N)))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hupper : Tendsto (fun M : ℕ => (N : ℝ) / ((N * (M / N) : ℕ) + 1 : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (N : ℝ) * (1 / ((n : ℝ) + 1))) atTop (𝓝 ((N : ℝ) * 0)) :=
        tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
      rw [mul_zero] at h1
      have h2 : Tendsto (fun M : ℕ => N * (M / N)) atTop atTop :=
        (tendsto_atTop_atTop.mpr fun b => ⟨b, fun m hm => by nlinarith⟩).comp hdiv
      refine (h1.comp h2).congr (fun M => ?_)
      simp only [Function.comp_apply, mul_one_div]
    refine squeeze_zero (fun M => norm_nonneg _) (fun M => ?_) hupper
    have hle : N * (M / N) ≤ M := Nat.mul_div_le M N
    have hsub_sum : partialLMod N χ M - partialLMod N χ (N * (M / N)) =
        ∑ n ∈ Finset.Ico (N * (M / N)) M, χ (n : ZMod N) / n := by
      unfold partialLMod
      rw [← Finset.sum_range_add_sum_Ico _ hle]
      ring
    rw [hsub_sum]
    have hbound : ‖∑ n ∈ Finset.Ico (N * (M / N)) M, χ (n : ZMod N) / n‖ ≤
        ∑ n ∈ Finset.Ico (N * (M / N)) M, ‖χ (n : ZMod N) / n‖ := norm_sum_le _ _
    have hterm_le : ∀ n ∈ Finset.Ico (N * (M / N)) M,
        ‖χ (n : ZMod N) / n‖ ≤ 1 / ((N * (M / N) : ℕ) + 1 : ℝ) := by
      intro n hn
      have hlo : N * (M / N) ≤ n := (Finset.mem_Ico.mp hn).1
      by_cases hmult : n = N * (M / N)
      · subst hmult
        have h0 : ((N * (M / N) : ℕ) : ZMod N) = 0 := by
          rw [ZMod.natCast_eq_zero_iff]
          exact ⟨M / N, rfl⟩
        rw [h0, MulChar.map_zero, zero_div, norm_zero]
        positivity
      · have hge_nat : N * (M / N) + 1 ≤ n := by omega
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have hge : ((N * (M / N) : ℕ) + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hge_nat
        rw [norm_div, Complex.norm_natCast]
        have hchi_le : ‖χ (n : ZMod N)‖ ≤ 1 := by
          by_cases hu : IsUnit (n : ZMod N)
          · exact (Complex.norm_eq_one_of_pow_eq_one (by
              rw [← map_pow]
              have hpow : (n : ZMod N) ^ Fintype.card (ZMod N)ˣ = 1 := by
                obtain ⟨u, hu_eq⟩ := hu
                rw [← hu_eq, ← Units.val_pow_eq_pow_val, pow_card_eq_one]
                rfl
              rw [hpow, map_one]) (Fintype.card_ne_zero)).le
          · rw [MulChar.map_nonunit χ hu, norm_zero]
            norm_num
        calc ‖χ (n : ZMod N)‖ / (n : ℝ)
            ≤ 1 / (n : ℝ) := div_le_div_of_nonneg_right hchi_le hn_pos.le
          _ ≤ 1 / ((N * (M / N) : ℕ) + 1 : ℝ) := one_div_le_one_div_of_le (by positivity) hge
    calc ‖∑ n ∈ Finset.Ico (N * (M / N)) M, χ (n : ZMod N) / n‖
        ≤ ∑ n ∈ Finset.Ico (N * (M / N)) M, ‖χ (n : ZMod N) / n‖ := hbound
      _ ≤ ∑ _n ∈ Finset.Ico (N * (M / N)) M, (1 / ((N * (M / N) : ℕ) + 1 : ℝ)) :=
          Finset.sum_le_sum hterm_le
      _ = ((M - N * (M / N) : ℕ) : ℝ) * (1 / ((N * (M / N) : ℕ) + 1 : ℝ)) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (1 / ((N * (M / N) : ℕ) + 1 : ℝ)) := by
          have hrem : M - N * (M / N) ≤ N := by
            have := Nat.mod_lt M hNpos
            have := Nat.div_add_mod M N
            omega
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hrem) (by positivity)
      _ = (N : ℝ) / ((N * (M / N) : ℕ) + 1 : ℝ) := by ring
  have hadd := hmain.add hdiff_zero
  rw [add_zero] at hadd
  refine hadd.congr (fun M => ?_)
  ring

private lemma conjunct2 :
    (eta5 = phi ^ 2 ∧ eta5 ≠ phi) ∧
    (∀ χ' : DirichletCharacter ℂ 5, χ' (-1) = 1 → χ' 2 = -1 → χ' 3 = -1 →
      Tendsto (partialLMod 5 χ') atTop (𝓝 ((Real.log eta5 / Real.sqrt 5 : ℝ) : ℂ)) ∧
      Tendsto (partialLMod 5 χ') atTop (𝓝 ((2 * Real.log phi / Real.sqrt 5 : ℝ) : ℂ)) ∧
      ¬ Tendsto (partialLMod 5 χ') atTop (𝓝 ((Real.log phi / Real.sqrt 5 : ℝ) : ℂ))) := by
  refine ⟨eta5_eq_phi_sq, fun χ' hneg1 h2 h3 => ?_⟩
  have hphi_pos : 0 < phi := by
    unfold phi
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)]
  have hlog_eq : Real.log eta5 / Real.sqrt 5 = 2 * Real.log phi / Real.sqrt 5 := by
    rw [eta5_eq_phi_sq.1, Real.log_pow]
    push_cast
    ring
  have hblock : Tendsto (fun m : ℕ => partialLMod 5 χ' (5 * m)) atTop
      (𝓝 ((Real.log (phi ^ 2) / Real.sqrt 5 : ℝ) : ℂ)) := by
    have h1 := (Complex.continuous_ofReal.tendsto (Real.log (phi ^ 2) / Real.sqrt 5)).comp
      tendsto_mod5_five_mul
    refine h1.congr (fun m => (partial5_five_mul χ' hneg1 h2 h3 m).symm)
  have hlim_phi2 : Tendsto (partialLMod 5 χ') atTop
      (𝓝 ((Real.log (phi ^ 2) / Real.sqrt 5 : ℝ) : ℂ)) :=
    tendsto_partial_of_block (by norm_num) χ' _ hblock
  have hlim_eta : Tendsto (partialLMod 5 χ') atTop
      (𝓝 ((Real.log eta5 / Real.sqrt 5 : ℝ) : ℂ)) := by
    rwa [eta5_eq_phi_sq.1]
  have hlim_2phi : Tendsto (partialLMod 5 χ') atTop
      (𝓝 ((2 * Real.log phi / Real.sqrt 5 : ℝ) : ℂ)) := by
    rwa [← hlog_eq]
  refine ⟨hlim_eta, hlim_2phi, fun hbad => ?_⟩
  have heq := tendsto_nhds_unique hlim_2phi hbad
  have hreal : 2 * Real.log phi / Real.sqrt 5 = Real.log phi / Real.sqrt 5 := by exact_mod_cast heq
  have h5ne : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hlog0 : Real.log phi = 0 := by
    have := mul_right_cancel₀ (inv_ne_zero h5ne)
      (show (2 * Real.log phi) * (Real.sqrt 5)⁻¹ = Real.log phi * (Real.sqrt 5)⁻¹ by
        simpa [div_eq_mul_inv] using hreal)
    linarith
  have hphi_gt1 : 1 < phi := by
    unfold phi
    have h5 : (1 : ℝ) < Real.sqrt 5 := by
      have : (1 : ℝ) ^ 2 < Real.sqrt 5 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg 5) this
    linarith
  linarith [Real.log_pos hphi_gt1]

private lemma integral_mod8_value :
    ∫ t in (0 : ℝ)..1, (1 + t ^ 2) / (1 + t ^ 4) = Real.pi / (2 * Real.sqrt 2) := by
  have h2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  let F : ℝ → ℝ := fun t =>
    (Real.arctan (Real.sqrt 2 * t + 1) + Real.arctan (Real.sqrt 2 * t - 1)) / Real.sqrt 2
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F ((1 + t ^ 2) / (1 + t ^ 4)) t := by
    intro t _
    have hd1 : HasDerivAt (fun x : ℝ => Real.sqrt 2 * x + 1) (Real.sqrt 2) t := by
      have h1 : HasDerivAt (fun x : ℝ => Real.sqrt 2 * x) (Real.sqrt 2) t := by
        simpa using (hasDerivAt_id t).const_mul (Real.sqrt 2)
      exact (h1.add (hasDerivAt_const t (1 : ℝ))).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun x : ℝ => Real.sqrt 2 * x - 1) (Real.sqrt 2) t := by
      have h1 : HasDerivAt (fun x : ℝ => Real.sqrt 2 * x) (Real.sqrt 2) t := by
        simpa using (hasDerivAt_id t).const_mul (Real.sqrt 2)
      exact (h1.sub (hasDerivAt_const t (1 : ℝ))).congr_deriv (by ring)
    have ha1 := hd1.arctan
    have ha2 := hd2.arctan
    have hF : HasDerivAt F
        ((1 / (1 + (Real.sqrt 2 * t + 1) ^ 2) * Real.sqrt 2 +
          1 / (1 + (Real.sqrt 2 * t - 1) ^ 2) * Real.sqrt 2) / Real.sqrt 2) t :=
      (ha1.add ha2).div_const (Real.sqrt 2)
    refine hF.congr_deriv ?_
    have hp1 : 1 + (Real.sqrt 2 * t + 1) ^ 2 ≠ 0 := by positivity
    have hp2 : 1 + (Real.sqrt 2 * t - 1) ^ 2 ≠ 0 := by positivity
    have hp3 : 1 + t ^ 4 ≠ 0 := by positivity
    have hq1 : 1 + (Real.sqrt 2 * t + 1) ^ 2 = 2 * t ^ 2 + 2 * Real.sqrt 2 * t + 2 := by
      linear_combination t ^ 2 * h2_sq
    have hq2 : 1 + (Real.sqrt 2 * t - 1) ^ 2 = 2 * t ^ 2 - 2 * Real.sqrt 2 * t + 2 := by
      linear_combination t ^ 2 * h2_sq
    have hsimp : (1 / (1 + (Real.sqrt 2 * t + 1) ^ 2) * Real.sqrt 2 +
        1 / (1 + (Real.sqrt 2 * t - 1) ^ 2) * Real.sqrt 2) / Real.sqrt 2 =
        1 / (1 + (Real.sqrt 2 * t + 1) ^ 2) + 1 / (1 + (Real.sqrt 2 * t - 1) ^ 2) := by
      rw [← add_mul, mul_div_cancel_right₀ _ h2_pos.ne']
    rw [hsimp, div_add_div _ _ hp1 hp2, div_eq_div_iff (mul_ne_zero hp1 hp2) hp3, hq1, hq2]
    linear_combination 4 * t ^ 2 * (1 + t ^ 2) * h2_sq
  have hint : IntervalIntegrable (fun t : ℝ => (1 + t ^ 2) / (1 + t ^ 4))
      MeasureTheory.volume 0 1 :=
    ContinuousOn.intervalIntegrable (ContinuousOn.div (by fun_prop) (by fun_prop)
      (fun t _ => by positivity))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hF0 : F 0 = 0 := by
    simp [F, Real.arctan_neg]
  rw [hF0, sub_zero]
  dsimp [F]
  have hinv : Real.sqrt 2 - 1 = (Real.sqrt 2 + 1)⁻¹ :=
    (inv_eq_of_mul_eq_one_right (by nlinarith [h2_sq])).symm
  rw [mul_one, hinv, Real.arctan_inv_of_pos (by positivity)]
  ring

private lemma chi8_values (χ₈ : DirichletCharacter ℂ 8)
    (hneg1 : χ₈ (-1) = -1) (h3 : χ₈ 3 = 1) (k : ℕ) :
    χ₈ ((8 * k : ℕ) : ZMod 8) = 0 ∧
    χ₈ ((8 * k + 1 : ℕ) : ZMod 8) = 1 ∧
    χ₈ ((8 * k + 2 : ℕ) : ZMod 8) = 0 ∧
    χ₈ ((8 * k + 3 : ℕ) : ZMod 8) = 1 ∧
    χ₈ ((8 * k + 4 : ℕ) : ZMod 8) = 0 ∧
    χ₈ ((8 * k + 5 : ℕ) : ZMod 8) = -1 ∧
    χ₈ ((8 * k + 6 : ℕ) : ZMod 8) = 0 ∧
    χ₈ ((8 * k + 7 : ℕ) : ZMod 8) = -1 := by
  have heven : ∀ r : ℕ, 2 ∣ r → χ₈ ((r : ℕ) : ZMod 8) = 0 := by
    intro r hr
    refine MulChar.map_nonunit χ₈ ?_
    rw [ZMod.isUnit_iff_coprime]
    intro hcop
    have h2 : 2 ∣ Nat.gcd r 8 := Nat.dvd_gcd hr ⟨4, rfl⟩
    rw [hcop] at h2
    exact absurd h2 (by decide)
  have h8z : (8 : ZMod 8) = 0 := by decide
  have h1 : ((8 * k + 1 : ℕ) : ZMod 8) = 1 := by push_cast; rw [h8z, zero_mul, zero_add]
  have h3' : ((8 * k + 3 : ℕ) : ZMod 8) = 3 := by push_cast; rw [h8z, zero_mul, zero_add]
  have h5' : ((8 * k + 5 : ℕ) : ZMod 8) = (-1 : ZMod 8) * 3 := by
    push_cast; rw [h8z, zero_mul, zero_add]; decide
  have h7' : ((8 * k + 7 : ℕ) : ZMod 8) = -1 := by
    push_cast; rw [h8z, zero_mul, zero_add]; decide
  refine ⟨heven _ ⟨4 * k, by ring⟩, ?_, heven _ ⟨4 * k + 1, by ring⟩, ?_,
    heven _ ⟨4 * k + 2, by ring⟩, ?_, heven _ ⟨4 * k + 3, by ring⟩, ?_⟩
  · rw [h1, map_one]
  · rw [h3', h3]
  · rw [h5', map_mul, hneg1, h3]; ring
  · rw [h7', hneg1]

private lemma partial8_eight_mul (χ₈ : DirichletCharacter ℂ 8)
    (hneg1 : χ₈ (-1) = -1) (h3 : χ₈ 3 = 1) (m : ℕ) :
    partialLMod 8 χ₈ (8 * m) =
      ((∑ k ∈ Finset.range m,
        (1 / (8 * (k : ℝ) + 1) + 1 / (8 * (k : ℝ) + 3) -
          1 / (8 * (k : ℝ) + 5) - 1 / (8 * (k : ℝ) + 7)) : ℝ) : ℂ) := by
  induction m with
  | zero => simp [partialLMod]
  | succ m ih =>
    unfold partialLMod at ih ⊢
    have hsplit : 8 * (m + 1) = 8 * m + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by ring
    rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := chi8_values χ₈ hneg1 h3 m
    have c2' : χ₈ ((8 * m + 1 + 1 : ℕ) : ZMod 8) = 0 := by simpa [add_assoc] using c2
    have c3' : χ₈ ((8 * m + 1 + 1 + 1 : ℕ) : ZMod 8) = 1 := by simpa [add_assoc] using c3
    have c4' : χ₈ ((8 * m + 1 + 1 + 1 + 1 : ℕ) : ZMod 8) = 0 := by simpa [add_assoc] using c4
    have c5' : χ₈ ((8 * m + 1 + 1 + 1 + 1 + 1 : ℕ) : ZMod 8) = -1 := by simpa [add_assoc] using c5
    have c6' : χ₈ ((8 * m + 1 + 1 + 1 + 1 + 1 + 1 : ℕ) : ZMod 8) = 0 := by simpa [add_assoc] using c6
    have c7' : χ₈ ((8 * m + 1 + 1 + 1 + 1 + 1 + 1 + 1 : ℕ) : ZMod 8) = -1 := by
      simpa [add_assoc] using c7
    rw [c0, c1, c2', c3', c4', c5', c6', c7']
    push_cast
    ring

private lemma partial8_eight_mul_integral (m : ℕ) :
    (∑ k ∈ Finset.range m,
      (1 / (8 * (k : ℝ) + 1) + 1 / (8 * (k : ℝ) + 3) -
        1 / (8 * (k : ℝ) + 5) - 1 / (8 * (k : ℝ) + 7))) =
    (∫ t in (0 : ℝ)..1, (1 + t ^ 2) / (1 + t ^ 4)) -
      (∫ t in (0 : ℝ)..1, (1 + t ^ 2) * t ^ (8 * m) / (1 + t ^ 4)) := by
  have hterm : ∀ k : ℕ,
      1 / (8 * (k : ℝ) + 1) + 1 / (8 * (k : ℝ) + 3) -
        1 / (8 * (k : ℝ) + 5) - 1 / (8 * (k : ℝ) + 7) =
      ∫ t in (0 : ℝ)..1, (1 + t ^ 2 - t ^ 4 - t ^ 6) * t ^ (8 * k) := by
    intro k
    have hexp : ∀ t : ℝ, (1 + t ^ 2 - t ^ 4 - t ^ 6) * t ^ (8 * k) =
        t ^ (8 * k) + t ^ (8 * k + 2) - t ^ (8 * k + 4) - t ^ (8 * k + 6) := by
      intro t; ring
    simp_rw [hexp]
    have hi0 : IntervalIntegrable (fun t : ℝ => t ^ (8 * k)) MeasureTheory.volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hi2 : IntervalIntegrable (fun t : ℝ => t ^ (8 * k + 2)) MeasureTheory.volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hi4 : IntervalIntegrable (fun t : ℝ => t ^ (8 * k + 4)) MeasureTheory.volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hi6 : IntervalIntegrable (fun t : ℝ => t ^ (8 * k + 6)) MeasureTheory.volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_sub ((hi0.add hi2).sub hi4) hi6,
      intervalIntegral.integral_sub (hi0.add hi2) hi4,
      intervalIntegral.integral_add hi0 hi2,
      integral_pow_unit, integral_pow_unit, integral_pow_unit, integral_pow_unit]
    push_cast
    ring
  simp_rw [hterm]
  rw [← intervalIntegral.integral_finsetSum (fun k _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hf1 : IntervalIntegrable (fun t : ℝ => (1 + t ^ 2) / (1 + t ^ 4))
      MeasureTheory.volume 0 1 :=
    ContinuousOn.intervalIntegrable (ContinuousOn.div (by fun_prop) (by fun_prop)
      (fun t _ => by positivity))
  have hf2 : IntervalIntegrable (fun t : ℝ => (1 + t ^ 2) * t ^ (8 * m) / (1 + t ^ 4))
      MeasureTheory.volume 0 1 :=
    ContinuousOn.intervalIntegrable (ContinuousOn.div (by fun_prop) (by fun_prop)
      (fun t _ => by positivity))
  rw [← intervalIntegral.integral_sub hf1 hf2]
  refine intervalIntegral.integral_congr (fun t _ => ?_)
  have hne : 1 + t ^ 4 ≠ 0 := by positivity
  rw [← Finset.mul_sum]
  have hgeom : (1 - t ^ 8) * (∑ k ∈ Finset.range m, t ^ (8 * k)) = 1 - t ^ (8 * m) := by
    have h1 : ∀ k, t ^ (8 * k) = (t ^ 8) ^ k := fun k => pow_mul t 8 k
    simp_rw [h1]
    have h2 := mul_geom_sum (t ^ 8) m
    rw [← pow_mul] at h2
    have hneg : (1 - t ^ 8) * ∑ k ∈ Finset.range m, (t ^ 8) ^ k =
        -((t ^ 8 - 1) * ∑ k ∈ Finset.range m, (t ^ 8) ^ k) := by ring
    rw [hneg, h2]
    ring
  have hprod : (1 + t ^ 2 - t ^ 4 - t ^ 6) * (1 + t ^ 4) = (1 + t ^ 2) * (1 - t ^ 8) := by ring
  rw [div_sub_div_same, eq_div_iff hne]
  calc (1 + t ^ 2 - t ^ 4 - t ^ 6) * (∑ k ∈ Finset.range m, t ^ (8 * k)) * (1 + t ^ 4)
      = ((1 + t ^ 2 - t ^ 4 - t ^ 6) * (1 + t ^ 4)) * (∑ k ∈ Finset.range m, t ^ (8 * k)) := by ring
    _ = (1 + t ^ 2) * ((1 - t ^ 8) * ∑ k ∈ Finset.range m, t ^ (8 * k)) := by rw [hprod]; ring
    _ = (1 + t ^ 2) * (1 - t ^ (8 * m)) := by rw [hgeom]
    _ = (1 + t ^ 2) - (1 + t ^ 2) * t ^ (8 * m) := by ring

private lemma tendsto_mod8_eight_mul :
    Tendsto (fun m : ℕ =>
      ∑ k ∈ Finset.range m,
        (1 / (8 * (k : ℝ) + 1) + 1 / (8 * (k : ℝ) + 3) -
          1 / (8 * (k : ℝ) + 5) - 1 / (8 * (k : ℝ) + 7)))
      atTop (𝓝 (Real.pi / (2 * Real.sqrt 2))) := by
  have hrem_zero : Tendsto (fun m : ℕ =>
      ∫ t in (0 : ℝ)..1, (1 + t ^ 2) * t ^ (8 * m) / (1 + t ^ 4))
      atTop (𝓝 0) := by
    have hupper : Tendsto (fun m : ℕ => 2 * (1 / ((8 * m : ℕ) + 1 : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (2 : ℝ) * (1 / ((n : ℝ) + 1))) atTop (𝓝 ((2 : ℝ) * 0)) :=
        tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
      rw [mul_zero] at h1
      have h2 : Tendsto (fun m : ℕ => 8 * m) atTop atTop :=
        tendsto_atTop_atTop.mpr fun b => ⟨b, fun m hm => by omega⟩
      refine (h1.comp h2).congr (fun m => by simp)
    refine squeeze_zero (fun m => ?_) (fun m => ?_) hupper
    · refine intervalIntegral.integral_nonneg (by norm_num) (fun t ht => ?_)
      have h0 : 0 ≤ t := ht.1
      exact div_nonneg (mul_nonneg (by positivity) (pow_nonneg h0 _)) (by positivity)
    · rw [← integral_pow_unit (8 * m), ← intervalIntegral.integral_const_mul]
      have hf : IntervalIntegrable (fun t : ℝ => (1 + t ^ 2) * t ^ (8 * m) / (1 + t ^ 4))
          MeasureTheory.volume 0 1 :=
        ContinuousOn.intervalIntegrable (ContinuousOn.div (by fun_prop) (by fun_prop)
          (fun t _ => by positivity))
      refine intervalIntegral.integral_mono_on (by norm_num) hf
        (Continuous.intervalIntegrable (by fun_prop) _ _) (fun t ht => ?_)
      have h0 : 0 ≤ t := ht.1
      have h1 : t ≤ 1 := ht.2
      have hpow : 0 ≤ t ^ (8 * m) := pow_nonneg h0 _
      have hd_ge1 : 1 ≤ 1 + t ^ 4 := by linarith [pow_nonneg h0 4]
      rw [div_le_iff₀ (by positivity)]
      have h1pt2 : 1 + t ^ 2 ≤ 2 := by nlinarith
      calc (1 + t ^ 2) * t ^ (8 * m) ≤ 2 * t ^ (8 * m) := mul_le_mul_of_nonneg_right h1pt2 hpow
        _ ≤ (2 * t ^ (8 * m)) * (1 + t ^ 4) := le_mul_of_one_le_right (by positivity) hd_ge1
  have hsub := (tendsto_const_nhds (x := Real.pi / (2 * Real.sqrt 2))).sub hrem_zero
  rw [sub_zero] at hsub
  refine hsub.congr (fun m => ?_)
  rw [partial8_eight_mul_integral, integral_mod8_value]

private lemma conjunct3 :
    ∀ χ₈ : DirichletCharacter ℂ 8, χ₈ (-1) = -1 → χ₈ 3 = 1 →
      Tendsto (partialLMod 8 χ₈) atTop (𝓝 ((Real.pi / (2 * Real.sqrt 2) : ℝ) : ℂ)) := by
  intro χ₈ hneg1 h3
  have hblock : Tendsto (fun m : ℕ => partialLMod 8 χ₈ (8 * m)) atTop
      (𝓝 ((Real.pi / (2 * Real.sqrt 2) : ℝ) : ℂ)) := by
    have h1 := (Complex.continuous_ofReal.tendsto (Real.pi / (2 * Real.sqrt 2))).comp
      tendsto_mod8_eight_mul
    refine h1.congr (fun m => (partial8_eight_mul χ₈ hneg1 h3 m).symm)
  exact tendsto_partial_of_block (by norm_num) χ₈ _ hblock

end OMA.S_mo_226067_c2_Proof

theorem OMA.solution : type_of% @OMA.S_mo_226067_c2.main :=
  ⟨OMA.S_mo_226067_c2_Proof.conjunct1,
   OMA.S_mo_226067_c2_Proof.conjunct2,
   OMA.S_mo_226067_c2_Proof.conjunct3⟩
