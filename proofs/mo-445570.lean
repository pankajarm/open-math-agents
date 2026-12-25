import OMAStatements.S_mo_445570

open MeasureTheory OMA.S_mo_445570

private lemma abs_le_of_hasDerivAt_bound {f f' : ℝ → ℝ} {C : ℝ} {n : ℕ}
    (h0 : f 0 = 0)
    (hderiv : ∀ t, HasDerivAt f (f' t) t)
    (hbound : ∀ t, 0 ≤ t → |f' t| ≤ C * t ^ n)
    {x : ℝ} (hx : 0 ≤ x) :
    |f x| ≤ C / (n + 1 : ℝ) * x ^ (n + 1) := by
  have hpow : ∀ t : ℝ, HasDerivAt (fun s => C / (n + 1 : ℝ) * s ^ (n + 1)) (C * t ^ n) t := by
    intro t
    have hd := (hasDerivAt_pow (n + 1) t).const_mul (C / (n + 1 : ℝ))
    have hEq : C / (n + 1 : ℝ) * (↑(n + 1) * t ^ n) = C * t ^ n := by
      have hne : (n + 1 : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp [hne]
    exact hEq ▸ hd
  have h_upper : f x ≤ C / (n + 1 : ℝ) * x ^ (n + 1) := by
    let u : ℝ → ℝ := fun t => C / (n + 1 : ℝ) * t ^ (n + 1) - f t
    have hu_deriv : ∀ t, HasDerivAt u (C * t ^ n - f' t) t := fun t => (hpow t).sub (hderiv t)
    have hu_mono : MonotoneOn u (Set.Ici (0 : ℝ)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact fun t _ => (hu_deriv t).continuousAt.continuousWithinAt
      · exact fun t _ => (hu_deriv t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [(hu_deriv t).deriv]
        have hb := (abs_le.mp (hbound t (interior_subset ht))).2
        linarith
    have hle := hu_mono (le_refl (0 : ℝ)) hx hx
    simp only [u, h0, zero_pow (Nat.succ_ne_zero n), mul_zero, sub_zero] at hle
    linarith
  have h_lower : -(C / (n + 1 : ℝ) * x ^ (n + 1)) ≤ f x := by
    let v : ℝ → ℝ := fun t => C / (n + 1 : ℝ) * t ^ (n + 1) + f t
    have hv_deriv : ∀ t, HasDerivAt v (C * t ^ n + f' t) t := fun t => (hpow t).add (hderiv t)
    have hv_mono : MonotoneOn v (Set.Ici (0 : ℝ)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact fun t _ => (hv_deriv t).continuousAt.continuousWithinAt
      · exact fun t _ => (hv_deriv t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [(hv_deriv t).deriv]
        have hb := (abs_le.mp (hbound t (interior_subset ht))).1
        linarith
    have hle := hv_mono (le_refl (0 : ℝ)) hx hx
    simp only [v, h0, zero_pow (Nat.succ_ne_zero n), mul_zero, add_zero] at hle
    linarith
  exact abs_le.mpr ⟨h_lower, h_upper⟩

private lemma taylor_capped_bound_nonneg {φ : ℝ → ℝ} {M₂ M₃ : ℝ}
    (hφ : ContDiff ℝ 3 φ)
    (h2 : ∀ u, |iteratedDeriv 2 φ u| ≤ M₂)
    (h3 : ∀ u, |iteratedDeriv 3 φ u| ≤ M₃)
    {x : ℝ} (hx : 0 ≤ x) :
    |φ x - φ 0 - deriv φ 0 * x - iteratedDeriv 2 φ 0 / 2 * x ^ 2| ≤
      min (M₂ * x ^ 2) (M₃ / 6 * x ^ 3) := by
  have hd0 : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hd1 : Differentiable ℝ (deriv φ) := by
    simpa [iteratedDeriv_one] using hφ.differentiable_iteratedDeriv 1 (by norm_num)
  have hd2 : Differentiable ℝ (iteratedDeriv 2 φ) :=
    hφ.differentiable_iteratedDeriv 2 (by norm_num)
  have hiter2 : ∀ t, HasDerivAt (deriv φ) (iteratedDeriv 2 φ t) t := by
    intro t
    have h := (hd1 t).hasDerivAt
    rwa [show deriv (deriv φ) t = iteratedDeriv 2 φ t by
      rw [iteratedDeriv_succ, iteratedDeriv_one]] at h
  have hiter3 : ∀ t, HasDerivAt (iteratedDeriv 2 φ) (iteratedDeriv 3 φ t) t := by
    intro t
    have h := (hd2 t).hasDerivAt
    rwa [(congrFun (iteratedDeriv_succ (n := 2) (f := φ)) t).symm] at h
  apply le_min
  · have h_d1_bound : ∀ t, 0 ≤ t → |deriv φ t - deriv φ 0| ≤ M₂ * t := by
      intro t ht
      have hb := abs_le_of_hasDerivAt_bound (f := fun s => deriv φ s - deriv φ 0)
        (f' := iteratedDeriv 2 φ) (C := M₂) (n := 0) (sub_self _)
        (fun s => (hiter2 s).sub_const _)
        (fun s _ => by simpa using h2 s) ht
      simpa using hb
    have h_g1_bound : |φ x - φ 0 - deriv φ 0 * x| ≤ M₂ / 2 * x ^ 2 := by
      have hb := abs_le_of_hasDerivAt_bound (f := fun s => φ s - φ 0 - deriv φ 0 * s)
        (f' := fun s => deriv φ s - deriv φ 0) (C := M₂) (n := 1) (by ring)
        (fun s => by
          have h1 := ((hd0 s).hasDerivAt.sub_const (φ 0)).sub
            ((hasDerivAt_id s).const_mul (deriv φ 0))
          rw [mul_one] at h1
          exact h1)
        (fun s hs => by simpa using h_d1_bound s hs) hx
      simpa [show (1 + 1 : ℝ) = 2 by norm_num] using hb
    have h_quad_bound : |iteratedDeriv 2 φ 0 / 2 * x ^ 2| ≤ M₂ / 2 * x ^ 2 := by
      rw [abs_mul, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_nonneg (sq_nonneg x)]
      have := h2 0
      nlinarith [sq_nonneg x]
    have htri := abs_sub (φ x - φ 0 - deriv φ 0 * x) (iteratedDeriv 2 φ 0 / 2 * x ^ 2)
    linarith
  · have h_d2_bound : ∀ t, 0 ≤ t → |iteratedDeriv 2 φ t - iteratedDeriv 2 φ 0| ≤ M₃ * t := by
      intro t ht
      have hb := abs_le_of_hasDerivAt_bound
        (f := fun s => iteratedDeriv 2 φ s - iteratedDeriv 2 φ 0)
        (f' := iteratedDeriv 3 φ) (C := M₃) (n := 0) (sub_self _)
        (fun s => (hiter3 s).sub_const _)
        (fun s _ => by simpa using h3 s) ht
      simpa using hb
    have h_g2'_bound : ∀ t, 0 ≤ t →
        |deriv φ t - deriv φ 0 - iteratedDeriv 2 φ 0 * t| ≤ (M₃ / 2) * t ^ 2 := by
      intro t ht
      have hb := abs_le_of_hasDerivAt_bound
        (f := fun s => deriv φ s - deriv φ 0 - iteratedDeriv 2 φ 0 * s)
        (f' := fun s => iteratedDeriv 2 φ s - iteratedDeriv 2 φ 0)
        (C := M₃) (n := 1) (by ring)
        (fun s => by
          have h1 := ((hiter2 s).sub_const (deriv φ 0)).sub
            ((hasDerivAt_id s).const_mul (iteratedDeriv 2 φ 0))
          rw [mul_one] at h1
          exact h1)
        (fun s hs => by simpa using h_d2_bound s hs) ht
      simpa [show (1 + 1 : ℝ) = 2 by norm_num] using hb
    have h_g2_bound :
        |φ x - φ 0 - deriv φ 0 * x - iteratedDeriv 2 φ 0 / 2 * x ^ 2| ≤
          (M₃ / 2) / 3 * x ^ 3 := by
      have hb := abs_le_of_hasDerivAt_bound
        (f := fun s => φ s - φ 0 - deriv φ 0 * s - iteratedDeriv 2 φ 0 / 2 * s ^ 2)
        (f' := fun s => deriv φ s - deriv φ 0 - iteratedDeriv 2 φ 0 * s)
        (C := M₃ / 2) (n := 2) (by ring)
        (fun s => by
          have hpow2 : HasDerivAt (fun t => iteratedDeriv 2 φ 0 / 2 * t ^ 2)
              (iteratedDeriv 2 φ 0 * s) s := by
            have h := (hasDerivAt_pow 2 s).const_mul (iteratedDeriv 2 φ 0 / 2)
            have heq : iteratedDeriv 2 φ 0 / 2 * (((2 : ℕ) : ℝ) * s ^ (2 - 1)) =
                iteratedDeriv 2 φ 0 * s := by
              norm_num; ring
            rwa [heq] at h
          have h1 := (((hd0 s).hasDerivAt.sub_const (φ 0)).sub
            ((hasDerivAt_id s).const_mul (deriv φ 0))).sub hpow2
          rw [mul_one] at h1
          exact h1)
        (fun s hs => by simpa using h_g2'_bound s hs) hx
      simpa [show (2 + 1 : ℝ) = 3 by norm_num] using hb
    linarith

private lemma taylor_capped_bound {φ : ℝ → ℝ} {M₂ M₃ : ℝ}
    (hφ : ContDiff ℝ 3 φ)
    (h2 : ∀ u, |iteratedDeriv 2 φ u| ≤ M₂)
    (h3 : ∀ u, |iteratedDeriv 3 φ u| ≤ M₃)
    (x : ℝ) :
    |φ x - φ 0 - deriv φ 0 * x - iteratedDeriv 2 φ 0 / 2 * x ^ 2| ≤
      min (M₂ * x ^ 2) (M₃ / 6 * |x| ^ 3) := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    exact taylor_capped_bound_nonneg hφ h2 h3 hx
  · let ψ : ℝ → ℝ := fun t => φ (-t)
    have hψ : ContDiff ℝ 3 ψ := hφ.comp contDiff_neg
    have hd0 : Differentiable ℝ φ := hφ.differentiable (by norm_num)
    have hd1 : Differentiable ℝ (deriv φ) := by
      simpa [iteratedDeriv_one] using hφ.differentiable_iteratedDeriv 1 (by norm_num)
    have hd2 : Differentiable ℝ (iteratedDeriv 2 φ) :=
      hφ.differentiable_iteratedDeriv 2 (by norm_num)
    have hψ1 : deriv ψ = fun t => -deriv φ (-t) := by
      funext t
      have h : HasDerivAt ψ (-deriv φ (-t)) t := by
        have h0 := (hd0 (-t)).hasDerivAt.comp t (hasDerivAt_neg t)
        rw [mul_neg_one] at h0
        exact h0
      exact h.deriv
    have hψ2 : iteratedDeriv 2 ψ = fun t => iteratedDeriv 2 φ (-t) := by
      funext t
      rw [iteratedDeriv_succ, iteratedDeriv_one, hψ1]
      have h1 : HasDerivAt (fun s => deriv φ (-s)) (-iteratedDeriv 2 φ (-t)) t := by
        have h0 := (hd1 (-t)).hasDerivAt.comp t (hasDerivAt_neg t)
        rw [show deriv (deriv φ) (-t) = iteratedDeriv 2 φ (-t) by
          rw [iteratedDeriv_succ, iteratedDeriv_one], mul_neg_one] at h0
        exact h0
      have h2 : HasDerivAt (fun s => -deriv φ (-s)) (iteratedDeriv 2 φ (-t)) t := by
        have hneg := h1.neg
        rw [neg_neg] at hneg
        exact hneg
      exact h2.deriv
    have hψ3 : iteratedDeriv 3 ψ = fun t => -iteratedDeriv 3 φ (-t) := by
      funext t
      rw [iteratedDeriv_succ, hψ2]
      have h : HasDerivAt (fun s => iteratedDeriv 2 φ (-s)) (-iteratedDeriv 3 φ (-t)) t := by
        have h0 := (hd2 (-t)).hasDerivAt.comp t (hasDerivAt_neg t)
        rw [(congrFun (iteratedDeriv_succ (n := 2) (f := φ)) (-t)).symm, mul_neg_one] at h0
        exact h0
      exact h.deriv
    have hψ_bound := taylor_capped_bound_nonneg hψ
      (fun u => by rw [hψ2]; exact h2 (-u))
      (fun u => by rw [hψ3, abs_neg]; exact h3 (-u))
      (neg_nonneg.mpr hx)
    have hLHS :
        ψ (-x) - ψ 0 - deriv ψ 0 * (-x) - iteratedDeriv 2 ψ 0 / 2 * (-x) ^ 2 =
          φ x - φ 0 - deriv φ 0 * x - iteratedDeriv 2 φ 0 / 2 * x ^ 2 := by
      simp only [ψ, hψ1, hψ2, neg_neg, neg_zero]
      ring
    rw [hLHS, neg_sq, show -x = |x| by rw [abs_of_nonpos hx]] at hψ_bound
    exact hψ_bound

private lemma polygonalPath_hybrid_eq {m : ℕ} {Ω Ω' : Type*} (v : Fin m → ℝ)
    (X : Fin m → Ω → ℝ) (Z : Fin m → Ω' → ℝ) (k : Fin m) (p : Ω × Ω') (u : ℝ) :
    polygonalPath v (hybrid X Z k p u) =
      fun s => polygonalPath v (hybrid X Z k p 0) s + u * cellRamp v k s := by
  funext s
  unfold polygonalPath
  have hterm : ∀ j : Fin m,
      hybrid X Z k p u j * cellRamp v j s =
        hybrid X Z k p 0 j * cellRamp v j s + if j = k then u * cellRamp v k s else 0 := by
    intro j
    unfold hybrid
    by_cases hlt : j.val < k.val
    · have hne : j ≠ k := fun h => by subst h; exact lt_irrefl _ hlt
      simp [hlt, hne]
    · by_cases heq : j = k
      · subst heq
        simp
      · simp [hlt, heq]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private lemma stepFun_eq_shift {m : ℕ} {Ω Ω' : Type*} (F : (ℝ → ℝ) → ℝ) (v : Fin m → ℝ)
    (X : Fin m → Ω → ℝ) (Z : Fin m → Ω' → ℝ) (k : Fin m) (p : Ω × Ω') :
    stepFun F v X Z k p =
      fun u => F (fun s => polygonalPath v (hybrid X Z k p 0) s + u * cellRamp v k s) := by
  funext u
  unfold stepFun
  rw [polygonalPath_hybrid_eq]

private lemma integral_fst_prod {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (f : Ω → ℝ) :
    ∫ p : Ω × Ω', f p.1 ∂(P.prod Q) = ∫ ω, f ω ∂P := by
  have h := MeasureTheory.integral_prod_mul (μ := P) (ν := Q) f (fun _ : Ω' => (1 : ℝ))
  simp only [mul_one, integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
    smul_eq_mul] at h
  exact h

private lemma integral_snd_prod {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (g : Ω' → ℝ) :
    ∫ p : Ω × Ω', g p.2 ∂(P.prod Q) = ∫ ω', g ω' ∂Q := by
  have h := MeasureTheory.integral_prod_mul (μ := P) (ν := Q) (fun _ : Ω => (1 : ℝ)) g
  simp only [one_mul, integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
    smul_eq_mul] at h
  exact h

private lemma integrable_fst_prod {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f : Ω → ℝ} (hf : Integrable f P) :
    Integrable (fun p : Ω × Ω' => f p.1) (P.prod Q) := by
  simpa only [mul_one] using hf.mul_prod (integrable_const (1 : ℝ) (μ := Q))

private lemma integrable_snd_prod {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {g : Ω' → ℝ} (hg : Integrable g Q) :
    Integrable (fun p : Ω × Ω' => g p.2) (P.prod Q) := by
  simpa only [one_mul] using (integrable_const (1 : ℝ) (μ := P)).mul_prod hg

private lemma telescope_stepFun {m : ℕ} {Ω Ω' : Type*} (F : (ℝ → ℝ) → ℝ) (v : Fin m → ℝ)
    (X : Fin m → Ω → ℝ) (Z : Fin m → Ω' → ℝ) (p : Ω × Ω') :
    F (polygonalPath v (fun j => X j p.1)) - F (polygonalPath v (fun j => Z j p.2)) =
      ∑ k : Fin m, (stepFun F v X Z k p (X k p.1) - stepFun F v X Z k p (Z k p.2)) := by
  let W : ℕ → Fin m → ℝ := fun r j => if j.val < r then X j p.1 else Z j p.2
  have hW0 : W 0 = fun j => Z j p.2 := by
    funext j
    simp [W]
  have hWm : W m = fun j => X j p.1 := by
    funext j
    simp [W, j.isLt]
  have hXeq : ∀ k : Fin m, hybrid X Z k p (X k p.1) = W (k.val + 1) := by
    intro k
    funext j
    unfold hybrid
    simp only [W]
    by_cases hlt : j.val < k.val
    · have hlt1 : j.val < k.val + 1 := Nat.lt_succ_of_lt hlt
      simp [hlt, hlt1]
    · by_cases heq : j = k
      · subst heq
        simp
      · have hne : j.val ≠ k.val := fun h => heq (Fin.ext h)
        have hnot1 : ¬ j.val < k.val + 1 := by omega
        simp [hlt, heq, hnot1]
  have hZeq : ∀ k : Fin m, hybrid X Z k p (Z k p.2) = W k.val := by
    intro k
    funext j
    unfold hybrid
    simp only [W]
    by_cases hlt : j.val < k.val
    · simp [hlt]
    · by_cases heq : j = k
      · subst heq
        simp
      · simp [hlt, heq]
  have hstep :
      ∑ k : Fin m, (stepFun F v X Z k p (X k p.1) - stepFun F v X Z k p (Z k p.2)) =
        ∑ k : Fin m, (F (polygonalPath v (W (k.val + 1))) - F (polygonalPath v (W k.val))) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold stepFun
    rw [hXeq k, hZeq k]
  rw [hstep, Fin.sum_univ_eq_sum_range
    (fun r => F (polygonalPath v (W (r + 1))) - F (polygonalPath v (W r))),
    Finset.sum_range_sub (fun r => F (polygonalPath v (W r))), hWm, hW0]

theorem OMA.solution : type_of% @OMA.S_mo_445570.main := by
  intro Ω Ω' _ _ P Q _ _ m v X Z B osc F M₂ M₃ δ
    hM₂ hM₃ hSmooth hD2Bound hD3Bound h2Diff
    hIntX hIntZ hIntB hIntSX hIntSZ hIntS0
    hIntD1X hIntD1Z hIntD2X hIntD2Z hIntMinX hIntMinZ
    hMom1X hMom1Z hMom2 hRefl hIntRefl hOscNN hOscBound hIntOsc
  have hPart1 :
      |∫ ω, F (polygonalPath v (fun j => X j ω)) ∂P - ∫ ω', F (B ω') ∂Q| ≤
        (M₂ / 2) * ∑ k : Fin m, δ k +
        ∑ k : Fin m,
          (∫ ω, min (M₂ * (X k ω) ^ 2) (M₃ / 6 * |X k ω| ^ 3) ∂P +
            ∫ ω', min (M₂ * (Z k ω') ^ 2) (M₃ / 6 * |Z k ω'| ^ 3) ∂Q) +
        (M₂ / 2) * ∫ ω', (osc ω') ^ 2 ∂Q := by
    have hTeleInt :
        ∫ ω, F (polygonalPath v (fun j => X j ω)) ∂P -
          ∫ ω', F (polygonalPath v (fun j => Z j ω')) ∂Q =
        ∑ k : Fin m,
          ∫ p, (stepFun F v X Z k p (X k p.1) - stepFun F v X Z k p (Z k p.2)) ∂(P.prod Q) := by
      rw [← integral_fst_prod P Q (fun ω => F (polygonalPath v (fun j => X j ω))),
        ← integral_snd_prod P Q (fun ω' => F (polygonalPath v (fun j => Z j ω'))),
        ← integral_sub (integrable_fst_prod P Q hIntX) (integrable_snd_prod P Q hIntZ)]
      have hfun :
          (fun p : Ω × Ω' =>
            F (polygonalPath v (fun j => X j p.1)) - F (polygonalPath v (fun j => Z j p.2))) =
          fun p =>
            ∑ k : Fin m, (stepFun F v X Z k p (X k p.1) - stepFun F v X Z k p (Z k p.2)) :=
        funext fun p => telescope_stepFun F v X Z p
      rw [hfun, integral_finsetSum]
      intro k _
      exact (hIntSX k).sub (hIntSZ k)
    have hStepBound : ∀ k : Fin m,
        |∫ p, (stepFun F v X Z k p (X k p.1) - stepFun F v X Z k p (Z k p.2)) ∂(P.prod Q)| ≤
          (M₂ / 2) * δ k +
          (∫ ω, min (M₂ * (X k ω) ^ 2) (M₃ / 6 * |X k ω| ^ 3) ∂P +
            ∫ ω', min (M₂ * (Z k ω') ^ 2) (M₃ / 6 * |Z k ω'| ^ 3) ∂Q) := by
      intro k
      let R_X : Ω × Ω' → ℝ := fun p =>
        stepFun F v X Z k p (X k p.1) - stepFun F v X Z k p 0 -
          deriv (stepFun F v X Z k p) 0 * X k p.1 -
          iteratedDeriv 2 (stepFun F v X Z k p) 0 / 2 * (X k p.1) ^ 2
      let R_Z : Ω × Ω' → ℝ := fun p =>
        stepFun F v X Z k p (Z k p.2) - stepFun F v X Z k p 0 -
          deriv (stepFun F v X Z k p) 0 * Z k p.2 -
          iteratedDeriv 2 (stepFun F v X Z k p) 0 / 2 * (Z k p.2) ^ 2
      have hIntRX : Integrable R_X (P.prod Q) :=
        (((hIntSX k).sub (hIntS0 k)).sub (hIntD1X k)).sub (hIntD2X k)
      have hIntRZ : Integrable R_Z (P.prod Q) :=
        (((hIntSZ k).sub (hIntS0 k)).sub (hIntD1Z k)).sub (hIntD2Z k)
      have hSplit :
          (fun p => stepFun F v X Z k p (X k p.1) - stepFun F v X Z k p (Z k p.2)) =
          fun p =>
            ((deriv (stepFun F v X Z k p) 0 * X k p.1 -
              deriv (stepFun F v X Z k p) 0 * Z k p.2) +
             (iteratedDeriv 2 (stepFun F v X Z k p) 0 / 2 * (X k p.1) ^ 2 -
              iteratedDeriv 2 (stepFun F v X Z k p) 0 / 2 * (Z k p.2) ^ 2)) +
            (R_X p - R_Z p) := by
        funext p
        dsimp only [R_X, R_Z]
        ring
      have hIntD1 : Integrable (fun p =>
          deriv (stepFun F v X Z k p) 0 * X k p.1 -
            deriv (stepFun F v X Z k p) 0 * Z k p.2) (P.prod Q) :=
        (hIntD1X k).sub (hIntD1Z k)
      have hIntD2 : Integrable (fun p =>
          iteratedDeriv 2 (stepFun F v X Z k p) 0 / 2 * (X k p.1) ^ 2 -
            iteratedDeriv 2 (stepFun F v X Z k p) 0 / 2 * (Z k p.2) ^ 2) (P.prod Q) :=
        (hIntD2X k).sub (hIntD2Z k)
      have hIntD12 : Integrable (fun p =>
          (deriv (stepFun F v X Z k p) 0 * X k p.1 -
            deriv (stepFun F v X Z k p) 0 * Z k p.2) +
          (iteratedDeriv 2 (stepFun F v X Z k p) 0 / 2 * (X k p.1) ^ 2 -
            iteratedDeriv 2 (stepFun F v X Z k p) 0 / 2 * (Z k p.2) ^ 2)) (P.prod Q) :=
        hIntD1.add hIntD2
      have hIntR : Integrable (fun p => R_X p - R_Z p) (P.prod Q) :=
        hIntRX.sub hIntRZ
      have hIntSplit :
          ∫ p, (stepFun F v X Z k p (X k p.1) - stepFun F v X Z k p (Z k p.2)) ∂(P.prod Q) =
            (∫ p, iteratedDeriv 2 (stepFun F v X Z k p) 0 / 2 * (X k p.1) ^ 2 ∂(P.prod Q) -
             ∫ p, iteratedDeriv 2 (stepFun F v X Z k p) 0 / 2 * (Z k p.2) ^ 2 ∂(P.prod Q)) +
            (∫ p, R_X p ∂(P.prod Q) - ∫ p, R_Z p ∂(P.prod Q)) := by
        rw [hSplit,
          integral_add hIntD12 hIntR,
          integral_add hIntD1 hIntD2,
          integral_sub (hIntD1X k) (hIntD1Z k),
          integral_sub (hIntD2X k) (hIntD2Z k),
          integral_sub hIntRX hIntRZ,
          hMom1X k, hMom1Z k, sub_self, zero_add]
      have hQuadTerm :
          |∫ p, iteratedDeriv 2 (stepFun F v X Z k p) 0 / 2 * (X k p.1) ^ 2 ∂(P.prod Q) -
           ∫ p, iteratedDeriv 2 (stepFun F v X Z k p) 0 / 2 * (Z k p.2) ^ 2 ∂(P.prod Q)| ≤
          (M₂ / 2) * δ k := by
        have hEqX :
            ∫ p, iteratedDeriv 2 (stepFun F v X Z k p) 0 / 2 * (X k p.1) ^ 2 ∂(P.prod Q) =
              (1 / 2 : ℝ) *
                ∫ p, iteratedDeriv 2 (stepFun F v X Z k p) 0 * (X k p.1) ^ 2 ∂(P.prod Q) := by
          rw [← integral_const_mul]
          congr 1; funext p; ring
        have hEqZ :
            ∫ p, iteratedDeriv 2 (stepFun F v X Z k p) 0 / 2 * (Z k p.2) ^ 2 ∂(P.prod Q) =
              (1 / 2 : ℝ) *
                ∫ p, iteratedDeriv 2 (stepFun F v X Z k p) 0 * (Z k p.2) ^ 2 ∂(P.prod Q) := by
          rw [← integral_const_mul]
          congr 1; funext p; ring
        rw [hEqX, hEqZ, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        have := hMom2 k
        linarith
      have hRX_bound :
          |∫ p, R_X p ∂(P.prod Q)| ≤
            ∫ ω, min (M₂ * (X k ω) ^ 2) (M₃ / 6 * |X k ω| ^ 3) ∂P := by
        calc
          |∫ p, R_X p ∂(P.prod Q)|
              ≤ ∫ p, |R_X p| ∂(P.prod Q) := abs_integral_le_integral_abs
          _ ≤ ∫ p, min (M₂ * (X k p.1) ^ 2) (M₃ / 6 * |X k p.1| ^ 3) ∂(P.prod Q) := by
            refine integral_mono hIntRX.abs (integrable_fst_prod P Q (hIntMinX k)) fun p => ?_
            have hsf := stepFun_eq_shift F v X Z k p
            have hsm : ContDiff ℝ 3 (stepFun F v X Z k p) := by
              rw [hsf]; exact hSmooth _ k
            have h2b : ∀ u, |iteratedDeriv 2 (stepFun F v X Z k p) u| ≤ M₂ := by
              intro u; rw [hsf]; exact hD2Bound _ k u
            have h3b : ∀ u, |iteratedDeriv 3 (stepFun F v X Z k p) u| ≤ M₃ := by
              intro u; rw [hsf]; exact hD3Bound _ k u
            exact taylor_capped_bound hsm h2b h3b (X k p.1)
          _ = ∫ ω, min (M₂ * (X k ω) ^ 2) (M₃ / 6 * |X k ω| ^ 3) ∂P :=
            integral_fst_prod P Q (fun ω => min (M₂ * (X k ω) ^ 2) (M₃ / 6 * |X k ω| ^ 3))
      have hRZ_bound :
          |∫ p, R_Z p ∂(P.prod Q)| ≤
            ∫ ω', min (M₂ * (Z k ω') ^ 2) (M₃ / 6 * |Z k ω'| ^ 3) ∂Q := by
        calc
          |∫ p, R_Z p ∂(P.prod Q)|
              ≤ ∫ p, |R_Z p| ∂(P.prod Q) := abs_integral_le_integral_abs
          _ ≤ ∫ p, min (M₂ * (Z k p.2) ^ 2) (M₃ / 6 * |Z k p.2| ^ 3) ∂(P.prod Q) := by
            refine integral_mono hIntRZ.abs (integrable_snd_prod P Q (hIntMinZ k)) fun p => ?_
            have hsf := stepFun_eq_shift F v X Z k p
            have hsm : ContDiff ℝ 3 (stepFun F v X Z k p) := by
              rw [hsf]; exact hSmooth _ k
            have h2b : ∀ u, |iteratedDeriv 2 (stepFun F v X Z k p) u| ≤ M₂ := by
              intro u; rw [hsf]; exact hD2Bound _ k u
            have h3b : ∀ u, |iteratedDeriv 3 (stepFun F v X Z k p) u| ≤ M₃ := by
              intro u; rw [hsf]; exact hD3Bound _ k u
            exact taylor_capped_bound hsm h2b h3b (Z k p.2)
          _ = ∫ ω', min (M₂ * (Z k ω') ^ 2) (M₃ / 6 * |Z k ω'| ^ 3) ∂Q :=
            integral_snd_prod P Q (fun ω' => min (M₂ * (Z k ω') ^ 2) (M₃ / 6 * |Z k ω'| ^ 3))
      rw [hIntSplit]
      have h1 := abs_add_le
        (∫ p, iteratedDeriv 2 (stepFun F v X Z k p) 0 / 2 * (X k p.1) ^ 2 ∂(P.prod Q) -
         ∫ p, iteratedDeriv 2 (stepFun F v X Z k p) 0 / 2 * (Z k p.2) ^ 2 ∂(P.prod Q))
        (∫ p, R_X p ∂(P.prod Q) - ∫ p, R_Z p ∂(P.prod Q))
      have h2 := abs_sub (∫ p, R_X p ∂(P.prod Q)) (∫ p, R_Z p ∂(P.prod Q))
      linarith
    have hSkelBound :
        |∫ ω, F (polygonalPath v (fun j => X j ω)) ∂P -
          ∫ ω', F (polygonalPath v (fun j => Z j ω')) ∂Q| ≤
        (M₂ / 2) * ∑ k : Fin m, δ k +
        ∑ k : Fin m,
          (∫ ω, min (M₂ * (X k ω) ^ 2) (M₃ / 6 * |X k ω| ^ 3) ∂P +
            ∫ ω', min (M₂ * (Z k ω') ^ 2) (M₃ / 6 * |Z k ω'| ^ 3) ∂Q) := by
      rw [hTeleInt]
      calc
        |∑ k : Fin m,
            ∫ p, (stepFun F v X Z k p (X k p.1) - stepFun F v X Z k p (Z k p.2)) ∂(P.prod Q)|
            ≤ ∑ k : Fin m,
                |∫ p, (stepFun F v X Z k p (X k p.1) -
                  stepFun F v X Z k p (Z k p.2)) ∂(P.prod Q)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k : Fin m,
              ((M₂ / 2) * δ k +
                (∫ ω, min (M₂ * (X k ω) ^ 2) (M₃ / 6 * |X k ω| ^ 3) ∂P +
                  ∫ ω', min (M₂ * (Z k ω') ^ 2) (M₃ / 6 * |Z k ω'| ^ 3) ∂Q)) :=
          Finset.sum_le_sum fun k _ => hStepBound k
        _ = (M₂ / 2) * ∑ k : Fin m, δ k +
            ∑ k : Fin m,
              (∫ ω, min (M₂ * (X k ω) ^ 2) (M₃ / 6 * |X k ω| ^ 3) ∂P +
                ∫ ω', min (M₂ * (Z k ω') ^ 2) (M₃ / 6 * |Z k ω'| ^ 3) ∂Q) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
    have hBridgeBound :
        |∫ ω', F (polygonalPath v (fun j => Z j ω')) ∂Q - ∫ ω', F (B ω') ∂Q| ≤
          (M₂ / 2) * ∫ ω', (osc ω') ^ 2 ∂Q := by
      let D : Ω' → ℝ := fun ω' =>
        F (B ω') + F (fun s => 2 * polygonalPath v (fun j => Z j ω') s - B ω' s) -
          2 * F (polygonalPath v (fun j => Z j ω'))
      have hIntBR : Integrable (fun ω' =>
          F (B ω') + F (fun s => 2 * polygonalPath v (fun j => Z j ω') s - B ω' s)) Q :=
        hIntB.add hIntRefl
      have hInt2Z : Integrable (fun ω' => 2 * F (polygonalPath v (fun j => Z j ω'))) Q :=
        hIntZ.const_mul 2
      have hIntD : Integrable D Q := hIntBR.sub hInt2Z
      have hDInt :
          ∫ ω', D ω' ∂Q =
            2 * (∫ ω', F (B ω') ∂Q - ∫ ω', F (polygonalPath v (fun j => Z j ω')) ∂Q) := by
        dsimp only [D]
        rw [integral_sub hIntBR hInt2Z, integral_add hIntB hIntRefl, integral_const_mul, hRefl]
        ring
      have hDPoint : ∀ ω', |D ω'| ≤ M₂ * (osc ω') ^ 2 := by
        intro ω'
        have h := h2Diff (polygonalPath v (fun j => Z j ω'))
          (fun s => B ω' s - polygonalPath v (fun j => Z j ω') s)
          (osc ω') (hOscNN ω') (fun s hs => hOscBound ω' s hs)
        have h1 : (fun s => polygonalPath v (fun j => Z j ω') s +
            (B ω' s - polygonalPath v (fun j => Z j ω') s)) = B ω' := by
          funext s; ring
        have h2 : (fun s => polygonalPath v (fun j => Z j ω') s -
            (B ω' s - polygonalPath v (fun j => Z j ω') s)) =
            fun s => 2 * polygonalPath v (fun j => Z j ω') s - B ω' s := by
          funext s; ring
        rw [h1, h2] at h
        exact h
      have h2Bound :
          2 * |∫ ω', F (polygonalPath v (fun j => Z j ω')) ∂Q - ∫ ω', F (B ω') ∂Q| ≤
            M₂ * ∫ ω', (osc ω') ^ 2 ∂Q := by
        calc
          2 * |∫ ω', F (polygonalPath v (fun j => Z j ω')) ∂Q - ∫ ω', F (B ω') ∂Q|
              = |2 * (∫ ω', F (B ω') ∂Q - ∫ ω', F (polygonalPath v (fun j => Z j ω')) ∂Q)| := by
            rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_sub_comm]
          _ = |∫ ω', D ω' ∂Q| := by rw [hDInt]
          _ ≤ ∫ ω', |D ω'| ∂Q := abs_integral_le_integral_abs
          _ ≤ ∫ ω', M₂ * (osc ω') ^ 2 ∂Q :=
            integral_mono hIntD.abs (hIntOsc.const_mul M₂) hDPoint
          _ = M₂ * ∫ ω', (osc ω') ^ 2 ∂Q := integral_const_mul _ _
      linarith
    have hTri := abs_sub_le
      (∫ ω, F (polygonalPath v (fun j => X j ω)) ∂P)
      (∫ ω', F (polygonalPath v (fun j => Z j ω')) ∂Q)
      (∫ ω', F (B ω') ∂Q)
    linarith
  refine ⟨hPart1, ?_⟩
  intro η B₃ G₃ C_R hm hCR hδ hIntX3 hIntZ3 hX3 hZ3 hOsc2
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hsqrt_le : Real.sqrt (m : ℝ) ≤ (m : ℝ) :=
    Real.sqrt_le_iff.mpr ⟨le_of_lt hm_pos, by nlinarith⟩
  have hTerm1 : (M₂ / 2) * ∑ k : Fin m, δ k ≤ (M₂ / 2) * η :=
    mul_le_mul_of_nonneg_left hδ (by linarith)
  have hTerm2 :
      ∑ k : Fin m,
        (∫ ω, min (M₂ * (X k ω) ^ 2) (M₃ / 6 * |X k ω| ^ 3) ∂P +
          ∫ ω', min (M₂ * (Z k ω') ^ 2) (M₃ / 6 * |Z k ω'| ^ 3) ∂Q) ≤
      (M₃ * (B₃ + G₃) / 6) / Real.sqrt (m : ℝ) := by
    have hEach : ∀ k : Fin m,
        ∫ ω, min (M₂ * (X k ω) ^ 2) (M₃ / 6 * |X k ω| ^ 3) ∂P +
          ∫ ω', min (M₂ * (Z k ω') ^ 2) (M₃ / 6 * |Z k ω'| ^ 3) ∂Q ≤
        (M₃ / 6) * (B₃ / ((m : ℝ) * Real.sqrt (m : ℝ))) +
          (M₃ / 6) * (G₃ / ((m : ℝ) * Real.sqrt (m : ℝ))) := by
      intro k
      have hX_le :
          ∫ ω, min (M₂ * (X k ω) ^ 2) (M₃ / 6 * |X k ω| ^ 3) ∂P ≤
            (M₃ / 6) * (B₃ / ((m : ℝ) * Real.sqrt (m : ℝ))) := by
        calc
          ∫ ω, min (M₂ * (X k ω) ^ 2) (M₃ / 6 * |X k ω| ^ 3) ∂P
              ≤ ∫ ω, M₃ / 6 * |X k ω| ^ 3 ∂P :=
            integral_mono (hIntMinX k) ((hIntX3 k).const_mul (M₃ / 6)) (fun _ => min_le_right _ _)
          _ = (M₃ / 6) * ∫ ω, |X k ω| ^ 3 ∂P := integral_const_mul _ _
          _ ≤ (M₃ / 6) * (B₃ / ((m : ℝ) * Real.sqrt (m : ℝ))) :=
            mul_le_mul_of_nonneg_left (hX3 k) (by linarith)
      have hZ_le :
          ∫ ω', min (M₂ * (Z k ω') ^ 2) (M₃ / 6 * |Z k ω'| ^ 3) ∂Q ≤
            (M₃ / 6) * (G₃ / ((m : ℝ) * Real.sqrt (m : ℝ))) := by
        calc
          ∫ ω', min (M₂ * (Z k ω') ^ 2) (M₃ / 6 * |Z k ω'| ^ 3) ∂Q
              ≤ ∫ ω', M₃ / 6 * |Z k ω'| ^ 3 ∂Q :=
            integral_mono (hIntMinZ k) ((hIntZ3 k).const_mul (M₃ / 6)) (fun _ => min_le_right _ _)
          _ = (M₃ / 6) * ∫ ω', |Z k ω'| ^ 3 ∂Q := integral_const_mul _ _
          _ ≤ (M₃ / 6) * (G₃ / ((m : ℝ) * Real.sqrt (m : ℝ))) :=
            mul_le_mul_of_nonneg_left (hZ3 k) (by linarith)
      linarith
    calc
      ∑ k : Fin m,
          (∫ ω, min (M₂ * (X k ω) ^ 2) (M₃ / 6 * |X k ω| ^ 3) ∂P +
            ∫ ω', min (M₂ * (Z k ω') ^ 2) (M₃ / 6 * |Z k ω'| ^ 3) ∂Q)
          ≤ ∑ _k : Fin m,
              ((M₃ / 6) * (B₃ / ((m : ℝ) * Real.sqrt (m : ℝ))) +
                (M₃ / 6) * (G₃ / ((m : ℝ) * Real.sqrt (m : ℝ)))) :=
        Finset.sum_le_sum fun k _ => hEach k
      _ = (m : ℝ) *
            ((M₃ / 6) * (B₃ / ((m : ℝ) * Real.sqrt (m : ℝ))) +
              (M₃ / 6) * (G₃ / ((m : ℝ) * Real.sqrt (m : ℝ)))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (M₃ * (B₃ + G₃) / 6) / Real.sqrt (m : ℝ) := by
        have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
        have hsq_ne : Real.sqrt (m : ℝ) ≠ 0 := ne_of_gt hsqrt_pos
        field_simp [hm_ne, hsq_ne]
  have hTerm3 :
      (M₂ / 2) * ∫ ω', (osc ω') ^ 2 ∂Q ≤ (M₂ * C_R / 2) / Real.sqrt (m : ℝ) := by
    have hdiv : C_R / (m : ℝ) ≤ C_R / Real.sqrt (m : ℝ) :=
      div_le_div_of_nonneg_left hCR hsqrt_pos hsqrt_le
    calc
      (M₂ / 2) * ∫ ω', (osc ω') ^ 2 ∂Q
          ≤ (M₂ / 2) * (C_R / (m : ℝ)) := mul_le_mul_of_nonneg_left hOsc2 (by linarith)
      _ ≤ (M₂ / 2) * (C_R / Real.sqrt (m : ℝ)) := mul_le_mul_of_nonneg_left hdiv (by linarith)
      _ = (M₂ * C_R / 2) / Real.sqrt (m : ℝ) := by ring
  have hCombine :
      (M₂ / 2) * η + (M₃ * (B₃ + G₃) / 6) / Real.sqrt (m : ℝ) +
        (M₂ * C_R / 2) / Real.sqrt (m : ℝ) =
      (M₂ / 2) * η + (M₃ * (B₃ + G₃) / 6 + M₂ * C_R / 2) / Real.sqrt (m : ℝ) := by
    ring
  linarith
