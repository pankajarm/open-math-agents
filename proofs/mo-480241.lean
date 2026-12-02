import OMAStatements.S_mo_480241
import Mathlib

open MeasureTheory Metric

lemma OMA.S480241_abound {n : ℕ} (a : EuclideanSpace ℝ (Fin n) → ℝ)
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) a (Metric.ball 0 1))
    (hnn : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, 0 ≤ a x) (ha0 : a 0 = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ ≤ 1 / 2 →
      |a x| ≤ M * ‖x‖ ^ 2 ∧ ‖fderiv ℝ a x‖ ≤ M * ‖x‖ := by
  have hcda : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ContDiffAt ℝ (⊤ : ℕ∞) a x :=
    fun x hx => ha.contDiffAt (isOpen_ball.mem_nhds hx)
  have hD1 : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, DifferentiableAt ℝ a x :=
    fun x hx => (hcda x hx).differentiableAt (by simp)
  have hD2 : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      ContDiffAt ℝ 1 (fderiv ℝ a) x :=
    fun x hx => (hcda x hx).fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)
  have hcont : ContinuousOn (fderiv ℝ (fderiv ℝ a)) (closedBall 0 (1 / 2)) := by
    intro x hx
    have hx' : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      rw [mem_closedBall, dist_zero_right] at hx; rw [mem_ball, dist_zero_right]; linarith
    exact ((hD2 x hx').fderiv_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  obtain ⟨M2, hM2⟩ := IsCompact.exists_bound_of_continuousOn (f := fderiv ℝ (fderiv ℝ a)) (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)) hcont
  have hmin : IsLocalMin a 0 := by
    filter_upwards [ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) one_pos] with x hx
    rw [ha0]; exact hnn x hx
  have hDa0 : fderiv ℝ a 0 = 0 := hmin.fderiv_eq_zero
  set M := max M2 0
  have hsub : ∀ z : EuclideanSpace ℝ (Fin n), ‖z‖ ≤ 1 / 2 → z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    intro z hz; rw [mem_ball, dist_zero_right]; linarith
  have hDa : ∀ z : EuclideanSpace ℝ (Fin n), ‖z‖ ≤ 1 / 2 → ‖fderiv ℝ a z‖ ≤ M * ‖z‖ := by
    intro z hz
    have := (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 2)).norm_image_sub_le_of_norm_fderiv_le
      (f := fderiv ℝ a) (C := M)
      (fun y hy => (hD2 y (hsub y (by rwa [mem_closedBall, dist_zero_right] at hy))).differentiableAt
        (by norm_num))
      (fun y hy => (hM2 y hy).trans (le_max_left _ _))
      (mem_closedBall_self (by norm_num)) (by rwa [mem_closedBall, dist_zero_right])
    simpa [hDa0] using this
  refine ⟨M, le_max_right _ _, fun x hx => ⟨?_, hDa x hx⟩⟩
  have := (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) ‖x‖).norm_image_sub_le_of_norm_fderiv_le
    (f := a) (C := M * ‖x‖)
    (fun y hy => hD1 y (hsub y (by rw [mem_closedBall, dist_zero_right] at hy; linarith)))
    (fun y hy => by
      rw [mem_closedBall, dist_zero_right] at hy
      exact (hDa y (by linarith)).trans (mul_le_mul_of_nonneg_left hy (le_max_right _ _)))
    (mem_closedBall_self (norm_nonneg _)) (by rw [mem_closedBall, dist_zero_right])
  simp only [ha0, sub_zero, Real.norm_eq_abs] at this
  calc |a x| ≤ M * ‖x‖ * ‖x‖ := this
    _ = M * ‖x‖ ^ 2 := by ring

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_480241.main := by
  intro n hn a ha ha_nonneg ha0 ha_pos hex
  obtain ⟨C, hC⟩ := hex
  obtain ⟨Ma, hMa0, hMa⟩ := OMA.S480241_abound a ha ha_nonneg ha0
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := b
  have hφs : ContDiff ℝ (⊤ : ℕ∞) φ := b.contDiff
  have hφc : HasCompactSupport φ := b.hasCompactSupport
  have hφ0 : ∀ z : EuclideanSpace ℝ (Fin n), 1 / 2 ≤ ‖z‖ → φ z = 0 := fun z hz =>
    b.zero_of_le_dist (by rw [dist_zero_right]; exact hz)
  have hφ1 : φ 0 = 1 := b.one_of_mem_closedBall (mem_closedBall_self (by norm_num))
  have hdφ : Differentiable ℝ φ := hφs.differentiable (by simp)
  have hφs1 : ContDiff ℝ 1 (fderiv ℝ φ) :=
    hφs.fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)
  have hddφ : Differentiable ℝ (fderiv ℝ φ) := hφs1.differentiable (by norm_num)
  have hc1 : HasCompactSupport (fderiv ℝ φ) := hφc.fderiv (𝕜 := ℝ)
  have hcn1 : Continuous (fun z => ‖fderiv ℝ φ z‖) := hφs1.continuous.norm
  obtain ⟨M1, hM1'⟩ := hcn1.bounded_above_of_compact_support hc1.norm
  have hM1 : ∀ z, ‖fderiv ℝ φ z‖ ≤ M1 := fun z => by simpa using hM1' z
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun i => EuclideanSpace.single i 1
  have he : ∀ i, ‖e i‖ = 1 := fun i => by simp [e]
  let h : Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun i z => fderiv ℝ φ z (e i)
  have hhs : ∀ i, ContDiff ℝ 1 (h i) := fun i => hφs1.clm_apply contDiff_const
  have hhd : ∀ i, Differentiable ℝ (h i) := fun i => (hhs i).differentiable (by norm_num)
  have hM2ex : ∀ i, ∃ M, ∀ z, ‖fderiv ℝ (h i) z‖ ≤ M := by
    intro i
    have hcs : HasCompactSupport (h i) :=
      hc1.comp_left (g := fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => T (e i)) (by simp)
    have hcn : Continuous (fun z => ‖fderiv ℝ (h i) z‖) := ((hhs i).continuous_fderiv (by norm_num)).norm
    obtain ⟨M, hM⟩ := hcn.bounded_above_of_compact_support (hcs.fderiv (𝕜 := ℝ)).norm
    exact ⟨M, fun z => by simpa using hM z⟩
  choose M2f hM2f using hM2ex
  set M2 := ∑ i, M2f i with hM2def
  have hM2f0 : ∀ i, 0 ≤ M2f i := fun i => (norm_nonneg _).trans (hM2f i 0)
  have hM2 : ∀ i z, ‖fderiv ℝ (h i) z‖ ≤ M2 := fun i z =>
    (hM2f i z).trans (Finset.single_le_sum (fun j _ => hM2f0 j) (Finset.mem_univ i))
  have hM1nn : 0 ≤ M1 := (norm_nonneg _).trans (hM1 0)
  have hM2nn : 0 ≤ M2 := Finset.sum_nonneg (fun j _ => hM2f0 j)
  set A := ∫ z, ‖fderiv ℝ φ z‖ ^ 2 with hAdef
  have hA : 0 < A := by
    have hne : ∃ z, fderiv ℝ φ z ≠ 0 := by
      by_contra h
      push Not at h
      have := is_const_of_fderiv_eq_zero hdφ h 0 (EuclideanSpace.single ⟨0, hn⟩ 1)
      rw [hφ1, hφ0 _ (by simp; norm_num)] at this
      norm_num at this
    obtain ⟨z, hz⟩ := hne
    have hcs : HasCompactSupport (fun z => ‖fderiv ℝ φ z‖ ^ 2) :=
      (hc1).comp_left (g := fun t => ‖t‖ ^ 2) (by simp)
    exact Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := z)
      (hφs1.continuous.norm.pow 2) hcs (fun _ => by positivity) (by simpa using hz)
  let b2 : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ := b2
  have hψint : Integrable ψ := b2.continuous.integrable_of_hasCompactSupport b2.hasCompactSupport
  have hψ1 : ∀ z : EuclideanSpace ℝ (Fin n), ‖z‖ ≤ 1 / 2 → ψ z = 1 := fun z hz =>
    b2.one_of_mem_closedBall (by rw [mem_closedBall, dist_zero_right]; exact hz)
  have hψnn : ∀ z, 0 ≤ ψ z := fun z => b2.nonneg
  set B := ∫ z, φ z ^ 2 with hBdef
  have hB : 0 ≤ B := integral_nonneg (fun _ => sq_nonneg _)
  set K0 := Ma * (M2 + M1) with hK0
  have hK0nn : 0 ≤ K0 := by positivity
  set K := (n : ℝ) * K0 with hK
  set Y := ∫ z, K ^ 2 * ψ z with hYdef
  have hY : 0 ≤ Y := integral_nonneg (fun z => mul_nonneg (sq_nonneg _) (hψnn z))
  set D := |C| * (Y + B) with hDdef
  have hD : 0 ≤ D := by positivity
  set ε := min 1 (A / (2 * (D + 1))) with hεdef
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεD : ε ^ 2 * D < A := by
    have h1 : ε ^ 2 ≤ ε := by nlinarith
    have h2 : ε * D ≤ A / (2 * (D + 1)) * D := mul_le_mul_of_nonneg_right (min_le_right _ _) hD
    have h3 : A / (2 * (D + 1)) * D < A := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    nlinarith
  set u : EuclideanSpace ℝ (Fin n) → ℝ := fun x => φ (ε⁻¹ • x) with hudef
  have hus : ContDiff ℝ (⊤ : ℕ∞) u := hφs.comp (contDiff_const_smul _)
  have hu0 : ∀ x : EuclideanSpace ℝ (Fin n), ε / 2 ≤ ‖x‖ → u x = 0 := by
    intro x hx
    apply hφ0
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε0, inv_mul_eq_div, le_div_iff₀ hε0]
    linarith
  have husupp : HasCompactSupport u :=
    HasCompactSupport.intro (isCompact_closedBall 0 (ε / 2)) (fun x hx => hu0 x (by
      rw [mem_closedBall, dist_zero_right, not_le] at hx; linarith))
  have hutsupp : tsupport u ⊆ ball 0 1 := by
    refine (closure_minimal (fun x hx => ?_) isClosed_closedBall).trans
      (closedBall_subset_ball (x := (0 : EuclideanSpace ℝ (Fin n))) (by linarith : ε / 2 < 1))
    by_contra h
    rw [mem_closedBall, dist_zero_right, not_le] at h
    exact hx (hu0 x h.le)
  have hDu : ∀ x, fderiv ℝ u x = ε⁻¹ • fderiv ℝ φ (ε⁻¹ • x) := fun x => fderiv_comp_smul _
  have h1 := hC u hus husupp hutsupp
  -- the integrals
  have hI1 : ∫ x, ‖fderiv ℝ u x‖ ^ 2 = ε⁻¹ ^ 2 * (ε ^ n * A) := by
    have hpt : ∀ x, ‖fderiv ℝ u x‖ ^ 2 = ε⁻¹ ^ 2 * ‖fderiv ℝ φ (ε⁻¹ • x)‖ ^ 2 := by
      intro x
      rw [hDu, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    simp_rw [hpt]
    rw [integral_const_mul]
    congr 1
    have := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (EuclideanSpace ℝ (Fin n)))
      (fun z => ‖fderiv ℝ φ z‖ ^ 2) hε0.le
    rw [finrank_euclideanSpace_fin, smul_eq_mul] at this
    exact this
  have hI0 : ∫ x, u x ^ 2 = ε ^ n * B := by
    have := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (EuclideanSpace ℝ (Fin n)))
      (fun z => φ z ^ 2) hε0.le
    rw [finrank_euclideanSpace_fin, smul_eq_mul] at this
    exact this
  -- pointwise bound on L a u
  have hbound : ∀ x, OMA.S_mo_480241.L a u x ^ 2 ≤ K ^ 2 * ψ (ε⁻¹ • x) := by
    intro x
    by_cases hx : ‖x‖ ≤ ε / 2
    · have hψx : ψ (ε⁻¹ • x) = 1 := by
        apply hψ1
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε0, inv_mul_eq_div, div_le_iff₀ hε0]
        linarith
      rw [hψx, mul_one]
      have hxb : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
        rw [mem_ball, dist_zero_right]; linarith
      have hxh : ‖x‖ ≤ 1 / 2 := by linarith
      have hda : DifferentiableAt ℝ a x :=
        (ha.contDiffAt (isOpen_ball.mem_nhds hxb)).differentiableAt (by simp)
      obtain ⟨hax, hdax⟩ := hMa x hxh
      set t := ‖x‖ * ε⁻¹ with ht
      have ht0 : 0 ≤ t := by positivity
      have ht1 : t ≤ 1 := by
        rw [ht, ← div_eq_mul_inv, div_le_iff₀ hε0]; linarith
      have hterm : ∀ i, ‖fderiv ℝ (fun y => a y * fderiv ℝ u y (e i)) x‖ ≤ K0 := by
        intro i
        have hg : (fun y => fderiv ℝ u y (e i)) = fun y => ε⁻¹ * h i (ε⁻¹ • y) := by
          funext y
          rw [hDu]
          rfl
        have hdc : DifferentiableAt ℝ (fun y => h i (ε⁻¹ • y)) x :=
          (hhd i _).comp x ((differentiableAt_id).const_smul ε⁻¹)
        have hdg : DifferentiableAt ℝ (fun y => fderiv ℝ u y (e i)) x := by
          rw [hg]; exact hdc.const_mul _
        have hfg : fderiv ℝ (fun y => fderiv ℝ u y (e i)) x =
            ε⁻¹ • ε⁻¹ • fderiv ℝ (h i) (ε⁻¹ • x) := by
          rw [hg, fderiv_const_mul hdc, fderiv_comp_smul]
        have hnfg : ‖fderiv ℝ (fun y => fderiv ℝ u y (e i)) x‖ ≤ ε⁻¹ * ε⁻¹ * M2 := by
          rw [hfg, norm_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε0, ← mul_assoc]
          exact mul_le_mul_of_nonneg_left (hM2 i _) (by positivity)
        have hgx : |fderiv ℝ u x (e i)| ≤ ε⁻¹ * M1 := by
          have := (fderiv ℝ u x).le_opNorm (e i)
          rw [he, mul_one, Real.norm_eq_abs] at this
          refine this.trans ?_
          rw [hDu, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε0]
          exact mul_le_mul_of_nonneg_left (hM1 _) (by positivity)
        have hder := (hda.hasFDerivAt.mul hdg.hasFDerivAt).fderiv
        rw [show (fun y => a y * fderiv ℝ u y (e i)) = a * (fun y => fderiv ℝ u y (e i)) from rfl,
          hder]
        calc ‖a x • fderiv ℝ (fun y => fderiv ℝ u y (e i)) x + fderiv ℝ u x (e i) • fderiv ℝ a x‖
            ≤ |a x| * ‖fderiv ℝ (fun y => fderiv ℝ u y (e i)) x‖ +
              |fderiv ℝ u x (e i)| * ‖fderiv ℝ a x‖ := by
              refine (norm_add_le _ _).trans ?_
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          _ ≤ (Ma * ‖x‖ ^ 2) * (ε⁻¹ * ε⁻¹ * M2) + (ε⁻¹ * M1) * (Ma * ‖x‖) := by
              gcongr
          _ = Ma * M2 * t ^ 2 + Ma * M1 * t := by rw [ht]; ring
          _ ≤ Ma * M2 * 1 + Ma * M1 * 1 := by
              have k1 := mul_le_mul_of_nonneg_left (by nlinarith : t ^ 2 ≤ 1) (mul_nonneg hMa0 hM2nn)
              have k2 := mul_le_mul_of_nonneg_left ht1 (mul_nonneg hMa0 hM1nn)
              linarith
          _ = K0 := by rw [hK0]; ring
      have hL : |OMA.S_mo_480241.L a u x| ≤ K := by
        unfold OMA.S_mo_480241.L
        rw [abs_neg]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ i : Fin n, |fderiv ℝ (fun y => a y * fderiv ℝ u y (EuclideanSpace.single i 1)) x
              (EuclideanSpace.single i 1)| ≤ ∑ _i : Fin n, K0 := by
              apply Finset.sum_le_sum
              intro i _
              have := (fderiv ℝ (fun y => a y * fderiv ℝ u y (e i)) x).le_opNorm (e i)
              rw [he, mul_one, Real.norm_eq_abs] at this
              exact this.trans (hterm i)
          _ = K := by simp [hK]
      have := sq_le_sq' (abs_le.mp hL).1 (abs_le.mp hL).2
      exact this
    · push Not at hx
      have hopen : IsOpen {y : EuclideanSpace ℝ (Fin n) | ε / 2 < ‖y‖} :=
        isOpen_lt continuous_const continuous_norm
      have hzero : ∀ i : Fin n,
          fderiv ℝ (fun y => a y * fderiv ℝ u y (EuclideanSpace.single i 1)) x = 0 := by
        intro i
        have hev : (fun y => a y * fderiv ℝ u y (EuclideanSpace.single i 1)) =ᶠ[nhds x]
            fun _ => (0 : ℝ) := by
          filter_upwards [hopen.mem_nhds hx] with y hy
          have hev2 : u =ᶠ[nhds y] fun _ => (0 : ℝ) := by
            filter_upwards [hopen.mem_nhds hy] with z hz
            exact hu0 z (le_of_lt hz)
          rw [hev2.fderiv_eq]
          simp
        rw [hev.fderiv_eq]
        simp
      have hL0 : OMA.S_mo_480241.L a u x = 0 := by
        unfold OMA.S_mo_480241.L
        simp [hzero]
      rw [hL0]
      have := hψnn (ε⁻¹ • x)
      rw [zero_pow two_ne_zero]
      exact mul_nonneg (sq_nonneg _) this
  have hIL : ∫ x, OMA.S_mo_480241.L a u x ^ 2 ≤ ε ^ n * Y := by
    have hint : Integrable (fun x : EuclideanSpace ℝ (Fin n) => K ^ 2 * ψ (ε⁻¹ • x)) := by
      have := (hψint.const_mul (K ^ 2)).comp_smul (inv_ne_zero hε0.ne')
      exact this
    calc ∫ x, OMA.S_mo_480241.L a u x ^ 2 ≤ ∫ x, K ^ 2 * ψ (ε⁻¹ • x) :=
          integral_mono_of_nonneg (ae_of_all _ (fun x => sq_nonneg _)) hint (ae_of_all _ hbound)
      _ = ε ^ n * Y := by
          have := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (EuclideanSpace ℝ (Fin n)))
            (fun z => K ^ 2 * ψ z) hε0.le
          rw [finrank_euclideanSpace_fin, smul_eq_mul] at this
          exact this
  have hILnn : 0 ≤ ∫ x, OMA.S_mo_480241.L a u x ^ 2 := integral_nonneg (fun x => sq_nonneg _)
  have hsob : ∫ x, ‖fderiv ℝ u x‖ ^ 2 ≤ OMA.S_mo_480241.sobolevSq u := by
    unfold OMA.S_mo_480241.sobolevSq
    have e1 : 0 ≤ ∫ x, u x ^ 2 := integral_nonneg (fun x => sq_nonneg _)
    have e2 : 0 ≤ ∫ x, ‖iteratedFDeriv ℝ 2 u x‖ ^ 2 := integral_nonneg (fun x => by positivity)
    linarith
  have hεn : 0 < ε ^ n := pow_pos hε0 n
  have hS : 0 ≤ (∫ x, OMA.S_mo_480241.L a u x ^ 2) + ∫ x, u x ^ 2 := by
    rw [hI0]; positivity
  have hmain : ε ^ n * (ε⁻¹ ^ 2 * A) ≤ ε ^ n * D := by
    calc ε ^ n * (ε⁻¹ ^ 2 * A) = ε⁻¹ ^ 2 * (ε ^ n * A) := by ring
      _ ≤ C * ((∫ x, OMA.S_mo_480241.L a u x ^ 2) + ∫ x, u x ^ 2) := by
          rw [← hI1]; exact hsob.trans h1
      _ ≤ |C| * ((∫ x, OMA.S_mo_480241.L a u x ^ 2) + ∫ x, u x ^ 2) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) hS
      _ ≤ |C| * (ε ^ n * Y + ε ^ n * B) := by
          rw [hI0]; exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg C)
      _ = ε ^ n * D := by rw [hDdef]; ring
  have h2 : ε⁻¹ ^ 2 * A ≤ D := le_of_mul_le_mul_left hmain hεn
  have h3 : A ≤ ε ^ 2 * D := by
    have : A = ε ^ 2 * (ε⁻¹ ^ 2 * A) := by field_simp
    rw [this]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
  linarith