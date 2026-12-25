import OMAStatements.S_mo_215445

open OMA.S_mo_215445

namespace OMA.P_mo_215445

private lemma expInv_differentiableOn_ne_zero :
    DifferentiableOn ℂ expInv {z : ℂ | z ≠ 0} := by
  have hinv : DifferentiableOn ℂ (fun z : ℂ => (1 : ℂ) / z) {z : ℂ | z ≠ 0} :=
    (differentiableOn_const (1 : ℂ)).div differentiableOn_id (fun _ hz => hz)
  exact Complex.differentiable_exp.comp_differentiableOn hinv

private lemma expInv_differentiableOn_slitPlane :
    DifferentiableOn ℂ expInv slitPlane :=
  expInv_differentiableOn_ne_zero.mono fun z hz h0 => hz (by simp [h0])

private lemma expInv_toHyperfunction_ne_zero :
    toHyperfunction expInv expInv_differentiableOn_slitPlane ≠ 0 := by
  intro hzero
  rw [toHyperfunction, Submodule.Quotient.mk_eq_zero] at hzero
  rcases hzero with ⟨h, hd, heq⟩
  have hcont : ContinuousAt h 0 := hd.continuous.continuousAt
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hcont 1 zero_lt_one
  set r : ℝ := min (δ / 4) (1 / (2 * (‖h 0‖ + 2)))
  have hrpos : 0 < r := by
    apply lt_min
    · linarith
    · positivity
  have hr1 : r ≤ δ / 4 := min_le_left _ _
  have hr2 : r ≤ 1 / (2 * (‖h 0‖ + 2)) := min_le_right _ _
  set z : ℂ := (r : ℂ) + (r : ℂ) * Complex.I
  have hzim : z.im ≠ 0 := by
    simp [z, hrpos.ne']
  have hz_eq : expInv z = h z := heq z hzim
  have hz_ne : z ≠ 0 := fun h0 => hzim (by simp [h0])
  have hinv : (1 : ℂ) / z =
      ((1 / (2 * r) : ℝ) : ℂ) + ((-(1 / (2 * r)) : ℝ) : ℂ) * Complex.I := by
    rw [div_eq_iff hz_ne]
    apply Complex.ext
    · simp [z]
      field_simp [hrpos.ne']
      ring
    · simp [z]
  have hre : ((1 : ℂ) / z).re = 1 / (2 * r) := by
    rw [hinv]
    simp
  have hnorm_exp : ‖h z‖ = Real.exp (1 / (2 * r)) := by
    rw [← hz_eq, expInv, Complex.norm_exp, hre]
  have hnorm_z : dist z 0 < δ := by
    rw [dist_zero_right]
    have hle : ‖z‖ ≤ ‖(r : ℂ)‖ + ‖(r : ℂ) * Complex.I‖ := norm_add_le _ _
    have hnorm_r : ‖(r : ℂ)‖ = r := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrpos]
    have hnorm_rI : ‖(r : ℂ) * Complex.I‖ = r := by
      rw [norm_mul, hnorm_r, Complex.norm_I, mul_one]
    linarith
  have hclose : dist (h z) (h 0) < 1 := hδ hnorm_z
  have hupper : ‖h z‖ < ‖h 0‖ + 1 := by
    have htri : ‖h z‖ - ‖h 0‖ ≤ ‖h z - h 0‖ := norm_sub_norm_le (h z) (h 0)
    rw [dist_eq_norm] at hclose
    linarith
  have hlower1 : 1 / (2 * r) + 1 ≤ Real.exp (1 / (2 * r)) :=
    Real.add_one_le_exp (1 / (2 * r))
  have hlower2 : ‖h 0‖ + 2 ≤ 1 / (2 * r) := by
    rw [le_div_iff₀ (by positivity)]
    have h2 : r * (2 * (‖h 0‖ + 2)) ≤ 1 := by
      calc r * (2 * (‖h 0‖ + 2))
          ≤ (1 / (2 * (‖h 0‖ + 2))) * (2 * (‖h 0‖ + 2)) :=
            mul_le_mul_of_nonneg_right hr2 (by positivity)
        _ = 1 := by field_simp
    linarith
  linarith

private lemma iteratedDeriv_pow_complex :
    ∀ (k m : ℕ) (z : ℂ),
      iteratedDeriv k (fun w : ℂ => w ^ m) z = (m.descFactorial k : ℂ) * z ^ (m - k)
  | 0, m, z => by simp
  | k + 1, m, z => by
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv k (fun w : ℂ => w ^ m) =
        fun w : ℂ => (m.descFactorial k : ℂ) * w ^ (m - k) :=
      funext (iteratedDeriv_pow_complex k m)
    rw [hfun]
    have hd : HasDerivAt (fun w : ℂ => (m.descFactorial k : ℂ) * w ^ (m - k))
        ((m.descFactorial k : ℂ) * ((m - k : ℕ) * z ^ (m - k - 1))) z :=
      (hasDerivAt_pow (m - k) z).const_mul (m.descFactorial k : ℂ)
    rw [hd.deriv, Nat.descFactorial_succ]
    have hsub : m - k - 1 = m - (k + 1) := by omega
    rw [hsub]
    push_cast
    ring

private lemma expInvPairing_pow (m : ℕ) :
    expInvPairing (fun z : ℂ => z ^ m) = 1 / ((m + 1).factorial : ℂ) ∧
    expInvPairing (fun z : ℂ => z ^ m) ≠ 0 := by
  have heq : expInvPairing (fun z : ℂ => z ^ m) = 1 / ((m + 1).factorial : ℂ) := by
    unfold expInvPairing
    rw [tsum_eq_single m]
    · rw [iteratedDeriv_pow_complex, Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one]
      have hfac : (m.factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      field_simp [hfac]
    · intro k hk
      rw [iteratedDeriv_pow_complex]
      rcases lt_or_gt_of_ne hk with hlt | hgt
      · have hne : m - k ≠ 0 := by omega
        rw [zero_pow hne, mul_zero, zero_div]
      · have hdz : m.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hgt
        rw [hdz, Nat.cast_zero, zero_mul, zero_div]
  refine ⟨heq, ?_⟩
  rw [heq]
  exact one_div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1)))

private lemma hasDerivAt_ofReal_pow (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => (y : ℂ) ^ n) ((n : ℂ) * (x : ℂ) ^ (n - 1)) x :=
  (hasDerivAt_pow n (x : ℂ)).comp_ofReal

private lemma iteratedDeriv_ofReal_pow :
    ∀ (k m : ℕ) (x : ℝ),
      iteratedDeriv k (fun y : ℝ => (y : ℂ) ^ m) x = (m.descFactorial k : ℂ) * (x : ℂ) ^ (m - k)
  | 0, m, x => by simp
  | k + 1, m, x => by
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv k (fun y : ℝ => (y : ℂ) ^ m) =
        fun y : ℝ => (m.descFactorial k : ℂ) * (y : ℂ) ^ (m - k) :=
      funext (iteratedDeriv_ofReal_pow k m)
    rw [hfun]
    have hd : HasDerivAt (fun y : ℝ => (m.descFactorial k : ℂ) * (y : ℂ) ^ (m - k))
        ((m.descFactorial k : ℂ) * ((m - k : ℕ) * (x : ℂ) ^ (m - k - 1))) x :=
      (hasDerivAt_ofReal_pow (m - k) x).const_mul (m.descFactorial k : ℂ)
    rw [hd.deriv, Nat.descFactorial_succ]
    have hsub : m - k - 1 = m - (k + 1) := by omega
    rw [hsub]
    push_cast
    ring

private lemma contDiff_deriv_smooth (f : ℝ → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (deriv f) := by
  have hfd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ f) :=
    hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  have hcomp : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => (ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)) (fderiv ℝ f x)) :=
    (ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)).contDiff.comp hfd
  have heq : (fun x : ℝ => (ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)) (fderiv ℝ f x)) = deriv f := by
    funext x
    rfl
  rwa [heq] at hcomp

private lemma contDiff_iteratedDeriv_smooth (f : ℝ → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ∀ k : ℕ, ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv k f)
  | 0 => by simpa using hf
  | k + 1 => by
    rw [iteratedDeriv_succ]
    exact contDiff_deriv_smooth _ (contDiff_iteratedDeriv_smooth f hf k)

private lemma iteratedDeriv_comp_const_mul_smooth (g : ℝ → ℂ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) (c : ℝ) :
    ∀ (k : ℕ) (x : ℝ),
      iteratedDeriv k (fun y : ℝ => g (c * y)) x = (c : ℂ) ^ k * iteratedDeriv k g (c * x)
  | 0, x => by simp
  | k + 1, x => by
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv k (fun y : ℝ => g (c * y)) =
        fun y : ℝ => (c : ℂ) ^ k * iteratedDeriv k g (c * y) :=
      funext (iteratedDeriv_comp_const_mul_smooth g hg c k)
    rw [hfun]
    have hdiff : DifferentiableAt ℝ (iteratedDeriv k g) (c * x) :=
      (contDiff_iteratedDeriv_smooth g hg k).differentiable (by simp) (c * x)
    have hd1 : HasDerivAt (fun y : ℝ => c * y) c x := by
      simpa using (hasDerivAt_id x).const_mul c
    have hd2 : HasDerivAt (fun y : ℝ => iteratedDeriv k g (c * y))
        (c • deriv (iteratedDeriv k g) (c * x)) x :=
      hdiff.hasDerivAt.scomp x hd1
    have hd3 := hd2.const_mul ((c : ℂ) ^ k)
    rw [hd3.deriv, iteratedDeriv_succ, Complex.real_smul]
    ring

private lemma iteratedDeriv_mul_smooth (f g : ℝ → ℂ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ∀ (n : ℕ) (x : ℝ),
      iteratedDeriv n (fun y => f y * g y) x =
        ∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℂ) * iteratedDeriv i f x * iteratedDeriv (n - i) g x
  | 0, x => by simp
  | n + 1, x => by
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv n (fun y => f y * g y) =
        fun y => ∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℂ) * iteratedDeriv i f y * iteratedDeriv (n - i) g y :=
      funext (iteratedDeriv_mul_smooth f g hf hg n)
    rw [hfun]
    have hterm : ∀ i ∈ Finset.range (n + 1),
        HasDerivAt
          (fun y => (n.choose i : ℂ) * iteratedDeriv i f y * iteratedDeriv (n - i) g y)
          ((n.choose i : ℂ) *
            (iteratedDeriv (i + 1) f x * iteratedDeriv (n - i) g x +
             iteratedDeriv i f x * iteratedDeriv (n - i + 1) g x)) x := by
      intro i _
      have hdf : HasDerivAt (iteratedDeriv i f) (iteratedDeriv (i + 1) f x) x := by
        rw [iteratedDeriv_succ]
        exact ((contDiff_iteratedDeriv_smooth f hf i).differentiable (by simp) x).hasDerivAt
      have hdg : HasDerivAt (iteratedDeriv (n - i) g) (iteratedDeriv (n - i + 1) g x) x := by
        rw [iteratedDeriv_succ]
        exact ((contDiff_iteratedDeriv_smooth g hg (n - i)).differentiable (by simp) x).hasDerivAt
      have hmul := (hdf.const_mul (n.choose i : ℂ)).fun_mul hdg
      exact hmul.congr_deriv (by ring)
    have hsum : HasDerivAt
        (fun y => ∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℂ) * iteratedDeriv i f y * iteratedDeriv (n - i) g y)
        (∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℂ) *
            (iteratedDeriv (i + 1) f x * iteratedDeriv (n - i) g x +
             iteratedDeriv i f x * iteratedDeriv (n - i + 1) g x)) x :=
      HasDerivAt.fun_sum hterm
    rw [hsum.deriv]
    have hsplit :
        (∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℂ) *
            (iteratedDeriv (i + 1) f x * iteratedDeriv (n - i) g x +
             iteratedDeriv i f x * iteratedDeriv (n - i + 1) g x)) =
        (∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℂ) * iteratedDeriv (i + 1) f x * iteratedDeriv (n - i) g x) +
        (∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℂ) * iteratedDeriv i f x * iteratedDeriv (n - i + 1) g x) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hsplit]
    have hfirst :
        (∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℂ) * iteratedDeriv (i + 1) f x * iteratedDeriv (n - i) g x) =
        (∑ i ∈ Finset.range n,
          (n.choose i : ℂ) * iteratedDeriv (i + 1) f x * iteratedDeriv (n - i) g x) +
        (1 : ℂ) * iteratedDeriv (n + 1) f x * iteratedDeriv 0 g x := by
      rw [Finset.sum_range_succ]
      simp
    have hsecond :
        (∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℂ) * iteratedDeriv i f x * iteratedDeriv (n - i + 1) g x) =
        (∑ i ∈ Finset.range n,
          (n.choose (i + 1) : ℂ) * iteratedDeriv (i + 1) f x * iteratedDeriv (n - i) g x) +
        (1 : ℂ) * iteratedDeriv 0 f x * iteratedDeriv (n + 1) g x := by
      rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i < n := Finset.mem_range.mp hi
      have hsub : n - (i + 1) + 1 = n - i := by omega
      rw [hsub]
    have hrhs_full :
        (∑ i ∈ Finset.range (n + 1 + 1),
          ((n + 1).choose i : ℂ) * iteratedDeriv i f x * iteratedDeriv (n + 1 - i) g x) =
        (∑ k ∈ Finset.range n,
          ((n + 1).choose (k + 1) : ℂ) * iteratedDeriv (k + 1) f x *
            iteratedDeriv (n - k) g x) +
        (1 : ℂ) * iteratedDeriv (n + 1) f x * iteratedDeriv 0 g x +
        (1 : ℂ) * iteratedDeriv 0 f x * iteratedDeriv (n + 1) g x := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, Nat.sub_zero,
        Nat.sub_self, Nat.add_sub_add_right]
    rw [hfirst, hsecond, hrhs_full]
    have hcomb :
        (∑ i ∈ Finset.range n,
          (n.choose i : ℂ) * iteratedDeriv (i + 1) f x * iteratedDeriv (n - i) g x) +
        (∑ i ∈ Finset.range n,
          (n.choose (i + 1) : ℂ) * iteratedDeriv (i + 1) f x * iteratedDeriv (n - i) g x) =
        ∑ k ∈ Finset.range n,
          ((n + 1).choose (k + 1) : ℂ) * iteratedDeriv (k + 1) f x *
            iteratedDeriv (n - k) g x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.choose_succ_succ]
      push_cast
      ring
    linear_combination hcomb

private lemma iteratedDeriv_eq_zero_of_eventuallyEq_zero (f : ℝ → ℂ) :
    ∀ (k : ℕ) {x : ℝ}, f =ᶠ[nhds x] 0 → iteratedDeriv k f x = 0
  | 0, x, h => by simpa using h.eq_of_nhds
  | k + 1, x, h => by
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv k f =ᶠ[nhds x] 0 := by
      filter_upwards [h.eventually_nhds] with y hy
      exact iteratedDeriv_eq_zero_of_eventuallyEq_zero f k hy
    rw [hev.deriv_eq]
    simp

private lemma descFactorial_mul_sub_factorial (m : ℕ) :
    ∀ k : ℕ, k ≤ m → m.descFactorial k * (m - k).factorial = m.factorial
  | 0, _ => by simp
  | k + 1, hk => by
    have hprev := descFactorial_mul_sub_factorial m k (Nat.le_of_succ_le hk)
    have hsub : m - k = (m - (k + 1)) + 1 := by omega
    rw [Nat.descFactorial_succ]
    calc (m - k) * m.descFactorial k * (m - (k + 1)).factorial
        = m.descFactorial k * ((m - k) * (m - (k + 1)).factorial) := by ring
      _ = m.descFactorial k * (m - k).factorial := by
          rw [hsub, Nat.factorial_succ]
      _ = m.factorial := hprev

private lemma descFactorial_le_factorial (m k : ℕ) : m.descFactorial k ≤ m.factorial := by
  by_cases h : k ≤ m
  · have hmul := descFactorial_mul_sub_factorial m k h
    have hpos : 0 < (m - k).factorial := Nat.factorial_pos (m - k)
    calc m.descFactorial k
        ≤ m.descFactorial k * (m - k).factorial := Nat.le_mul_of_pos_right _ hpos
      _ = m.factorial := hmul
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
    exact Nat.zero_le _

private lemma distribution_vanishes_high_monomials (T : DistributionSupportedAtZero) :
    ∃ N : ℕ, ∀ m : ℕ, N < m → ∀ χ : ℝ → ℂ, IsCutoffAtZero χ →
      T.toFun (fun x : ℝ => χ x * (x : ℂ) ^ m) = 0 := by
  obtain ⟨N, C, hC, hbound⟩ :=
    T.exists_order_bound (Metric.closedBall (0 : ℝ) 1) (isCompact_closedBall (0 : ℝ) 1)
  refine ⟨N, fun m hm χ hχ => ?_⟩
  rcases hχ with ⟨hχ_cd, hχ_cs, hχ_nhds⟩
  obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp hχ_nhds
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let g : ℝ → ℂ := fun y => (b y : ℂ)
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g :=
    Complex.ofRealCLM.contDiff.comp b.contDiff
  have hB_ex : ∀ i : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ y : ℝ, ‖iteratedDeriv i g y‖ ≤ B := by
    intro i
    have hcont : Continuous (iteratedDeriv i g) :=
      (contDiff_iteratedDeriv_smooth g hg_cd i).continuous
    obtain ⟨B0, hB0⟩ :=
      (isCompact_closedBall (x := (0 : ℝ)) (r := 1)).exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max B0 0, le_max_right _ _, fun y => ?_⟩
    by_cases hy : y ∈ Metric.closedBall (0 : ℝ) 1
    · exact (hB0 y hy).trans (le_max_left _ _)
    · have hzero : g =ᶠ[nhds y] 0 := by
        have hopen : IsOpen (Metric.closedBall (0 : ℝ) 1)ᶜ := Metric.isClosed_closedBall.isOpen_compl
        filter_upwards [hopen.mem_nhds hy] with z hz
        have hz_not_ball : z ∉ Metric.ball (0 : ℝ) 1 := fun hzb =>
          hz (Metric.ball_subset_closedBall hzb)
        have hbz : b z = 0 := by
          by_contra hne
          have : z ∈ Function.support b := hne
          rw [b.support_eq] at this
          exact hz_not_ball this
        simp [g, hbz]
      rw [iteratedDeriv_eq_zero_of_eventuallyEq_zero g i hzero, norm_zero]
      exact le_max_right _ _
  choose Bfun hBnonneg hBbound using hB_ex
  set B : ℝ := ∑ i ∈ Finset.range (N + 1), Bfun i
  have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun i _ => hBnonneg i
  have hB_all : ∀ i ≤ N, ∀ y : ℝ, ‖iteratedDeriv i g y‖ ≤ B := by
    intro i hi y
    calc ‖iteratedDeriv i g y‖
        ≤ Bfun i := hBbound i y
      _ ≤ ∑ j ∈ Finset.range (N + 1), Bfun j :=
          Finset.single_le_sum (fun j _ => hBnonneg j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  set φ : ℝ → ℂ := fun x => χ x * (x : ℂ) ^ m
  have hpow_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => (x : ℂ) ^ m) :=
    Complex.ofRealCLM.contDiff.pow m
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ := hχ_cd.mul hpow_cd
  have hφ_cs : HasCompactSupport φ := hχ_cs.mul_right
  set K : ℝ := (2 : ℝ) ^ N * B * (m.factorial : ℝ)
  have hK_nonneg : 0 ≤ K := by positivity
  have hε_bound : ∀ ε : ℝ, 0 < ε → ε < min 1 δ → ‖T.toFun φ‖ ≤ C * (K * ε) := by
    intro ε hεpos hεlt
    have hε_le1 : ε ≤ 1 := le_of_lt (lt_of_lt_of_le hεlt (min_le_left _ _))
    have hε_ltδ : ε < δ := lt_of_lt_of_le hεlt (min_le_right _ _)
    let η : ℝ → ℂ := fun x => g (ε⁻¹ * x)
    let φε : ℝ → ℂ := fun x => η x * (x : ℂ) ^ m
    have hη_cd : ContDiff ℝ (⊤ : ℕ∞) η :=
      hg_cd.comp (contDiff_const.mul contDiff_id)
    have hφε_cd : ContDiff ℝ (⊤ : ℕ∞) φε := hη_cd.mul hpow_cd
    have hφε_supp_eps : tsupport φε ⊆ Metric.closedBall (0 : ℝ) ε := by
      refine closure_minimal ?_ Metric.isClosed_closedBall
      intro x hx
      rw [Function.mem_support] at hx
      by_contra hnot
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at hnot
      have hgt1 : 1 < |ε⁻¹ * x| := by
        rw [abs_mul, abs_inv, abs_of_pos hεpos]
        exact (one_lt_inv_mul₀ hεpos).mpr hnot
      have hnot_ball : ε⁻¹ * x ∉ Metric.ball (0 : ℝ) 1 := by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
        linarith
      have hb0 : b (ε⁻¹ * x) = 0 := by
        by_contra hne
        have : ε⁻¹ * x ∈ Function.support b := hne
        rw [b.support_eq] at this
        exact hnot_ball this
      exact hx (by simp [φε, η, g, hb0])
    have hφε_supp1 : tsupport φε ⊆ Metric.closedBall (0 : ℝ) 1 :=
      hφε_supp_eps.trans (Metric.closedBall_subset_closedBall hε_le1)
    have hφε_cs : HasCompactSupport φε :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) 1)
        (subset_closure.trans hφε_supp1)
    have hT_eq : T.toFun φ = T.toFun φε := by
      have hdiff_cd : ContDiff ℝ (⊤ : ℕ∞) (φ + (-1 : ℂ) • φε) :=
        hφ_cd.add (hφε_cd.const_smul (-1 : ℂ))
      have hdiff_cs : HasCompactSupport (φ + (-1 : ℂ) • φε) :=
        hφ_cs.add hφε_cs.smul_left
      have hzero_nhds : ∀ x ∈ Metric.ball (0 : ℝ) (ε / 2), (φ + (-1 : ℂ) • φε) x = 0 := by
        intro x hx
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hx
        have hχ1 : χ x = 1 := hδ (by rw [dist_zero_right, Real.norm_eq_abs]; linarith)
        have hb1 : b (ε⁻¹ * x) = 1 := by
          apply b.one_of_mem_closedBall
          rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
              abs_mul, abs_inv, abs_of_pos hεpos]
          show ε⁻¹ * |x| ≤ 1 / 2
          rw [inv_mul_le_iff₀ hεpos]
          linarith
        simp [φ, φε, η, g, hχ1, hb1]
      have h0_not_supp : (0 : ℝ) ∉ tsupport (φ + (-1 : ℂ) • φε) := by
        have hsub : tsupport (φ + (-1 : ℂ) • φε) ⊆ (Metric.ball (0 : ℝ) (ε / 2))ᶜ := by
          refine closure_minimal ?_ Metric.isOpen_ball.isClosed_compl
          intro x hx hxb
          exact hx (hzero_nhds x hxb)
        intro h0
        have := hsub h0
        exact this (Metric.mem_ball_self (by linarith))
      have hvan := T.supp_zero (φ + (-1 : ℂ) • φε) hdiff_cd hdiff_cs h0_not_supp
      rw [T.map_add φ ((-1 : ℂ) • φε) hφ_cd hφ_cs (hφε_cd.const_smul (-1 : ℂ)) hφε_cs.smul_left,
          T.map_smul (-1 : ℂ) φε hφε_cd hφε_cs] at hvan
      linear_combination hvan
    rw [hT_eq]
    refine hbound φε hφε_cd hφε_cs hφε_supp1 (K * ε) (by positivity) ?_
    intro j hj x _
    by_cases hx : |x| ≤ ε
    · rw [iteratedDeriv_mul_smooth η (fun y : ℝ => (y : ℂ) ^ m) hη_cd hpow_cd j x]
      calc ‖∑ i ∈ Finset.range (j + 1),
              (j.choose i : ℂ) * iteratedDeriv i η x *
                iteratedDeriv (j - i) (fun y : ℝ => (y : ℂ) ^ m) x‖
          ≤ ∑ i ∈ Finset.range (j + 1),
              ‖(j.choose i : ℂ) * iteratedDeriv i η x *
                iteratedDeriv (j - i) (fun y : ℝ => (y : ℂ) ^ m) x‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ Finset.range (j + 1),
              (j.choose i : ℝ) * (B * (m.factorial : ℝ) * ε) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have hiN : i ≤ N := hij.trans hj
            rw [norm_mul, norm_mul]
            have h1 : ‖(j.choose i : ℂ)‖ = (j.choose i : ℝ) := by
              rw [Complex.norm_natCast]
            have h2 : ‖iteratedDeriv i η x‖ ≤ (ε⁻¹) ^ i * B := by
              rw [iteratedDeriv_comp_const_mul_smooth g hg_cd ε⁻¹ i x, norm_mul, norm_pow,
                  Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hεpos]
              exact mul_le_mul_of_nonneg_left (hB_all i hiN (ε⁻¹ * x)) (by positivity)
            have h3 : ‖iteratedDeriv (j - i) (fun y : ℝ => (y : ℂ) ^ m) x‖ ≤
                (m.factorial : ℝ) * ε ^ (m - (j - i)) := by
              rw [iteratedDeriv_ofReal_pow, norm_mul, norm_pow, Complex.norm_natCast,
                  Complex.norm_real, Real.norm_eq_abs]
              have hdf : (m.descFactorial (j - i) : ℝ) ≤ (m.factorial : ℝ) :=
                Nat.cast_le.mpr (descFactorial_le_factorial m (j - i))
              have hpow : |x| ^ (m - (j - i)) ≤ ε ^ (m - (j - i)) :=
                pow_le_pow_left₀ (abs_nonneg x) hx _
              exact mul_le_mul hdf hpow (by positivity) (by positivity)
            have hpow_cancel : (ε⁻¹) ^ i * ε ^ (m - (j - i)) = ε ^ (m - j) := by
              have hexp : m - (j - i) = (m - j) + i := by omega
              rw [hexp, pow_add]
              have hinv_mul : (ε⁻¹) ^ i * ε ^ i = 1 := by
                rw [← mul_pow, inv_mul_cancel₀ hεpos.ne', one_pow]
              calc (ε⁻¹) ^ i * (ε ^ (m - j) * ε ^ i)
                  = ε ^ (m - j) * ((ε⁻¹) ^ i * ε ^ i) := by ring
                _ = ε ^ (m - j) := by rw [hinv_mul, mul_one]
            have hpow_le : ε ^ (m - j) ≤ ε := by
              have hge1 : 1 ≤ m - j := by omega
              calc ε ^ (m - j) ≤ ε ^ 1 := pow_le_pow_of_le_one hεpos.le hε_le1 hge1
                _ = ε := pow_one ε
            calc ‖(j.choose i : ℂ)‖ * ‖iteratedDeriv i η x‖ *
                    ‖iteratedDeriv (j - i) (fun y : ℝ => (y : ℂ) ^ m) x‖
                ≤ (j.choose i : ℝ) * ((ε⁻¹) ^ i * B) *
                    ((m.factorial : ℝ) * ε ^ (m - (j - i))) := by
                  rw [h1]
                  exact mul_le_mul
                    (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
                    h3 (norm_nonneg _) (by positivity)
              _ = (j.choose i : ℝ) * (B * (m.factorial : ℝ) *
                    ((ε⁻¹) ^ i * ε ^ (m - (j - i)))) := by ring
              _ = (j.choose i : ℝ) * (B * (m.factorial : ℝ) * ε ^ (m - j)) := by
                  rw [hpow_cancel]
              _ ≤ (j.choose i : ℝ) * (B * (m.factorial : ℝ) * ε) := by
                  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
                  exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) * (B * (m.factorial : ℝ) * ε) := by
            rw [← Finset.sum_mul]
        _ = (2 : ℝ) ^ j * (B * (m.factorial : ℝ) * ε) := by
            have hsum_choose : (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = (2 : ℝ) ^ j := by
              exact_mod_cast Nat.sum_range_choose j
            rw [hsum_choose]
        _ ≤ (2 : ℝ) ^ N * (B * (m.factorial : ℝ) * ε) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact pow_le_pow_right₀ (by norm_num) hj
        _ = K * ε := by simp [K]; ring
    · have hnot : x ∉ Metric.closedBall (0 : ℝ) ε := by
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
        exact hx
      have hzero : φε =ᶠ[nhds x] 0 := by
        have hopen : IsOpen (Metric.closedBall (0 : ℝ) ε)ᶜ := Metric.isClosed_closedBall.isOpen_compl
        filter_upwards [hopen.mem_nhds hnot] with y hy
        by_contra hne
        have : y ∈ tsupport φε := subset_closure hne
        exact hy (hφε_supp_eps this)
      rw [iteratedDeriv_eq_zero_of_eventuallyEq_zero φε j hzero, norm_zero]
      positivity
  by_contra hne
  have hpos : 0 < ‖T.toFun φ‖ := norm_pos_iff.mpr hne
  set ε : ℝ := min (min 1 δ / 2) (‖T.toFun φ‖ / (2 * (C * K + 1)))
  have hεpos : 0 < ε := by
    apply lt_min
    · have : 0 < min 1 δ := lt_min zero_lt_one hδpos
      linarith
    · positivity
  have hεlt : ε < min 1 δ := by
    have h1 : ε ≤ min 1 δ / 2 := min_le_left _ _
    have h2 : 0 < min 1 δ := lt_min zero_lt_one hδpos
    linarith
  have hεle2 : ε ≤ ‖T.toFun φ‖ / (2 * (C * K + 1)) := min_le_right _ _
  have hbd := hε_bound ε hεpos hεlt
  have hlt : C * (K * ε) < ‖T.toFun φ‖ := by
    calc C * (K * ε)
        = (C * K) * ε := by ring
      _ ≤ (C * K + 1) * ε := by
          exact mul_le_mul_of_nonneg_right (by linarith) hεpos.le
      _ ≤ (C * K + 1) * (‖T.toFun φ‖ / (2 * (C * K + 1))) :=
          mul_le_mul_of_nonneg_left hεle2 (by positivity)
      _ = ‖T.toFun φ‖ / 2 := by
          have hpos2 : (0 : ℝ) < C * K + 1 := by positivity
          field_simp [hpos2.ne']
      _ < ‖T.toFun φ‖ := by linarith
  linarith

end OMA.P_mo_215445

theorem OMA.solution : type_of% @OMA.S_mo_215445.main := by
  refine ⟨OMA.P_mo_215445.expInv_differentiableOn_ne_zero,
          ⟨OMA.P_mo_215445.expInv_differentiableOn_slitPlane,
           OMA.P_mo_215445.expInv_toHyperfunction_ne_zero⟩,
          OMA.P_mo_215445.expInvPairing_pow,
          OMA.P_mo_215445.distribution_vanishes_high_monomials,
          ?_⟩
  rintro ⟨T, χ, hχ, heq⟩
  obtain ⟨N, hN⟩ := OMA.P_mo_215445.distribution_vanishes_high_monomials T
  have hzero := hN (N + 1) (Nat.lt_succ_self N) χ hχ
  have hne := (OMA.P_mo_215445.expInvPairing_pow (N + 1)).2
  exact hne (by rw [← heq (N + 1), hzero])
