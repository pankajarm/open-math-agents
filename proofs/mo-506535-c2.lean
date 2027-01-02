import OMAStatements.S_mo_506535_c2

open MeasureTheory Set Filter Asymptotics Topology
open OMA.S_mo_506535_c2

namespace OMA.S_mo_506535_c2_Proof

/-!
## Part 1. Standard differentiability theorem (preserving parent `mo-506535`)
Adapted from the shortened proof on upstream main by `@pankajarm` (PR #178972;
first credited solver `@bry789123-star`, PR #179896).
-/

private lemma part1_textbook :
    ∀ (n m : ℕ) (U : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → (Fin m → ℝ))
      (a : Fin n → ℝ), IsOpen U → a ∈ U →
      (∀ x ∈ U, ∀ i : Fin n,
        DifferentiableAt ℝ (fun t : ℝ => f (Function.update x i t)) (x i)) →
      (∀ i : Fin n,
        ContinuousAt (fun x : Fin n → ℝ => deriv (fun t : ℝ => f (Function.update x i t)) (x i)) a) →
      DifferentiableAt ℝ f a := by
  intro n m U f a hU ha hdiff hcont
  set D : Fin n → (Fin n → ℝ) → (Fin m → ℝ) :=
    fun i x => deriv (fun t : ℝ => f (Function.update x i t)) (x i) with hD
  let P : ℕ → (Fin n → ℝ) → (Fin n → ℝ) := fun k y j => if (j : ℕ) < k then y j else a j
  let L : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ) :=
    ∑ i : Fin n, (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).smulRight (D i a)
  refine ⟨L, ?_⟩
  rw [hasFDerivAt_iff_isLittleO]
  have hP0 : ∀ y, P 0 y = a := fun y => by funext j; simp [P]
  have hPn : ∀ y, P n y = y := fun y => by funext j; simp [P, j.isLt]
  have hPs : ∀ (i : Fin n) y, Function.update (P i y) i (y i) = P (i + 1) y := by
    intro i y; funext j
    by_cases hj : j = i
    · subst hj; simp [P]
    · rw [Function.update_of_ne hj]
      have : (j : ℕ) ≠ i := fun h => hj (Fin.ext h)
      simp only [P]
      by_cases h1 : (j : ℕ) < i
      · simp [h1, show (j : ℕ) < i + 1 by omega]
      · simp [h1, show ¬ (j : ℕ) < i + 1 by omega]
  have hPa : ∀ (i : Fin n) y, Function.update (P i y) i (a i) = P i y := by
    intro i y
    rw [Function.update_eq_iff]; exact ⟨by simp [P], fun _ _ => rfl⟩
  have key : ∀ y, f y - f a - L (y - a) =
      ∑ i : Fin n, (f (P (i + 1) y) - f (P i y) - (y i - a i) • D i a) := by
    intro y
    rw [Finset.sum_sub_distrib]
    have h1 : ∑ i : Fin n, (f (P (i + 1) y) - f (P i y)) = f y - f a := by
      rw [Fin.sum_univ_eq_sum_range (fun k => f (P (k + 1) y) - f (P k y)) n,
        Finset.sum_range_sub (fun k => f (P k y)), hPn, hP0]
    rw [h1]
    congr 1
    simp [L]
  have hterm : ∀ i : Fin n,
      IsLittleO (nhds a) (fun y => f (P (i + 1) y) - f (P i y) - (y i - a i) • D i a)
        (fun y => y - a) := by
    intro i
    rw [isLittleO_iff]
    intro ε hε
    obtain ⟨δ1, hδ1, hδ1'⟩ := Metric.continuousAt_iff.1 (hcont i) ε hε
    obtain ⟨δ2, hδ2, hδ2'⟩ := Metric.isOpen_iff.1 hU a ha
    have hδ : 0 < min δ1 δ2 := lt_min hδ1 hδ2
    filter_upwards [Metric.ball_mem_nhds a hδ] with y hy
    rw [Metric.mem_ball] at hy
    have hyi : |y i - a i| ≤ dist y a := by
      rw [← Real.dist_eq]; exact dist_le_pi_dist y a i
    have hq : ∀ t ∈ Set.uIcc (a i) (y i), dist (Function.update (P i y) i t) a < min δ1 δ2 := by
      intro t ht
      rw [dist_pi_lt_iff hδ]
      intro j
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self, Real.dist_eq]
        have := Set.abs_sub_left_of_mem_uIcc ht
        linarith
      · rw [Function.update_of_ne hj]
        simp only [P]
        split_ifs
        · exact lt_of_le_of_lt (dist_le_pi_dist y a j) hy
        · simpa using hδ
    have hderiv : ∀ t ∈ Set.uIcc (a i) (y i), HasDerivWithinAt
        (fun s => f (Function.update (P i y) i s) - s • D i a)
        (D i (Function.update (P i y) i t) - D i a) (Set.uIcc (a i) (y i)) t := by
      intro t ht
      have hmem : Function.update (P i y) i t ∈ U :=
        hδ2' (lt_of_lt_of_le (hq t ht) (min_le_right _ _))
      have hd := hdiff _ hmem i
      simp only [Function.update_idem, Function.update_self] at hd
      have h2 : HasDerivAt (fun s => f (Function.update (P i y) i s))
          (D i (Function.update (P i y) i t)) t := by
        have := hd.hasDerivAt
        simpa [hD, Function.update_idem] using this
      exact (h2.sub (hasDerivAt_id t |>.smul_const (D i a) |>.congr_deriv (by simp))).hasDerivWithinAt
    have hb : ∀ t ∈ Set.uIcc (a i) (y i), ‖D i (Function.update (P i y) i t) - D i a‖ ≤ ε := by
      intro t ht
      have := hδ1' (lt_of_lt_of_le (hq t ht) (min_le_left _ _))
      rw [dist_eq_norm] at this
      exact this.le
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hb
      (convex_uIcc (a i) (y i)) Set.left_mem_uIcc Set.right_mem_uIcc
    simp only [hPs, hPa] at hmv
    have e1 : f (P (i + 1) y) - f (P i y) - (y i - a i) • D i a =
        f (P (↑i + 1) y) - y i • D i a - (f (P (↑i) y) - a i • D i a) := by
      rw [sub_smul]; abel
    rw [e1]
    refine hmv.trans (mul_le_mul_of_nonneg_left ?_ hε.le)
    rw [Real.norm_eq_abs]
    exact norm_le_pi_norm (y - a) i |>.trans' (by simp)
  simp_rw [key]
  exact IsLittleO.fun_sum fun i _ => hterm i

/-!
## Part 2. Approximate differentiability implies approximate continuity
-/

private lemma part2_approxDiff_imp_cont :
    ∀ (n m : ℕ) (f : (Fin n → ℝ) → (Fin m → ℝ)) (a : Fin n → ℝ),
      ApproxDifferentiableAt f a → ApproxContinuousAt f a := by
  rintro n m f a ⟨E, L, hE, hL⟩
  exact ⟨E, hE, hL.continuousWithinAt⟩

/-!
## Part 3. Cubic Hermite step and 1D C^1 plateau bumps
-/

private noncomputable def hermiteStep (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t < 1 then 3 * t ^ 2 - 2 * t ^ 3 else 1

private lemma hermiteStep_of_le_zero {t : ℝ} (ht : t ≤ 0) : hermiteStep t = 0 := by
  unfold hermiteStep; rw [if_pos ht]

private lemma hermiteStep_of_one_le {t : ℝ} (ht : 1 ≤ t) : hermiteStep t = 1 := by
  unfold hermiteStep; rw [if_neg (by linarith), if_neg (by linarith)]

private lemma hermiteStep_differentiableAt (t : ℝ) : DifferentiableAt ℝ hermiteStep t := by
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · have hev : hermiteStep =ᶠ[nhds t] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht0] with u hu
      exact hermiteStep_of_le_zero (le_of_lt hu)
    exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq hev
  · refine ⟨0, ?_⟩
    rw [hasFDerivAt_iff_isLittleO, isLittleO_iff]
    intro ε hε
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ)
      (lt_min zero_lt_one (div_pos hε (by norm_num : (0 : ℝ) < 3)))] with u hu
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hu
    have hu1 : |u| < 1 := lt_of_lt_of_le hu (min_le_left _ _)
    have huε : |u| < ε / 3 := lt_of_lt_of_le hu (min_le_right _ _)
    simp only [hermiteStep_of_le_zero (le_refl 0), sub_zero, zero_apply,
      Real.norm_eq_abs]
    by_cases hle : u ≤ 0
    · rw [hermiteStep_of_le_zero hle, abs_zero]
      exact mul_nonneg hε.le (abs_nonneg u)
    · push Not at hle
      have hlt1 : u < 1 := (abs_lt.mp hu1).2
      have hs : hermiteStep u = 3 * u ^ 2 - 2 * u ^ 3 := by
        unfold hermiteStep; rw [if_neg (by linarith), if_pos hlt1]
      rw [hs, show 3 * u ^ 2 - 2 * u ^ 3 = u ^ 2 * (3 - 2 * u) by ring, abs_mul, abs_pow,
        abs_of_pos hle, abs_of_pos (by linarith : 0 < 3 - 2 * u)]
      have h3 : u * (3 - 2 * u) ≤ ε := by nlinarith [abs_of_pos hle]
      nlinarith
  · rcases lt_trichotomy t 1 with ht1 | rfl | ht1
    · have hev : hermiteStep =ᶠ[nhds t] fun u => 3 * u ^ 2 - 2 * u ^ 3 := by
        filter_upwards [Ioo_mem_nhds ht0 ht1] with u hu
        unfold hermiteStep; rw [if_neg (by linarith [hu.1]), if_pos hu.2]
      have hd : DifferentiableAt ℝ (fun u : ℝ => 3 * u ^ 2 - 2 * u ^ 3) t := by fun_prop
      exact hd.congr_of_eventuallyEq hev
    · refine ⟨0, ?_⟩
      rw [hasFDerivAt_iff_isLittleO, isLittleO_iff]
      intro ε hε
      filter_upwards [Metric.ball_mem_nhds (1 : ℝ)
        (lt_min zero_lt_one (div_pos hε (by norm_num : (0 : ℝ) < 3)))] with u hu
      rw [Metric.mem_ball, Real.dist_eq] at hu
      have hu1 : |u - 1| < 1 := lt_of_lt_of_le hu (min_le_left _ _)
      have huε : |u - 1| < ε / 3 := lt_of_lt_of_le hu (min_le_right _ _)
      simp only [hermiteStep_of_one_le (le_refl 1), zero_apply, sub_zero,
        Real.norm_eq_abs]
      by_cases hge : 1 ≤ u
      · rw [hermiteStep_of_one_le hge, sub_self, abs_zero]
        exact mul_nonneg hε.le (abs_nonneg _)
      · push Not at hge
        have hpos : 0 < u := by
          have := (abs_lt.mp hu1).1; linarith
        have hs : hermiteStep u = 3 * u ^ 2 - 2 * u ^ 3 := by
          unfold hermiteStep; rw [if_neg (by linarith), if_pos hge]
        rw [hs, show 3 * u ^ 2 - 2 * u ^ 3 - 1 = -(u - 1) ^ 2 * (2 * u + 1) by ring,
          abs_mul, abs_neg, abs_pow, abs_of_pos (by linarith : 0 < 2 * u + 1)]
        have h3 : |u - 1| * (2 * u + 1) ≤ ε := by nlinarith
        nlinarith [abs_nonneg (u - 1)]
    · have hev : hermiteStep =ᶠ[nhds t] fun _ => (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds ht1] with u hu
        exact hermiteStep_of_one_le (le_of_lt hu)
      exact (differentiableAt_const (1 : ℝ)).congr_of_eventuallyEq hev

private noncomputable def rad (k : ℕ) : ℝ := (4 : ℝ)⁻¹ ^ k

private noncomputable def margin (k : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ (k + 4) * rad k

private lemma rad_pos (k : ℕ) : 0 < rad k := by
  unfold rad; positivity

private lemma rad_le_one (k : ℕ) : rad k ≤ 1 := by
  unfold rad
  exact pow_le_one₀ (by norm_num) (by norm_num)

private lemma rad_succ (k : ℕ) : rad (k + 1) = rad k / 4 := by
  unfold rad; rw [pow_succ]; ring

private lemma rad_anti : Antitone rad := by
  intro a b hab
  unfold rad
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hab

private lemma margin_pos (k : ℕ) : 0 < margin k := by
  unfold margin; have := rad_pos k; positivity

private lemma margin_le (k : ℕ) : margin k ≤ rad k / 16 := by
  unfold margin
  have h1 : (2 : ℝ)⁻¹ ^ (k + 4) ≤ (2 : ℝ)⁻¹ ^ 4 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h2 : (2 : ℝ)⁻¹ ^ 4 = (16 : ℝ)⁻¹ := by norm_num
  rw [h2] at h1
  have hr := rad_pos k
  nlinarith

private noncomputable def bump (k : ℕ) (t : ℝ) : ℝ :=
  hermiteStep ((t - rad k / 2) / margin k) * hermiteStep ((rad k - t) / margin k)

private lemma bump_differentiableAt (k : ℕ) (t : ℝ) : DifferentiableAt ℝ (bump k) t := by
  unfold bump
  have h1 : DifferentiableAt ℝ (fun u => hermiteStep ((u - rad k / 2) / margin k)) t :=
    (hermiteStep_differentiableAt _).comp t (by fun_prop)
  have h2 : DifferentiableAt ℝ (fun u => hermiteStep ((rad k - u) / margin k)) t :=
    (hermiteStep_differentiableAt _).comp t (by fun_prop)
  exact h1.mul h2

private lemma bump_eq_zero_of_le (k : ℕ) {t : ℝ} (ht : t ≤ rad k / 2) : bump k t = 0 := by
  unfold bump
  have hle : (t - rad k / 2) / margin k ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (margin_pos k).le
  rw [hermiteStep_of_le_zero hle, zero_mul]

private lemma bump_eq_zero_of_ge (k : ℕ) {t : ℝ} (ht : rad k ≤ t) : bump k t = 0 := by
  unfold bump
  have hle : (rad k - t) / margin k ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (margin_pos k).le
  rw [hermiteStep_of_le_zero hle, mul_zero]

private lemma bump_eq_one_of_mem (k : ℕ) {t : ℝ}
    (h1 : rad k / 2 + margin k ≤ t) (h2 : t ≤ rad k - margin k) : bump k t = 1 := by
  unfold bump
  have hm := margin_pos k
  have ha : 1 ≤ (t - rad k / 2) / margin k := (one_le_div hm).mpr (by linarith)
  have hb : 1 ≤ (rad k - t) / margin k := (one_le_div hm).mpr (by linarith)
  rw [hermiteStep_of_one_le ha, hermiteStep_of_one_le hb, mul_one]

private lemma bump_zero (k : ℕ) : bump k 0 = 0 :=
  bump_eq_zero_of_le k (by linarith [rad_pos k])

private lemma rad_interval_disjoint {j k : ℕ} (hjk : j ≠ k) {t : ℝ}
    (hj : rad j / 2 ≤ t ∧ t ≤ rad j) (hk : rad k / 2 ≤ t ∧ t ≤ rad k) : False := by
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · have hle : rad k ≤ rad (j + 1) := rad_anti (by omega)
    rw [rad_succ] at hle
    linarith [rad_pos j]
  · have hle : rad j ≤ rad (k + 1) := rad_anti (by omega)
    rw [rad_succ] at hle
    linarith [rad_pos k]

/-!
## Part 4. The 2D counterexample, its boxes, collars, and local constancy on `E`
-/

private def outerBox (k : ℕ) : Set (Fin 2 → ℝ) :=
  Set.univ.pi fun _ => Icc (rad k / 2) (rad k)

private def innerBox (k : ℕ) : Set (Fin 2 → ℝ) :=
  Set.univ.pi fun _ => Ioo (rad k / 2 + margin k) (rad k - margin k)

private def collar (k : ℕ) : Set (Fin 2 → ℝ) :=
  outerBox k \ innerBox k

private def goodSet : Set (Fin 2 → ℝ) :=
  (⋃ k : ℕ, collar k)ᶜ

private noncomputable def counterVal (x : Fin 2 → ℝ) : ℝ :=
  ∑' k : ℕ, bump k (x 0) * bump k (x 1)

private noncomputable def counterF (x : Fin 2 → ℝ) : Fin 1 → ℝ :=
  fun _ => counterVal x

private lemma term_eq_zero_of_not_mem_outerBox (k : ℕ) {x : Fin 2 → ℝ}
    (hx : x ∉ outerBox k) : bump k (x 0) * bump k (x 1) = 0 := by
  simp only [outerBox, mem_univ_pi, mem_Icc, not_forall, not_and_or, not_le] at hx
  obtain ⟨i, hi | hi⟩ := hx
  · fin_cases i
    · dsimp at hi; rw [bump_eq_zero_of_le k hi.le, zero_mul]
    · dsimp at hi; rw [bump_eq_zero_of_le k hi.le, mul_zero]
  · fin_cases i
    · dsimp at hi; rw [bump_eq_zero_of_ge k hi.le, zero_mul]
    · dsimp at hi; rw [bump_eq_zero_of_ge k hi.le, mul_zero]

private lemma exists_rad_lt {r : ℝ} (hr : 0 < r) : ∃ N : ℕ, rad N < r := by
  have ht : Tendsto rad atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  exact ((ht.eventually (Iio_mem_nhds hr)).exists)

private lemma outerBox_disjoint_ball_of_rad_le {k : ℕ} {x y : Fin 2 → ℝ}
    (hy : y ∈ Metric.ball x (‖x‖ / 2)) (hk : rad k ≤ ‖x‖ / 2) : y ∉ outerBox k := by
  intro hyO
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have hnorm_y : ‖x‖ / 2 < ‖y‖ := by
    have htr : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := by
      simpa using norm_add_le y (x - y)
    rw [norm_sub_rev] at htr
    linarith
  have hle : ‖y‖ ≤ rad k := by
    rw [pi_norm_le_iff_of_nonneg (rad_pos k).le]
    intro i
    have hi := hyO i (mem_univ i)
    rw [Real.norm_eq_abs, abs_of_pos (by linarith [hi.1, rad_pos k])]
    exact hi.2
  linarith

private lemma counterVal_eq_finset_sum_near {x : Fin 2 → ℝ} (hx : x ≠ 0) :
    ∃ N : ℕ, ∀ y ∈ Metric.ball x (‖x‖ / 2),
      counterVal y = ∑ k ∈ Finset.range N, bump k (y 0) * bump k (y 1) := by
  have hpos : 0 < ‖x‖ / 2 := div_pos (norm_pos_iff.mpr hx) (by norm_num)
  obtain ⟨N, hN⟩ := exists_rad_lt hpos
  refine ⟨N, fun y hy => ?_⟩
  unfold counterVal
  apply tsum_eq_sum
  intro k hk
  rw [Finset.mem_range, not_lt] at hk
  have hle : rad k ≤ ‖x‖ / 2 := (rad_anti hk).trans hN.le
  exact term_eq_zero_of_not_mem_outerBox k (outerBox_disjoint_ball_of_rad_le hy hle)

private lemma counterF_differentiableAt_of_ne_zero {x : Fin 2 → ℝ} (hx : x ≠ 0) :
    DifferentiableAt ℝ counterF x := by
  obtain ⟨N, hN⟩ := counterVal_eq_finset_sum_near hx
  have hpos : 0 < ‖x‖ / 2 := div_pos (norm_pos_iff.mpr hx) (by norm_num)
  have hev : counterF =ᶠ[nhds x] fun y _ => ∑ k ∈ Finset.range N, bump k (y 0) * bump k (y 1) := by
    filter_upwards [Metric.ball_mem_nhds x hpos] with y hy
    funext _
    exact hN y hy
  refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
  rw [differentiableAt_pi]
  intro _
  refine DifferentiableAt.fun_sum fun k _ => ?_
  have h0 : DifferentiableAt ℝ (fun y : Fin 2 → ℝ => bump k (y 0)) x :=
    DifferentiableAt.comp (g := bump k) (f := fun y : Fin 2 → ℝ => y 0) x
      (bump_differentiableAt k (x 0)) (differentiableAt_apply 0 x)
  have h1 : DifferentiableAt ℝ (fun y : Fin 2 → ℝ => bump k (y 1)) x :=
    DifferentiableAt.comp (g := bump k) (f := fun y : Fin 2 → ℝ => y 1) x
      (bump_differentiableAt k (x 1)) (differentiableAt_apply 1 x)
  exact h0.mul h1

private lemma counterVal_on_axes (i : Fin 2) (t : ℝ) :
    counterVal (Function.update (0 : Fin 2 → ℝ) i t) = 0 := by
  unfold counterVal
  have hz : ∀ k : ℕ, bump k (Function.update (0 : Fin 2 → ℝ) i t 0) *
      bump k (Function.update (0 : Fin 2 → ℝ) i t 1) = 0 := by
    intro k
    fin_cases i
    · simp [bump_zero]
    · simp [bump_zero]
  simp_rw [hz]
  exact tsum_zero

private lemma counterF_partial_exists_everywhere (x : Fin 2 → ℝ) (i : Fin 2) :
    DifferentiableAt ℝ (fun t : ℝ => counterF (Function.update x i t)) (x i) := by
  by_cases hx : x = 0
  · subst hx
    have hconst : (fun t : ℝ => counterF (Function.update (0 : Fin 2 → ℝ) i t)) = fun _ => 0 := by
      funext t j
      exact counterVal_on_axes i t
    rw [hconst]
    exact differentiableAt_const 0
  · have hcomp : (fun t : ℝ => counterF (Function.update x i t)) =
        counterF ∘ (fun t : ℝ => Function.update x i t) := rfl
    rw [hcomp]
    have hupd : DifferentiableAt ℝ (fun t : ℝ => Function.update x i t) (x i) := by
      rw [differentiableAt_pi]
      intro j
      by_cases hj : j = i
      · subst hj; simp
      · simp [Function.update_of_ne hj, differentiableAt_const]
    have hdiffx : DifferentiableAt ℝ counterF (Function.update x i (x i)) := by
      rw [Function.update_eq_self]
      exact counterF_differentiableAt_of_ne_zero hx
    exact hdiffx.comp (x i) hupd

private lemma counterVal_eq_one_on_innerBox {k : ℕ} {x : Fin 2 → ℝ} (hx : x ∈ innerBox k) :
    counterVal x = 1 := by
  unfold counterVal
  rw [tsum_eq_single k]
  · have h0 := hx 0 (mem_univ 0)
    have h1 := hx 1 (mem_univ 1)
    rw [bump_eq_one_of_mem k h0.1.le h0.2.le, bump_eq_one_of_mem k h1.1.le h1.2.le, mul_one]
  · intro j hjk
    apply term_eq_zero_of_not_mem_outerBox j
    intro hj
    have h0j := hj 0 (mem_univ 0)
    have h0k := hx 0 (mem_univ 0)
    have hm := margin_pos k
    exact rad_interval_disjoint hjk h0j ⟨by linarith [h0k.1], by linarith [h0k.2]⟩

private lemma counterF_partial_eq_zero_on_goodSet (i : Fin 2) {x : Fin 2 → ℝ}
    (hx : x ∈ goodSet) :
    deriv (fun t : ℝ => counterF (Function.update x i t)) (x i) = 0 := by
  by_cases hx0 : x = 0
  · subst hx0
    have hconst : (fun t : ℝ => counterF (Function.update (0 : Fin 2 → ℝ) i t)) = fun _ => 0 := by
      funext t j
      exact counterVal_on_axes i t
    rw [hconst, deriv_const]
  · by_cases hin : ∃ k : ℕ, x ∈ innerBox k
    · obtain ⟨k, hxk⟩ := hin
      have hopen : IsOpen (innerBox k) :=
        isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
      have hev : counterF =ᶠ[nhds x] fun _ _ => (1 : ℝ) := by
        filter_upwards [hopen.mem_nhds hxk] with y hy
        funext _
        exact counterVal_eq_one_on_innerBox hy
      have hupd_cont : Continuous (fun t : ℝ => Function.update x i t) := by
        rw [continuous_pi_iff]
        intro j
        by_cases hj : j = i
        · subst hj; simp only [Function.update_self]; exact continuous_id
        · simp [Function.update_of_ne hj, continuous_const]
      have hupd_ev : (fun t : ℝ => counterF (Function.update x i t)) =ᶠ[nhds (x i)]
          fun _ _ => (1 : ℝ) := by
        have ht : Tendsto (fun t : ℝ => Function.update x i t) (nhds (x i)) (nhds x) := by
          have := hupd_cont.continuousAt (x := x i)
          rwa [ContinuousAt, Function.update_eq_self] at this
        exact ht.eventually hev
      rw [hupd_ev.deriv_eq, deriv_const]
    · push Not at hin
      have hnotO : ∀ k : ℕ, x ∉ outerBox k := by
        intro k hk
        apply hx
        exact mem_iUnion.mpr ⟨k, hk, hin k⟩
      obtain ⟨N, hN⟩ := counterVal_eq_finset_sum_near hx0
      have hpos : 0 < ‖x‖ / 2 := div_pos (norm_pos_iff.mpr hx0) (by norm_num)
      let W : Set (Fin 2 → ℝ) :=
        Metric.ball x (‖x‖ / 2) ∩ ⋂ k ∈ Finset.range N, (outerBox k)ᶜ
      have hW_open : IsOpen W := by
        refine Metric.isOpen_ball.inter ?_
        refine isOpen_biInter_finset fun k _ => ?_
        exact (isClosed_set_pi fun _ _ => isClosed_Icc).isOpen_compl
      have hxW : x ∈ W := by
        refine ⟨Metric.mem_ball_self hpos, ?_⟩
        simp only [mem_iInter, mem_compl_iff]
        exact fun k _ => hnotO k
      have hev : counterF =ᶠ[nhds x] fun _ => 0 := by
        filter_upwards [hW_open.mem_nhds hxW] with y hy
        funext _
        change counterVal y = 0
        rw [hN y hy.1]
        apply Finset.sum_eq_zero
        intro k hk
        have hyk : y ∉ outerBox k := by
          have := hy.2
          simp only [mem_iInter, mem_compl_iff] at this
          exact this k hk
        exact term_eq_zero_of_not_mem_outerBox k hyk
      have hupd_cont : Continuous (fun t : ℝ => Function.update x i t) := by
        rw [continuous_pi_iff]
        intro j
        by_cases hj : j = i
        · subst hj; simp only [Function.update_self]; exact continuous_id
        · simp [Function.update_of_ne hj, continuous_const]
      have hupd_ev : (fun t : ℝ => counterF (Function.update x i t)) =ᶠ[nhds (x i)] fun _ => 0 := by
        have ht : Tendsto (fun t : ℝ => Function.update x i t) (nhds (x i)) (nhds x) := by
          have := hupd_cont.continuousAt (x := x i)
          rwa [ContinuousAt, Function.update_eq_self] at this
        exact ht.eventually hev
      rw [hupd_ev.deriv_eq, deriv_const]

/-!
## Part 5. Measure bounds: density 1 of `goodSet` and non-approximate continuity of `counterF`
-/

private lemma zero_mem_goodSet : (0 : Fin 2 → ℝ) ∈ goodSet := by
  simp only [goodSet, mem_compl_iff, mem_iUnion, collar, Set.mem_sdiff, not_exists]
  intro k h
  have h0 := h.1 0 (mem_univ 0)
  dsimp at h0
  linarith [h0.1, rad_pos k]

private lemma measurableSet_outerBox (k : ℕ) : MeasurableSet (outerBox k) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

private lemma measurableSet_innerBox (k : ℕ) : MeasurableSet (innerBox k) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioo

private lemma measurableSet_collar (k : ℕ) : MeasurableSet (collar k) :=
  (measurableSet_outerBox k).diff (measurableSet_innerBox k)

private lemma measurableSet_goodSet : MeasurableSet goodSet :=
  (MeasurableSet.iUnion measurableSet_collar).compl

private lemma volume_outerBox (k : ℕ) :
    volume (outerBox k) = ENNReal.ofReal ((rad k / 2) ^ 2) := by
  change (Measure.pi fun _ : Fin 2 => (volume : Measure ℝ))
      (Set.univ.pi fun _ => Icc (rad k / 2) (rad k)) = _
  rw [Measure.pi_pi]
  simp only [Fin.prod_univ_two, Real.volume_Icc]
  rw [show rad k - rad k / 2 = rad k / 2 by ring, ← sq,
    ENNReal.ofReal_pow (by linarith [rad_pos k])]

private lemma volume_innerBox (k : ℕ) :
    volume (innerBox k) = ENNReal.ofReal ((rad k / 2 - 2 * margin k) ^ 2) := by
  change (Measure.pi fun _ : Fin 2 => (volume : Measure ℝ))
      (Set.univ.pi fun _ => Ioo (rad k / 2 + margin k) (rad k - margin k)) = _
  rw [Measure.pi_pi]
  simp only [Fin.prod_univ_two, Real.volume_Ioo]
  have hnn : 0 ≤ rad k / 2 - 2 * margin k := by linarith [margin_le k, rad_pos k]
  rw [show rad k - margin k - (rad k / 2 + margin k) = rad k / 2 - 2 * margin k by ring,
    ← sq, ENNReal.ofReal_pow hnn]

private lemma volume_collar_le (k : ℕ) :
    volume (collar k) ≤ ENNReal.ofReal (2 * margin k * rad k) := by
  have hsub : innerBox k ⊆ outerBox k := by
    intro x hx i _
    have hi := hx i (mem_univ i)
    have hm := margin_pos k
    exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
  rw [collar, measure_sdiff hsub (measurableSet_innerBox k).nullMeasurableSet
    (by rw [volume_innerBox]; exact ENNReal.ofReal_ne_top),
    volume_outerBox, volume_innerBox, ← ENNReal.ofReal_sub _ (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hm := margin_pos k
  have hr := rad_pos k
  nlinarith

private lemma goodSet_hasDensityOne : HasDensityOneAt goodSet 0 := by
  rw [HasDensityOneAt, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hpow : Tendsto (fun k : ℕ => (2 : ℝ)⁻¹ ^ k) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨K, hK⟩ := (hpow.eventually (Iio_mem_nhds hε)).exists
  refine ⟨rad K / 2, by linarith [rad_pos K], fun r hr hdist => ?_⟩
  rw [mem_Ioi] at hr
  rw [Real.dist_eq, sub_zero, abs_of_pos hr] at hdist
  have hball_vol : volume (Metric.ball (0 : Fin 2 → ℝ) r) = ENNReal.ofReal ((2 * r) ^ 2) := by
    simpa [Fintype.card_fin] using Real.volume_pi_ball (0 : Fin 2 → ℝ) hr
  have hball_toReal : (volume (Metric.ball (0 : Fin 2 → ℝ) r)).toReal = 4 * r ^ 2 := by
    rw [hball_vol, ENNReal.toReal_ofReal (sq_nonneg _)]; ring
  have hsplit : volume (Metric.ball (0 : Fin 2 → ℝ) r) =
      volume (goodSet ∩ Metric.ball (0 : Fin 2 → ℝ) r) +
      volume (goodSetᶜ ∩ Metric.ball (0 : Fin 2 → ℝ) r) := by
    have hu : Metric.ball (0 : Fin 2 → ℝ) r =
        (goodSet ∩ Metric.ball (0 : Fin 2 → ℝ) r) ∪ (goodSetᶜ ∩ Metric.ball (0 : Fin 2 → ℝ) r) := by
      ext x; by_cases hx : x ∈ goodSet <;> simp [hx]
    have hd : Disjoint (goodSet ∩ Metric.ball (0 : Fin 2 → ℝ) r)
        (goodSetᶜ ∩ Metric.ball (0 : Fin 2 → ℝ) r) :=
      Disjoint.mono Set.inter_subset_left Set.inter_subset_left disjoint_compl_right
    rw [← measure_union hd (measurableSet_goodSet.compl.inter Metric.isOpen_ball.measurableSet),
      ← hu]
  have hfin_ball : volume (Metric.ball (0 : Fin 2 → ℝ) r) ≠ ⊤ := by
    rw [hball_vol]; exact ENNReal.ofReal_ne_top
  have hfin1 : volume (goodSet ∩ Metric.ball (0 : Fin 2 → ℝ) r) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin_ball (measure_mono Set.inter_subset_right)
  have hfin2 : volume (goodSetᶜ ∩ Metric.ball (0 : Fin 2 → ℝ) r) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin_ball (measure_mono Set.inter_subset_right)
  have hsum_real : (volume (Metric.ball (0 : Fin 2 → ℝ) r)).toReal =
      (volume (goodSet ∩ Metric.ball (0 : Fin 2 → ℝ) r)).toReal +
      (volume (goodSetᶜ ∩ Metric.ball (0 : Fin 2 → ℝ) r)).toReal := by
    rw [hsplit, ENNReal.toReal_add hfin1 hfin2]
  -- Bound volume (goodSetᶜ ∩ Metric.ball 0 r)
  have hS_ne : ∃ k : ℕ, rad k < 2 * r := exists_rad_lt (by linarith)
  let m : ℕ := Nat.find hS_ne
  have hm_lt : rad m < 2 * r := Nat.find_spec hS_ne
  have hK_le_m : K ≤ m := by
    by_contra hlt
    push Not at hlt
    have hmK : m + 1 ≤ K := by omega
    have h1 : rad K ≤ rad (m + 1) := rad_anti hmK
    rw [rad_succ] at h1
    linarith
  have hcompl_sub : goodSetᶜ ∩ Metric.ball (0 : Fin 2 → ℝ) r ⊆
      ⋃ j : ℕ, collar (m + j) := by
    intro x ⟨hxC, hxB⟩
    simp only [goodSet, compl_compl, mem_iUnion] at hxC
    obtain ⟨k, hxk⟩ := hxC
    have hxk0 := hxk.1 0 (mem_univ 0)
    rw [Metric.mem_ball, dist_zero_right] at hxB
    have hlt_r : x 0 < r := by
      have h0 : |x 0| < r := by
        simpa [Real.norm_eq_abs] using lt_of_le_of_lt (norm_le_pi_norm x 0) hxB
      exact (abs_lt.mp h0).2
    have hrad_lt : rad k < 2 * r := by linarith [hxk0.1]
    have hmk : m ≤ k := Nat.find_min' hS_ne hrad_lt
    exact mem_iUnion.mpr ⟨k - m, by rw [Nat.add_sub_of_le hmk]; exact hxk⟩
  have hcompl_le : volume (goodSetᶜ ∩ Metric.ball (0 : Fin 2 → ℝ) r) ≤
      ∑' j : ℕ, ENNReal.ofReal (2 * margin (m + j) * rad (m + j)) := by
    calc
      volume (goodSetᶜ ∩ Metric.ball (0 : Fin 2 → ℝ) r)
          ≤ volume (⋃ j : ℕ, collar (m + j)) := measure_mono hcompl_sub
      _ ≤ ∑' j : ℕ, volume (collar (m + j)) := measure_iUnion_le _
      _ ≤ ∑' j : ℕ, ENNReal.ofReal (2 * margin (m + j) * rad (m + j)) :=
          ENNReal.tsum_le_tsum fun j => volume_collar_le (m + j)
  have hterm_le : ∀ j : ℕ,
      2 * margin (m + j) * rad (m + j) ≤
        ((2 : ℝ)⁻¹ ^ K * r ^ 2 / 2) * ((16 : ℝ)⁻¹) ^ j := by
    intro j
    have hrad_split : rad (m + j) = rad m * (4 : ℝ)⁻¹ ^ j := by
      unfold rad; rw [pow_add]
    have h2pow : (2 : ℝ)⁻¹ ^ (m + j + 4) ≤ (2 : ℝ)⁻¹ ^ K * (16 : ℝ)⁻¹ := by
      have h1 : (2 : ℝ)⁻¹ ^ (m + j + 4) ≤ (2 : ℝ)⁻¹ ^ (K + 4) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have h2 : (2 : ℝ)⁻¹ ^ (K + 4) = (2 : ℝ)⁻¹ ^ K * (16 : ℝ)⁻¹ := by
        rw [pow_add]; norm_num
      linarith
    have hrad_sq : (rad (m + j)) ^ 2 = (rad m) ^ 2 * ((16 : ℝ)⁻¹) ^ j := by
      rw [hrad_split, mul_pow, ← pow_mul, mul_comm j 2, pow_mul]
      norm_num
    have hrm_sq : (rad m) ^ 2 ≤ 4 * r ^ 2 := by
      have h1 := rad_pos m
      nlinarith
    have hnn1 : 0 ≤ ((16 : ℝ)⁻¹) ^ j := by positivity
    have hnn2 : 0 ≤ (2 : ℝ)⁻¹ ^ K := by positivity
    calc
      2 * margin (m + j) * rad (m + j)
          = 2 * (2 : ℝ)⁻¹ ^ (m + j + 4) * (rad (m + j)) ^ 2 := by unfold margin; ring
      _ ≤ 2 * ((2 : ℝ)⁻¹ ^ K * (16 : ℝ)⁻¹) * (rad (m + j)) ^ 2 := by
            nlinarith [sq_nonneg (rad (m + j))]
      _ = 2 * ((2 : ℝ)⁻¹ ^ K * (16 : ℝ)⁻¹) * ((rad m) ^ 2 * ((16 : ℝ)⁻¹) ^ j) := by
            rw [hrad_sq]
      _ ≤ 2 * ((2 : ℝ)⁻¹ ^ K * (16 : ℝ)⁻¹) * (4 * r ^ 2 * ((16 : ℝ)⁻¹) ^ j) := by
            have : 0 ≤ 2 * ((2 : ℝ)⁻¹ ^ K * (16 : ℝ)⁻¹) := by positivity
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrm_sq hnn1) this
      _ = ((2 : ℝ)⁻¹ ^ K * r ^ 2 / 2) * ((16 : ℝ)⁻¹) ^ j := by ring
  have hgeom_sum :
      (∑' j : ℕ, ENNReal.ofReal (((2 : ℝ)⁻¹ ^ K * r ^ 2 / 2) * ((16 : ℝ)⁻¹) ^ j)) =
      ENNReal.ofReal (((2 : ℝ)⁻¹ ^ K * r ^ 2 / 2) * (1 - (16 : ℝ)⁻¹)⁻¹) := by
    have hsumm : Summable (fun j : ℕ => ((2 : ℝ)⁻¹ ^ K * r ^ 2 / 2) * ((16 : ℝ)⁻¹) ^ j) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hsumm,
      tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  have hcompl_real :
      (volume (goodSetᶜ ∩ Metric.ball (0 : Fin 2 → ℝ) r)).toReal ≤
        ((2 : ℝ)⁻¹ ^ K * r ^ 2 / 2) * (1 - (16 : ℝ)⁻¹)⁻¹ := by
    have hle := hcompl_le.trans
      ((ENNReal.tsum_le_tsum fun j => ENNReal.ofReal_le_ofReal (hterm_le j)).trans_eq hgeom_sum)
    have hnn : 0 ≤ ((2 : ℝ)⁻¹ ^ K * r ^ 2 / 2) * (1 - (16 : ℝ)⁻¹)⁻¹ := by positivity
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hnn)
  rw [Real.dist_eq]
  have hratio :
      (volume (goodSet ∩ Metric.ball (0 : Fin 2 → ℝ) r)).toReal /
        (volume (Metric.ball (0 : Fin 2 → ℝ) r)).toReal - 1 =
      -((volume (goodSetᶜ ∩ Metric.ball (0 : Fin 2 → ℝ) r)).toReal / (4 * r ^ 2)) := by
    have h4r : (4 : ℝ) * r ^ 2 ≠ 0 := by positivity
    rw [hball_toReal] at hsum_real ⊢
    field_simp
    linarith
  rw [hratio, abs_neg, abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg (by positivity))]
  have h4r_pos : (0 : ℝ) < 4 * r ^ 2 := by positivity
  rw [div_lt_iff₀ h4r_pos]
  have hnum : ((2 : ℝ)⁻¹ ^ K * r ^ 2 / 2) * (1 - (16 : ℝ)⁻¹)⁻¹ =
      (8 / 15 : ℝ) * (2 : ℝ)⁻¹ ^ K * r ^ 2 := by ring
  rw [hnum] at hcompl_real
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hK' : (2 : ℝ)⁻¹ ^ K < ε := hK
  nlinarith

private lemma counterF_not_approxContinuous : ¬ ApproxContinuousAt counterF 0 := by
  rintro ⟨E', hE', hcont⟩
  rw [HasDensityOneAt, Metric.tendsto_nhdsWithin_nhds] at hE'
  obtain ⟨δ1, hδ1, hδ1'⟩ := hE' (1 / 128 : ℝ) (by norm_num)
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds] at hcont
  obtain ⟨δ2, hδ2, hδ2'⟩ := hcont (1 / 2 : ℝ) (by norm_num)
  obtain ⟨k, hk⟩ := exists_rad_lt (lt_min hδ1 hδ2)
  have hkr1 : rad k < δ1 := lt_of_lt_of_le hk (min_le_left _ _)
  have hkr2 : rad k < δ2 := lt_of_lt_of_le hk (min_le_right _ _)
  have hin_ball : innerBox k ⊆ Metric.ball (0 : Fin 2 → ℝ) (rad k) := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff (rad_pos k)]
    intro i
    have hi := hx i (mem_univ i)
    rw [Real.norm_eq_abs, abs_of_pos (by linarith [hi.1, rad_pos k, margin_pos k])]
    linarith [hi.2, margin_pos k]
  have hdisj : Disjoint (E' ∩ Metric.ball (0 : Fin 2 → ℝ) (rad k)) (innerBox k) := by
    rw [Set.disjoint_left]
    intro x ⟨hxE', hxB⟩ hxI
    have hdist : dist x 0 < δ2 := (Metric.mem_ball.mp hxB).trans hkr2
    have hlt := hδ2' hxE' hdist
    have hfx : counterF x 0 = 1 := counterVal_eq_one_on_innerBox hxI
    have hf0 : counterF 0 0 = 0 := by
      have : Function.update (0 : Fin 2 → ℝ) 0 0 = 0 := by ext i; fin_cases i <;> simp
      have h0 := counterVal_on_axes 0 0
      rw [this] at h0
      exact h0
    have h1 : (1 : ℝ) ≤ dist (counterF x) (counterF 0) := by
      have := dist_le_pi_dist (counterF x) (counterF 0) 0
      rw [hfx, hf0, Real.dist_eq] at this
      norm_num at this
      exact this
    linarith
  have hsub : E' ∩ Metric.ball (0 : Fin 2 → ℝ) (rad k) ⊆
      Metric.ball (0 : Fin 2 → ℝ) (rad k) \ innerBox k :=
    fun x hx => ⟨hx.2, Set.disjoint_left.mp hdisj hx⟩
  have hball_vol : volume (Metric.ball (0 : Fin 2 → ℝ) (rad k)) =
      ENNReal.ofReal ((2 * rad k) ^ 2) := by
    simpa [Fintype.card_fin] using Real.volume_pi_ball (0 : Fin 2 → ℝ) (rad_pos k)
  have hvol_le : volume (E' ∩ Metric.ball (0 : Fin 2 → ℝ) (rad k)) ≤
      ENNReal.ofReal ((2 * rad k) ^ 2 - (rad k / 2 - 2 * margin k) ^ 2) := by
    calc
      volume (E' ∩ Metric.ball (0 : Fin 2 → ℝ) (rad k))
          ≤ volume (Metric.ball (0 : Fin 2 → ℝ) (rad k) \ innerBox k) := measure_mono hsub
      _ = volume (Metric.ball (0 : Fin 2 → ℝ) (rad k)) - volume (innerBox k) :=
            measure_sdiff hin_ball (measurableSet_innerBox k).nullMeasurableSet
              (by rw [volume_innerBox]; exact ENNReal.ofReal_ne_top)
      _ = ENNReal.ofReal ((2 * rad k) ^ 2) - ENNReal.ofReal ((rad k / 2 - 2 * margin k) ^ 2) := by
            rw [hball_vol, volume_innerBox]
      _ = ENNReal.ofReal ((2 * rad k) ^ 2 - (rad k / 2 - 2 * margin k) ^ 2) := by
            rw [← ENNReal.ofReal_sub _ (sq_nonneg _)]
  have hdiff_nn : 0 ≤ (2 * rad k) ^ 2 - (rad k / 2 - 2 * margin k) ^ 2 := by
    have hm := margin_pos k
    have hml := margin_le k
    have hr := rad_pos k
    nlinarith
  have htoReal_le : (volume (E' ∩ Metric.ball (0 : Fin 2 → ℝ) (rad k))).toReal ≤
      (2 * rad k) ^ 2 - (rad k / 2 - 2 * margin k) ^ 2 :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le).trans_eq (ENNReal.toReal_ofReal hdiff_nn)
  have hball_toReal : (volume (Metric.ball (0 : Fin 2 → ℝ) (rad k))).toReal =
      4 * (rad k) ^ 2 := by
    rw [hball_vol, ENNReal.toReal_ofReal (sq_nonneg _)]; ring
  have hmargin_bd : (rad k / 4) ^ 2 ≤ (rad k / 2 - 2 * margin k) ^ 2 := by
    have hml := margin_le k
    have hr := rad_pos k
    nlinarith
  have hbound : (volume (E' ∩ Metric.ball (0 : Fin 2 → ℝ) (rad k))).toReal /
      (volume (Metric.ball (0 : Fin 2 → ℝ) (rad k))).toReal ≤ 63 / 64 := by
    rw [hball_toReal, div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) (sq_pos_of_pos (rad_pos k)))]
    nlinarith
  have hclose := hδ1' (rad_pos k) (by rw [Real.dist_eq, sub_zero, abs_of_pos (rad_pos k)]; exact hkr1)
  rw [Real.dist_eq] at hclose
  have := (abs_lt.mp hclose).1
  linarith

private lemma part3_counterexample :
    ∃ f : (Fin 2 → ℝ) → (Fin 1 → ℝ),
      (∀ x : Fin 2 → ℝ, x ≠ 0 → DifferentiableAt ℝ f x) ∧
      (∀ (x : Fin 2 → ℝ) (i : Fin 2),
        DifferentiableAt ℝ (fun t : ℝ => f (Function.update x i t)) (x i)) ∧
      (∃ E : Set (Fin 2 → ℝ), 0 ∈ E ∧ MeasurableSet E ∧ HasDensityOneAt E 0 ∧
        ∀ (i : Fin 2) (x : Fin 2 → ℝ), x ∈ E →
          deriv (fun t : ℝ => f (Function.update x i t)) (x i) = 0) ∧
      (∀ i : Fin 2,
        ApproxContinuousAt
          (fun x : Fin 2 → ℝ => deriv (fun t : ℝ => f (Function.update x i t)) (x i)) 0) ∧
      ¬ ApproxContinuousAt f 0 ∧
      ¬ ApproxDifferentiableAt f 0 := by
  refine ⟨counterF,
    fun x hx => counterF_differentiableAt_of_ne_zero hx,
    counterF_partial_exists_everywhere,
    ⟨goodSet, zero_mem_goodSet, measurableSet_goodSet, goodSet_hasDensityOne,
      fun i x hx => counterF_partial_eq_zero_on_goodSet i hx⟩,
    ?_,
    counterF_not_approxContinuous,
    fun h => counterF_not_approxContinuous (part2_approxDiff_imp_cont 2 1 counterF 0 h)⟩
  intro i
  refine ⟨goodSet, goodSet_hasDensityOne, ?_⟩
  have hconst : EqOn (fun x : Fin 2 → ℝ => deriv (fun t : ℝ => counterF (Function.update x i t)) (x i))
      (fun _ => 0) goodSet :=
    fun x hx => counterF_partial_eq_zero_on_goodSet i hx
  have h0 : deriv (fun t : ℝ => counterF (Function.update (0 : Fin 2 → ℝ) i t)) ((0 : Fin 2 → ℝ) i) = 0 :=
    counterF_partial_eq_zero_on_goodSet i zero_mem_goodSet
  exact (continuousWithinAt_const (b := (0 : Fin 1 → ℝ))).congr hconst h0

end OMA.S_mo_506535_c2_Proof

theorem OMA.solution : type_of% @OMA.S_mo_506535_c2.main :=
  ⟨OMA.S_mo_506535_c2_Proof.part1_textbook,
   OMA.S_mo_506535_c2_Proof.part2_approxDiff_imp_cont,
   OMA.S_mo_506535_c2_Proof.part3_counterexample⟩
