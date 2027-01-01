import OMAStatements.S_arxiv_2207_09757_c2
import Mathlib

namespace Ball

open OMA.S_arxiv_2207_09757_c2 Real Set MeasureTheory

section coef
variable {κ ν γ c : ℝ}

lemma hasDeriv_sinh (k r : ℝ) : HasDerivAt (fun r => sinh (k * r)) (k * cosh (k * r)) r := by
  have := (hasDerivAt_id r).const_mul k |>.sinh
  simpa [mul_comm] using this

lemma hasDeriv_cosh (k r : ℝ) : HasDerivAt (fun r => cosh (k * r)) (k * sinh (k * r)) r := by
  have := (hasDerivAt_id r).const_mul k |>.cosh
  simpa [mul_comm] using this

lemma hasDeriv_P (hκ : 0 < κ) (r : ℝ) :
    HasDerivAt (fun r => sinh (2 * κ * r) / (4 * κ) - r / 2) (sinh (κ * r) ^ 2) r := by
  have h := ((hasDeriv_sinh (2 * κ) r).div_const (4 * κ)).sub ((hasDerivAt_id r).div_const 2)
  refine HasDerivAt.congr_deriv (h) ?_
  have h2 := cosh_two_mul (κ * r)
  have h3 := cosh_sq (κ * r)
  rw [show 2 * κ * r = 2 * (κ * r) by ring, h2, h3]
  field_simp; ring

lemma hasDeriv_D (hκ : 0 < κ) (r : ℝ) : HasDerivAt (D κ γ) (γ * sinh (κ * r) ^ 2) r :=
  ((hasDeriv_P hκ r).const_mul γ).const_add 1

lemma P_nonneg (hκ : 0 < κ) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ sinh (2 * κ * r) / (4 * κ) - r / 2 := by
  have hm : Monotone (fun r => sinh (2 * κ * r) / (4 * κ) - r / 2) :=
    monotone_of_deriv_nonneg (fun r => (hasDeriv_P hκ r).differentiableAt)
      (fun r => by rw [(hasDeriv_P hκ r).deriv]; positivity)
  simpa using hm hr

lemma D_ge (hκ : 0 < κ) (hγ : 0 < γ) {r : ℝ} (hr : 0 ≤ r) : 1 ≤ D κ γ r := by
  have := mul_nonneg hγ.le (P_nonneg hκ hr)
  simp only [D]; linarith

noncomputable def h (κ γ r : ℝ) : ℝ := sinh (κ * r) / D κ γ r
noncomputable def h1 (κ γ r : ℝ) : ℝ := κ * cosh (κ * r) / D κ γ r - γ * sinh (κ * r) ^ 3 / D κ γ r ^ 2

lemma hasDeriv_h (hκ : 0 < κ) {r : ℝ} (hD : D κ γ r ≠ 0) : HasDerivAt (h κ γ) (h1 κ γ r) r := by
  have := (hasDeriv_sinh κ r).div (hasDeriv_D (γ := γ) hκ r) hD
  refine HasDerivAt.congr_deriv (this) ?_
  simp only [h1]; field_simp

lemma hasDeriv_h1 (hκ : 0 < κ) {r : ℝ} (hD : D κ γ r ≠ 0) :
    HasDerivAt (h1 κ γ) ((κ ^ 2 - c - coeff κ γ c r) * h κ γ r) r := by
  have a := ((hasDeriv_cosh κ r).const_mul κ).div (hasDeriv_D (γ := γ) hκ r) hD
  have b := (((hasDeriv_sinh κ r).pow 3).const_mul γ).div ((hasDeriv_D (γ := γ) hκ r).pow 2) (pow_ne_zero 2 hD)
  refine HasDerivAt.congr_deriv (a.sub b) ?_
  simp only [coeff, h, Pi.pow_apply]
  rw [show 2 * κ * r = 2 * (κ * r) by ring, sinh_two_mul]
  field_simp; ring

lemma coeff_eq {r : ℝ} (hD : D κ γ r ≠ 0) : coeff κ γ c r + c =
    2 * γ * (κ * cosh (κ * r) * h κ γ r + sinh (κ * r) * h1 κ γ r) := by
  simp only [coeff, h, h1]
  rw [show 2 * κ * r = 2 * (κ * r) by ring, sinh_two_mul]
  field_simp; ring

/-! the unstable mode -/

noncomputable def Q (κ ν r : ℝ) : ℝ :=
  (κ * cosh (κ * r) * sinh (ν * r) - ν * sinh (κ * r) * cosh (ν * r)) / (κ ^ 2 - ν ^ 2)

lemma hasDeriv_Q (h : κ ^ 2 - ν ^ 2 ≠ 0) (r : ℝ) : HasDerivAt (Q κ ν) (sinh (κ * r) * sinh (ν * r)) r := by
  have := ((((hasDeriv_cosh κ r).const_mul κ).mul (hasDeriv_sinh ν r)).sub
    (((hasDeriv_sinh κ r).const_mul ν).mul (hasDeriv_cosh ν r))).div_const (κ ^ 2 - ν ^ 2)
  refine HasDerivAt.congr_deriv (this) ?_
  field_simp; ring

lemma Q_pos (hν : 0 < ν) (hνκ : ν < κ) {r : ℝ} (hr : 0 < r) : 0 < Q κ ν r := by
  have hne : κ ^ 2 - ν ^ 2 ≠ 0 := by nlinarith
  have hm : StrictMonoOn (Q κ ν) (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun x _ => (hasDeriv_Q hne x).continuousAt.continuousWithinAt)
    intro x hx
    rw [interior_Ici] at hx
    have hx : 0 < x := hx
    rw [(hasDeriv_Q hne x).deriv]
    exact mul_pos (sinh_pos_iff.2 (mul_pos (hν.trans hνκ) hx)) (sinh_pos_iff.2 (mul_pos hν hx))
  have := hm (mem_Ici.2 (le_refl (0 : ℝ))) hr.le hr
  simpa [Q] using this

/-- `sinh(κ·)/sinh(ν·)` increases. -/
lemma ratio (hν : 0 < ν) (hνκ : ν < κ) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    sinh ν * sinh (κ * r) < sinh κ * sinh (ν * r) := by
  have hpos : ∀ x : ℝ, 0 < x → 0 < sinh (ν * x) := fun x hx => sinh_pos_iff.2 (mul_pos hν hx)
  have hd : ∀ x : ℝ, 0 < x → HasDerivAt (fun x => sinh (κ * x) / sinh (ν * x))
      ((κ * cosh (κ * x) * sinh (ν * x) - sinh (κ * x) * (ν * cosh (ν * x))) / sinh (ν * x) ^ 2) x :=
    fun x hx => (hasDeriv_sinh κ x).div (hasDeriv_sinh ν x) (hpos x hx).ne'
  have hm : StrictMonoOn (fun x => sinh (κ * x) / sinh (ν * x)) (Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    intro x hx
    rw [interior_Ioi] at hx
    rw [(hd x hx).deriv]
    refine div_pos ?_ (pow_pos (hpos x hx) 2)
    have h1 := Q_pos hν hνκ hx
    have h2 : 0 < κ ^ 2 - ν ^ 2 := by nlinarith
    rw [Q] at h1
    have h3 := (div_pos_iff_of_pos_right h2).1 h1
    linarith
  have := hm hr (show (0 : ℝ) < 1 by norm_num) hr1
  simp only [mul_one] at this
  have h1 := hpos 1 one_pos
  rw [mul_one] at h1
  rw [div_lt_div_iff₀ (hpos r hr) h1] at this
  linarith

lemma B_pos (hν : 0 < ν) (hνκ : ν < κ) :
    0 < sinh κ * Q κ ν 1 - sinh ν * (sinh (2 * κ * 1) / (4 * κ) - 1 / 2) := by
  have hκ := hν.trans hνκ
  have hne : κ ^ 2 - ν ^ 2 ≠ 0 := by nlinarith
  have hd : ∀ x, HasDerivAt (fun x => sinh κ * Q κ ν x - sinh ν * (sinh (2 * κ * x) / (4 * κ) - x / 2))
      (sinh κ * (sinh (κ * x) * sinh (ν * x)) - sinh ν * sinh (κ * x) ^ 2) x := fun x =>
    ((hasDeriv_Q hne x).const_mul _).sub ((hasDeriv_P hκ x).const_mul _)
  have hm := strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) 1)
    (f := fun x => sinh κ * Q κ ν x - sinh ν * (sinh (2 * κ * x) / (4 * κ) - x / 2))
    (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x hx => by
      rw [interior_Icc] at hx
      rw [(hd x).deriv]
      have h1 := ratio hν hνκ hx.1 hx.2
      have h2 : 0 < sinh (κ * x) := sinh_pos_iff.2 (mul_pos hκ hx.1)
      nlinarith)
  have := hm (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) one_pos
  simpa [Q] using this

noncomputable def psi (κ ν γ r : ℝ) : ℝ := sinh (ν * r) - γ * (h κ γ r * Q κ ν r)
noncomputable def psi1 (κ ν γ r : ℝ) : ℝ :=
  ν * cosh (ν * r) - γ * (h1 κ γ r * Q κ ν r + h κ γ r * (sinh (κ * r) * sinh (ν * r)))

lemma hasDeriv_psi (hκ : 0 < κ) (hne : κ ^ 2 - ν ^ 2 ≠ 0) {r : ℝ} (hD : D κ γ r ≠ 0) :
    HasDerivAt (psi κ ν γ) (psi1 κ ν γ r) r :=
  (hasDeriv_sinh ν r).sub (((hasDeriv_h hκ hD).mul (hasDeriv_Q hne r)).const_mul γ)

lemma hasDeriv_psi1 (hκ : 0 < κ) (hne : κ ^ 2 - ν ^ 2 ≠ 0) {r : ℝ} (hD : D κ γ r ≠ 0) :
    HasDerivAt (psi1 κ ν γ) ((ν ^ 2 - c - coeff κ γ c r) * psi κ ν γ r) r := by
  have := ((hasDeriv_cosh ν r).const_mul ν).sub ((((hasDeriv_h1 (c := c) hκ hD).mul (hasDeriv_Q hne r)).add
    ((hasDeriv_h hκ hD).mul ((hasDeriv_sinh κ r).mul (hasDeriv_sinh ν r)))).const_mul γ)
  refine HasDerivAt.congr_deriv (this) ?_
  have e := coeff_eq (c := c) hD
  have e2 : (κ ^ 2 - ν ^ 2) * Q κ ν r =
      κ * cosh (κ * r) * sinh (ν * r) - ν * sinh (κ * r) * cosh (ν * r) := by
    rw [Q, mul_div_cancel₀ _ hne]
  simp only [psi, Pi.mul_apply]
  linear_combination (sinh (ν * r)) * e - γ * h κ γ r * e2

end coef

/-! functions on `(0, ∞) × [0, 1]` -/

/-- joint continuity on the strip -/
def CO (g : ℝ → ℝ → ℝ) : Prop := ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (Ioi 0 ×ˢ Icc 0 1)

lemma CO.slice {g : ℝ → ℝ → ℝ} (hg : CO g) {t : ℝ} (ht : 0 < t) : ContinuousOn (g t) (Icc 0 1) :=
  hg.comp (f := fun r => (t, r)) (by fun_prop) fun _ hr => ⟨ht, hr⟩

lemma CO.add {f g : ℝ → ℝ → ℝ} (hf : CO f) (hg : CO g) : CO fun t r => f t r + g t r := ContinuousOn.add hf hg
lemma CO.sub {f g : ℝ → ℝ → ℝ} (hf : CO f) (hg : CO g) : CO fun t r => f t r - g t r := ContinuousOn.sub hf hg
lemma CO.mul {f g : ℝ → ℝ → ℝ} (hf : CO f) (hg : CO g) : CO fun t r => f t r * g t r := ContinuousOn.mul hf hg
lemma CO.cmul {f : ℝ → ℝ → ℝ} (a : ℝ) (hf : CO f) : CO fun t r => a * f t r := ContinuousOn.mul continuousOn_const hf
lemma CO.sq {f : ℝ → ℝ → ℝ} (hf : CO f) : CO fun t r => f t r ^ 2 := ContinuousOn.pow hf 2

lemma CO.const {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) : CO fun _ r => f r :=
  hf.comp continuousOn_snd fun _ hp => hp.2

lemma CO.extend {g : ℝ → ℝ → ℝ} (hg : CO g) {δ : ℝ} (hδ : 0 < δ) :
    Continuous fun p : ℝ × ℝ => g (max p.1 δ) (projIcc 0 1 zero_le_one p.2) :=
  hg.comp_continuous (f := fun p : ℝ × ℝ => (max p.1 δ, (projIcc (0 : ℝ) 1 zero_le_one p.2 : ℝ)))
    (by fun_prop) fun p => ⟨lt_of_lt_of_le hδ (le_max_right _ _), (projIcc 0 1 zero_le_one p.2).2⟩

lemma int_ext {g : ℝ → ℝ → ℝ} {δ t r : ℝ} (ht : δ ≤ t) (hr : r ∈ Icc (0 : ℝ) 1) :
    ∫ x in (0 : ℝ)..r, g (max t δ) (projIcc 0 1 zero_le_one x) = ∫ x in (0 : ℝ)..r, g t x := by
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le hr.1] at hx
  simp only [max_eq_left ht]
  rw [projIcc_of_mem _ ⟨hx.1, hx.2.trans hr.2⟩]

lemma CO.prim {g : ℝ → ℝ → ℝ} (hg : CO g) : CO fun t r => ∫ x in (0 : ℝ)..r, g t x := by
  rintro ⟨t, r⟩ ⟨ht, hr⟩
  have ht : 0 < t := ht
  have hδ : 0 < t / 2 := by positivity
  have hc := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun (p : ℝ × ℝ) x => g (max p.1 (t / 2)) (projIcc 0 1 zero_le_one x)) (μ := volume) (a₀ := 0)
    (s := fun p : ℝ × ℝ => p.2)
    ((hg.extend hδ).comp (f := fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.2)) (by fun_prop)) continuous_snd
  refine (hc.continuousAt.continuousWithinAt).congr_of_eventuallyEq ?_ (int_ext (by linarith) hr).symm
  have hn : ∀ᶠ p : ℝ × ℝ in nhdsWithin (t, r) (Ioi 0 ×ˢ Icc 0 1), t / 2 < p.1 :=
    (continuous_fst.tendsto' (t, r) t rfl).eventually (lt_mem_nhds (by linarith)) |>.filter_mono nhdsWithin_le_nhds
  filter_upwards [hn, self_mem_nhdsWithin] with p hp hp2
  exact (int_ext hp.le hp2.2).symm

lemma deriv_int {F F' : ℝ → ℝ → ℝ} (hF : CO F) (hF' : CO F')
    (hd : ∀ t > 0, ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s => F s r) (F' t r) t) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    {t : ℝ} (ht : 0 < t) : HasDerivAt (fun t => ∫ r in (0 : ℝ)..x, F t r) (∫ r in (0 : ℝ)..x, F' t r) t := by
  have hsub : uIoc 0 x ⊆ Icc (0 : ℝ) 1 := fun r hr => by
    rw [uIoc_of_le hx.1] at hr; exact ⟨hr.1.le, hr.2.trans hx.2⟩
  have hsub' : uIcc 0 x ⊆ Icc (0 : ℝ) 1 := fun r hr => by
    rw [uIcc_of_le hx.1] at hr; exact ⟨hr.1, hr.2.trans hx.2⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hF'.mono (prod_mono (fun s hs => lt_of_lt_of_le (by positivity) hs.1) subset_rfl) :
      ContinuousOn (fun p : ℝ × ℝ => F' p.1 p.2) (Icc (t / 2) (2 * t) ×ˢ Icc 0 1))
  have hnhds : Icc (t / 2) (2 * t) ∈ nhds t := Icc_mem_nhds (by linarith) (by linarith)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := F) (F' := F') (x₀ := t) (s := Icc (t / 2) (2 * t)) (bound := fun _ => C) hnhds ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [lt_mem_nhds ht] with s hs
    exact (((hF.slice hs).mono hsub).aestronglyMeasurable measurableSet_uIoc)
  · exact ((hF.slice ht).mono hsub').intervalIntegrable
  · exact (((hF'.slice ht).mono hsub).aestronglyMeasurable measurableSet_uIoc)
  · exact Filter.Eventually.of_forall fun r hr s hs => hC (s, r) ⟨hs, hsub hr⟩
  · exact intervalIntegrable_const
  · exact Filter.Eventually.of_forall fun r hr s hs => hd s (lt_of_lt_of_le (by positivity) hs.1) r (hsub hr)

lemma sq_int_le {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    (∫ x in (0 : ℝ)..r, |g x|) ^ 2 ≤ ∫ x in (0 : ℝ)..1, g x ^ 2 := by
  have hi : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 1) → IntervalIntegrable f volume 0 1 := fun hf =>
    ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le zero_le_one])
  set a := ∫ x in (0 : ℝ)..1, |g x| with ha
  have h1 : ∫ x in (0 : ℝ)..r, |g x| ≤ a := by
    apply intervalIntegral.integral_mono_interval le_rfl hr.1 hr.2
      (Filter.Eventually.of_forall fun x => abs_nonneg _) (hi hg.abs)
  have h0 : 0 ≤ ∫ x in (0 : ℝ)..r, |g x| := intervalIntegral.integral_nonneg hr.1 fun _ _ => abs_nonneg _
  have h2 : 0 ≤ ∫ x in (0 : ℝ)..1, (|g x| - a) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
  have h3 : ∫ x in (0 : ℝ)..1, (|g x| - a) ^ 2 = (∫ x in (0 : ℝ)..1, g x ^ 2) - 2 * a * a + a ^ 2 := by
    have : ∀ x, (|g x| - a) ^ 2 = g x ^ 2 - 2 * a * |g x| + a ^ 2 := fun x => by
      rw [sub_sq, sq_abs]; ring
    simp only [this]
    rw [intervalIntegral.integral_add (f := fun x => g x ^ 2 - 2 * a * |g x|) (g := fun _ => a ^ 2)
        (hi (by fun_prop)) (by simp),
      intervalIntegral.integral_sub (f := fun x => g x ^ 2) (g := fun x => 2 * a * |g x|)
        (hi (by fun_prop)) (hi (by fun_prop)), intervalIntegral.integral_const_mul]
    simp [ha]
  nlinarith

/-- `L²` bound of a rank-one Volterra perturbation -/
lemma volterra_bound {g z p q : ℝ → ℝ} {A : ℝ} (hg : ContinuousOn g (Icc 0 1)) (hz : ContinuousOn z (Icc 0 1))
    (hp : ∀ r ∈ Icc (0 : ℝ) 1, |p r| ≤ A) (hq : ∀ r ∈ Icc (0 : ℝ) 1, |q r| ≤ A)
    (hzg : ∀ r ∈ Icc (0 : ℝ) 1, z r = g r + p r * ∫ x in (0 : ℝ)..r, q x * g x) :
    ∫ r in (0 : ℝ)..1, z r ^ 2 ≤ (2 + 2 * A ^ 4) * ∫ r in (0 : ℝ)..1, g r ^ 2 := by
  have hi : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 1) → IntervalIntegrable f volume 0 1 := fun hf =>
    ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le zero_le_one])
  have hA : 0 ≤ A := (abs_nonneg _).trans (hp 0 (by simp))
  set I := ∫ r in (0 : ℝ)..1, g r ^ 2 with hI
  have h1 : ∀ r ∈ Icc (0 : ℝ) 1, z r ^ 2 ≤ 2 * g r ^ 2 + 2 * A ^ 4 * I := by
    intro r hr
    have hs := sq_int_le hg hr
    have hsub : Icc 0 r ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hr.2
    have h2 : |∫ x in (0 : ℝ)..r, q x * g x| ≤ A * ∫ x in (0 : ℝ)..r, |g x| := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.abs_integral_le_integral_abs hr.1 |>.trans ?_
      by_cases hqi : IntervalIntegrable (fun x => |q x * g x|) volume 0 r
      · refine intervalIntegral.integral_mono_on hr.1 hqi ?_ fun x hx => ?_
        · exact ContinuousOn.intervalIntegrable (by
            rw [uIcc_of_le hr.1]; exact (continuousOn_const.mul (hg.mono hsub).abs))
        · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hq x (hsub hx)) (abs_nonneg _)
      · rw [intervalIntegral.integral_undef hqi]
        exact intervalIntegral.integral_nonneg hr.1 fun _ _ => by positivity
    have h0 : 0 ≤ ∫ x in (0 : ℝ)..r, |g x| := intervalIntegral.integral_nonneg hr.1 fun _ _ => abs_nonneg _
    have h3 : (p r * ∫ x in (0 : ℝ)..r, q x * g x) ^ 2 ≤ A ^ 4 * I := by
      rw [← sq_abs, abs_mul]
      calc (|p r| * |∫ x in (0 : ℝ)..r, q x * g x|) ^ 2 ≤ (A * (A * ∫ x in (0 : ℝ)..r, |g x|)) ^ 2 := by
            have := hp r hr
            gcongr
        _ = A ^ 4 * (∫ x in (0 : ℝ)..r, |g x|) ^ 2 := by ring
        _ ≤ _ := by gcongr
    rw [hzg r hr]
    nlinarith [sq_nonneg (g r - p r * ∫ x in (0 : ℝ)..r, q x * g x)]
  have h2 := intervalIntegral.integral_mono_on zero_le_one (hi (hz.pow 2))
    (((hi (hg.pow 2)).const_mul 2).add intervalIntegrable_const) h1
  refine h2.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_add ((hi (hg.pow 2)).const_mul 2) intervalIntegrable_const,
    intervalIntegral.integral_const_mul]
  simp [hI]; ring

section decay
variable {κ γ c : ℝ}

lemma cont_h (hκ : 0 < κ) (hγ : 0 < γ) : ContinuousOn (h κ γ) (Icc 0 1) := fun r hr =>
  (hasDeriv_h hκ (by have := D_ge hκ hγ hr.1; positivity)).continuousAt.continuousWithinAt

lemma cont_h1 (hκ : 0 < κ) (hγ : 0 < γ) : ContinuousOn (h1 κ γ) (Icc 0 1) := fun r hr =>
  (hasDeriv_h1 (c := 0) hκ (by have := D_ge hκ hγ hr.1; positivity)).continuousAt.continuousWithinAt

lemma cont_coeff (hκ : 0 < κ) (hγ : 0 < γ) : ContinuousOn (coeff κ γ c) (Icc 0 1) := by
  have h2 : ContinuousOn (fun r => 2 * γ * (κ * cosh (κ * r) * h κ γ r + sinh (κ * r) * h1 κ γ r) - c) (Icc 0 1) :=
    ((continuousOn_const.mul (((by fun_prop : Continuous fun r => κ * cosh (κ * r)).continuousOn.mul
      (cont_h hκ hγ)).add ((by fun_prop : Continuous fun r => sinh (κ * r)).continuousOn.mul
      (cont_h1 hκ hγ)))).sub continuousOn_const)
  refine h2.congr fun r hr => ?_
  have := coeff_eq (κ := κ) (γ := γ) (c := c) (r := r) (by have := D_ge hκ hγ hr.1; positivity)
  simp only; linarith

lemma decay (hκ : 0 < κ) (hγ : 0 < γ) {v vt vr vrr : ℝ → ℝ → ℝ} (cv : CO v) (cvt : CO vt) (cvr : CO vr)
    (cvrr : CO vrr) (dt : ∀ t > 0, ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s => v s r) (vt t r) t)
    (v0 : ∀ t > 0, v t 0 = 0)
    (dr : ∀ t > 0, ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt (v t) (vr t r) r ∧ HasDerivAt (vr t) (vrr t r) r ∧
        vt t r = vrr t r + coeff κ γ c r * v t r)
    (bd : ∀ t > 0, v t 1 + γ * sinh κ * ∫ x in (0 : ℝ)..1, h κ γ x * v t x = 0)
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    ∫ r in (0 : ℝ)..1, v t r ^ 2 ≤ (2 + 2 * (max 1 γ * sinh κ) ^ 4) ^ 2 * exp (-2 * c * (t - s)) *
      ∫ r in (0 : ℝ)..1, v s r ^ 2 := by
  have hi : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 1) → IntervalIntegrable f volume 0 1 := fun hf =>
    ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le zero_le_one])
  have hD : ∀ r ∈ Icc (0 : ℝ) 1, D κ γ r ≠ 0 := fun r hr => by have := D_ge hκ hγ hr.1; positivity
  have hIoo : ∀ {r : ℝ}, r ∈ Ioo (0 : ℝ) 1 → r ∈ Icc (0 : ℝ) 1 := fun hr => ⟨hr.1.le, hr.2.le⟩
  have cf : CO fun _ r => sinh (κ * r) := CO.const (by fun_prop)
  have cf' : CO fun _ r => κ * cosh (κ * r) := CO.const (by fun_prop)
  have ch := CO.const (cont_h hκ hγ)
  have ch1 := CO.const (cont_h1 hκ hγ)
  have cq := CO.const (cont_coeff (c := c) hκ hγ)
  let m : ℝ → ℝ → ℝ := fun t r => ∫ x in (0 : ℝ)..r, h κ γ x * v t x
  have cm : CO m := CO.prim (ch.mul cv)
  let mt : ℝ → ℝ → ℝ := fun t r => h κ γ r * vr t r - Ball.h1 κ γ r * v t r + (κ ^ 2 - c) * m t r
  have cmt : CO mt := ((ch.mul cvr).sub (ch1.mul cv)).add (CO.cmul _ cm)
  -- `m_r`
  have dmr : ∀ t > 0, ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt (m t) (h κ γ r * v t r) r := by
    intro t ht r hr
    have hc : ContinuousOn (fun x => h κ γ x * v t x) (Icc 0 1) := (ch.mul cv).slice ht
    have hnh : Icc (0 : ℝ) 1 ∈ nhds r := Icc_mem_nhds hr.1 hr.2
    exact intervalIntegral.integral_hasDerivAt_right
      (ContinuousOn.intervalIntegrable (hc.mono (by
        rw [uIcc_of_le hr.1.le]; exact Icc_subset_Icc_right hr.2.le)))
      (ContinuousOn.stronglyMeasurableAtFilter_nhdsWithin hc measurableSet_Icc r |>.filter_mono (by rw [nhdsWithin_eq_nhds.2 hnh])) (hc.continuousAt hnh)
  -- `m_t`
  have dmt : ∀ t > 0, ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s => m s r) (mt t r) t := by
    intro t ht r hr
    have h1 := deriv_int (F := fun t x => h κ γ x * v t x) (F' := fun t x => h κ γ x * vt t x)
      (ch.mul cv) (ch.mul cvt) (fun t ht r hr => (dt t ht r hr).const_mul _) hr ht
    refine HasDerivAt.congr_deriv (h1) ?_
    have hsub : Icc 0 r ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hr.2
    have hcont : ContinuousOn (fun x => h κ γ x * vr t x - Ball.h1 κ γ x * v t x) (Icc 0 1) :=
      ((ch.mul cvr).sub (ch1.mul cv)).slice ht
    have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1 (hcont.mono hsub)
      (f' := fun x => h κ γ x * vt t x - (κ ^ 2 - c) * (h κ γ x * v t x)) (fun x hx => by
        have hx' : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans_le hr.2⟩
        obtain ⟨d1, d2, d3⟩ := dr t ht x hx'
        have := ((hasDeriv_h hκ (hD x (hIoo hx'))).mul d2).sub
          ((hasDeriv_h1 (c := c) hκ (hD x (hIoo hx'))).mul d1)
        refine HasDerivAt.congr_deriv (this) ?_
        rw [d3]; ring)
      (ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le hr.1]
        exact (((ch.mul cvt).sub (CO.cmul _ (ch.mul cv))).slice ht).mono hsub))
    have i1 : IntervalIntegrable (fun x => h κ γ x * vt t x) volume 0 r :=
      ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hr.1]; exact ((ch.mul cvt).slice ht).mono hsub)
    have i2 : IntervalIntegrable (fun x => h κ γ x * v t x) volume 0 r :=
      ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hr.1]; exact ((ch.mul cv).slice ht).mono hsub)
    rw [intervalIntegral.integral_sub i1 (i2.const_mul _), intervalIntegral.integral_const_mul, v0 t ht,
      show h κ γ 0 = 0 by simp [h]] at hI
    simp only [mt, m]
    linarith
  let w : ℝ → ℝ → ℝ := fun t r => v t r + γ * (sinh (κ * r) * m t r)
  let wt : ℝ → ℝ → ℝ := fun t r => vt t r + γ * (sinh (κ * r) * mt t r)
  let wr : ℝ → ℝ → ℝ := fun t r => vr t r + γ * (κ * cosh (κ * r) * m t r + sinh (κ * r) * (h κ γ r * v t r))
  have cw : CO w := cv.add (CO.cmul _ (cf.mul cm))
  have cwt : CO wt := cvt.add (CO.cmul _ (cf.mul cmt))
  have cwr : CO wr := cvr.add (CO.cmul _ ((cf'.mul cm).add (cf.mul (ch.mul cv))))
  have dwt : ∀ t > 0, ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s => w s r) (wt t r) t := fun t ht r hr =>
    (dt t ht r hr).add (((dmt t ht r hr).const_mul _).const_mul _)
  have dwr : ∀ t > 0, ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt (w t) (wr t r) r := fun t ht r hr =>
    (dr t ht r hr).1.add (((hasDeriv_sinh κ r).mul (dmr t ht r hr)).const_mul γ)
  have dwrr : ∀ t > 0, ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt (wr t) (wt t r + c * w t r) r := by
    intro t ht r hr
    obtain ⟨d1, d2, d3⟩ := dr t ht r hr
    have hDr := hD r (hIoo hr)
    have := d2.add ((((((hasDeriv_cosh κ r).const_mul κ).mul (dmr t ht r hr))).add
      ((hasDeriv_sinh κ r).mul ((hasDeriv_h hκ hDr).mul d1))).const_mul γ)
    refine HasDerivAt.congr_deriv (this) ?_
    have e := coeff_eq (c := c) hDr
    simp only [wt, w, mt, d3, Pi.mul_apply]
    linear_combination (-v t r) * e
  have w0 : ∀ t > 0, w t 0 = 0 := fun t ht => by simp [w, v0 t ht]
  have w1 : ∀ t > 0, w t 1 = 0 := fun t ht => by
    have := bd t ht
    simp only [w, m, mul_one]; linarith
  let E : ℝ → ℝ := fun t => ∫ r in (0 : ℝ)..1, w t r ^ 2
  have dE : ∀ t > 0, HasDerivAt E (∫ r in (0 : ℝ)..1, 2 * w t r * wt t r) t := fun t ht =>
    deriv_int (F := fun t r => w t r ^ 2) (F' := fun t r => 2 * w t r * wt t r) cw.sq
      ((CO.cmul 2 cw).mul cwt) (fun t ht r hr => by
        refine HasDerivAt.congr_deriv ((dwt t ht r hr).pow 2) ?_
        simp) (right_mem_Icc.2 zero_le_one) ht
  have dE' : ∀ t > 0, (∫ r in (0 : ℝ)..1, 2 * w t r * wt t r) ≤ -2 * c * E t := by
    intro t ht
    have hw := cw.slice ht
    have hwt := cwt.slice ht
    have hwr := cwr.slice ht
    have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one (hw.mul hwr)
      (fun r hr => (dwr t ht r hr).mul (dwrr t ht r hr))
      (hi (by fun_prop))
    simp only [Pi.mul_apply, w0 t ht, w1 t ht, zero_mul, sub_zero] at hI
    have hp : 0 ≤ ∫ r in (0 : ℝ)..1, wr t r ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
    have hsplit : ∫ r in (0 : ℝ)..1, (wr t r * wr t r + w t r * (wt t r + c * w t r)) =
        (∫ r in (0 : ℝ)..1, wr t r ^ 2) + ((∫ r in (0 : ℝ)..1, 2 * w t r * wt t r) / 2 + c * E t) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_div,
        ← intervalIntegral.integral_add (f := fun r => 2 * w t r * wt t r / 2) (g := fun r => c * w t r ^ 2)
          (hi (by fun_prop)) (hi (by fun_prop)),
        ← intervalIntegral.integral_add (f := fun r => wr t r ^ 2)
          (g := fun r => 2 * w t r * wt t r / 2 + c * w t r ^ 2) (hi (by fun_prop)) (hi (by fun_prop))]
      refine intervalIntegral.integral_congr fun r _ => ?_
      ring
    rw [hsplit] at hI
    linarith
  have hmono : AntitoneOn (fun t => exp (2 * c * t) * E t) (Ioi 0) := by
    have hd : ∀ t > 0, HasDerivAt (fun t => exp (2 * c * t) * E t)
        (exp (2 * c * t) * (2 * c) * E t + exp (2 * c * t) * ∫ r in (0 : ℝ)..1, 2 * w t r * wt t r) t := fun t ht => by
      have h1 : HasDerivAt (fun t => exp (2 * c * t)) (exp (2 * c * t) * (2 * c)) t := by
        simpa using ((hasDerivAt_id t).const_mul (2 * c)).exp
      exact h1.mul (dE t ht)
    apply antitoneOn_of_deriv_nonpos (convex_Ioi 0) (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => by rw [interior_Ioi] at ht; exact (hd t ht).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [interior_Ioi] at ht
    rw [(hd t ht).deriv]
    have := dE' t ht
    nlinarith [exp_pos (2 * c * t)]
  have hE := hmono (show s ∈ Ioi 0 from hs) (show t ∈ Ioi 0 from hs.trans_le hst) hst
  have hE2 : E t ≤ exp (-2 * c * (t - s)) * E s := by
    have e1 : exp (-2 * c * (t - s)) = exp (2 * c * s) / exp (2 * c * t) := by rw [← exp_sub]; congr 1; ring
    rw [e1, div_mul_eq_mul_div, le_div_iff₀ (exp_pos _), mul_comm]; exact hE
  -- equivalence of norms
  set A := max 1 γ * sinh κ with hA
  have hsκ : 0 < sinh κ := sinh_pos_iff.2 hκ
  have hf1 : ∀ r ∈ Icc (0 : ℝ) 1, 0 ≤ sinh (κ * r) ∧ sinh (κ * r) ≤ sinh κ := fun r hr =>
    ⟨sinh_nonneg_iff.2 (mul_nonneg hκ.le hr.1), sinh_le_sinh.2 (by nlinarith [hr.2])⟩
  have hh1 : ∀ r ∈ Icc (0 : ℝ) 1, 0 ≤ h κ γ r ∧ h κ γ r ≤ sinh κ := fun r hr => by
    have h1 := D_ge hκ hγ hr.1
    exact ⟨div_nonneg (hf1 r hr).1 (by linarith), (div_le_self (hf1 r hr).1 h1).trans (hf1 r hr).2⟩
  have b1 : ∀ x : ℝ, 0 ≤ x → x ≤ sinh κ → |x| ≤ A := fun x h0 h1 => by
    rw [abs_of_nonneg h0]; exact h1.trans (le_mul_of_one_le_left hsκ.le (le_max_left _ _))
  have b2 : ∀ x : ℝ, 0 ≤ x → x ≤ sinh κ → |γ * x| ≤ A := fun x h0 h1 => by
    rw [abs_of_nonneg (mul_nonneg hγ.le h0)]; exact mul_le_mul (le_max_right _ _) h1 h0 (by positivity)
  have n1 : E s ≤ (2 + 2 * A ^ 4) * ∫ r in (0 : ℝ)..1, v s r ^ 2 :=
    volterra_bound (p := fun r => γ * sinh (κ * r)) (q := h κ γ) (cv.slice hs) (cw.slice hs)
      (fun r hr => b2 _ (hf1 r hr).1 (hf1 r hr).2) (fun r hr => b1 _ (hh1 r hr).1 (hh1 r hr).2)
      (fun r _ => by simp only [w, m]; ring)
  have ht : 0 < t := hs.trans_le hst
  have n2 : ∫ r in (0 : ℝ)..1, v t r ^ 2 ≤ (2 + 2 * A ^ 4) * E t := by
    refine volterra_bound (p := fun r => -(γ * h κ γ r)) (q := fun r => sinh (κ * r)) (cw.slice ht) (cv.slice ht)
      (fun r hr => by rw [abs_neg]; exact b2 _ (hh1 r hr).1 (hh1 r hr).2)
      (fun r hr => b1 _ (hf1 r hr).1 (hf1 r hr).2) (fun r hr => ?_)
    have hsub : Icc 0 r ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hr.2
    have hDc : ContinuousOn (D κ γ) (Icc 0 1) := fun x _ =>
      (hasDeriv_D hκ x).continuousAt.continuousWithinAt
    have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1 ((hDc.mul (cm.slice ht)).mono hsub)
      (f' := fun x => sinh (κ * x) * w t x) (fun x hx => by
        have hx' : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans_le hr.2⟩
        have := (hasDeriv_D (γ := γ) hκ x).mul (dmr t ht x hx')
        refine HasDerivAt.congr_deriv (this) ?_
        have := hD x (hIoo hx')
        simp only [w, h]; field_simp; ring)
      (ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le hr.1]; exact ((cf.mul cw).slice ht).mono hsub))
    have m0 : m t 0 = 0 := by simp [m]
    simp only [Pi.mul_apply, m0, mul_zero, sub_zero] at hI
    rw [hI]
    have := hD r hr
    simp only [w, h]; field_simp; ring
  have hpos : 0 ≤ 2 + 2 * A ^ 4 := by positivity
  calc _ ≤ (2 + 2 * A ^ 4) * E t := n2
    _ ≤ (2 + 2 * A ^ 4) * (exp (-2 * c * (t - s)) * ((2 + 2 * A ^ 4) * ∫ r in (0 : ℝ)..1, v s r ^ 2)) := by
        gcongr
        exact hE2.trans (by gcongr)
    _ = _ := by ring

end decay

end Ball

open Ball OMA.S_arxiv_2207_09757_c2 Real Set in
theorem OMA.solution : type_of% @OMA.S_arxiv_2207_09757_c2.main := by
  intro κ ν c hν hνκ hc hcν
  have hκ := hν.trans hνκ
  have hne : κ ^ 2 - ν ^ 2 ≠ 0 := by nlinarith
  have hB := B_pos hν hνκ
  have hsν : 0 < sinh ν := sinh_pos_iff.2 hν
  set B := sinh κ * Q κ ν 1 - sinh ν * (sinh (2 * κ * 1) / (4 * κ) - 1 / 2) with hBdef
  have hγ : 0 < sinh ν / B := div_pos hsν hB
  refine ⟨sinh ν / B, hγ, ?_, ?_⟩
  · set γ := sinh ν / B with hγdef
    have hD : ∀ r ∈ Icc (0 : ℝ) 1, D κ γ r ≠ 0 := fun r hr => by have := D_ge hκ hγ hr.1; positivity
    have hpsi1 : psi κ ν γ 1 = 0 := by
      have h1 := hD 1 (right_mem_Icc.2 zero_le_one)
      have h2 : γ * B = sinh ν := div_mul_cancel₀ _ hB.ne'
      have h3 : sinh ν * D κ γ 1 = γ * (sinh κ * Q κ ν 1) := by
        rw [D]; rw [hBdef] at h2; linear_combination -h2
      simp only [psi, h, mul_one]
      field_simp
      linarith
    have cpsi : ContinuousOn (psi κ ν γ) (Icc 0 1) := fun r hr =>
      (hasDeriv_psi hκ hne (hD r hr)).continuousAt.continuousWithinAt
    have cpsi1 : ContinuousOn (psi1 κ ν γ) (Icc 0 1) := fun r hr =>
      (hasDeriv_psi1 (c := c) hκ hne (hD r hr)).continuousAt.continuousWithinAt
    have ce : CO fun t _ => exp ((ν ^ 2 - c) * t) := by unfold CO; fun_prop
    refine ⟨fun r => psi κ ν γ r / r, ⟨fun t r => exp ((ν ^ 2 - c) * t) * psi κ ν γ r,
      fun t r => exp ((ν ^ 2 - c) * t) * ((ν ^ 2 - c) * psi κ ν γ r),
      fun t r => exp ((ν ^ 2 - c) * t) * psi1 κ ν γ r,
      fun t r => exp ((ν ^ 2 - c) * t) * ((ν ^ 2 - c - coeff κ γ c r) * psi κ ν γ r), ?_, ?_⟩, ?_, ?_⟩
    · intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl
      · exact ce.mul (CO.const cpsi)
      · exact ce.mul (CO.const (continuousOn_const.mul cpsi))
      · exact ce.mul (CO.const cpsi1)
      · exact ce.mul (CO.const ((continuousOn_const.sub (cont_coeff hκ hγ)).mul cpsi))
    · intro t ht
      refine ⟨fun r hr => ⟨?_, ?_⟩, fun r hr => ⟨?_, ?_, ?_⟩⟩
      · rcases eq_or_ne r 0 with rfl | h0
        · simp [psi, h]
        · field_simp
      · have h1 : HasDerivAt (fun t => exp ((ν ^ 2 - c) * t)) (exp ((ν ^ 2 - c) * t) * (ν ^ 2 - c)) t := by
          simpa using ((hasDerivAt_id t).const_mul (ν ^ 2 - c)).exp
        refine HasDerivAt.congr_deriv (h1.mul_const (psi κ ν γ r)) ?_; ring
      · exact (hasDeriv_psi hκ hne (hD r ⟨hr.1.le, hr.2.le⟩)).const_mul _
      · exact (hasDeriv_psi1 hκ hne (hD r ⟨hr.1.le, hr.2.le⟩)).const_mul _
      · ring
    · simp [hpsi1]
    · by_contra hall
      push Not at hall
      -- then `psi` vanishes on `(0, 1)`, so its derivative at `0` vanishes
      have hz : ∀ r ∈ Icc (0 : ℝ) 1, psi κ ν γ r = 0 := by
        intro r hr
        rcases eq_or_lt_of_le hr.1 with h0 | h0
        · rw [← h0]; simp [psi, h]
        rcases eq_or_lt_of_le hr.2 with h1 | h1
        · rw [h1]; exact hpsi1
        have := hall r ⟨h0, h1⟩
        exact (div_eq_zero_iff.1 this).resolve_right h0.ne'
      have h0 := hasDeriv_psi hκ hne (hD 0 (left_mem_Icc.2 zero_le_one))
      have h1 : HasDerivWithinAt (psi κ ν γ) 0 (Icc 0 1) 0 :=
        (hasDerivWithinAt_const (0 : ℝ) (Icc (0 : ℝ) 1) (0 : ℝ)).congr hz (hz 0 (left_mem_Icc.2 zero_le_one))
      have h2 := (uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.2 zero_le_one)).eq_deriv _ h0.hasDerivWithinAt h1
      simp [psi1, Q, h] at h2
      exact hν.ne' h2
  · refine ⟨(2 + 2 * (max 1 (sinh ν / B) * sinh κ) ^ 4) ^ 2,
      fun u ⟨v, vt, vr, vrr, hcont, hsol⟩ hbd s t hs hst => ?_⟩
    · have key := decay (c := c) hκ hγ (hcont v (by simp)) (hcont vt (by simp)) (hcont vr (by simp))
        (hcont vrr (by simp)) (fun t ht r hr => ((hsol t ht).1 r hr).2)
        (fun t ht => by rw [((hsol t ht).1 0 (by simp)).1, zero_mul]) (fun t ht => (hsol t ht).2)
        (fun t ht => by
          rw [((hsol t ht).1 1 (by simp)).1, one_mul, hbd t ht, ← intervalIntegral.integral_const_mul,
            ← sub_neg_eq_add, sub_eq_zero, ← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr fun r hr => ?_
          rw [uIcc_of_le zero_le_one] at hr
          simp only [((hsol t ht).1 r hr).1, h]
          ring) hs hst
      have e : ∀ t > 0, ∫ r in (0 : ℝ)..1, u t r ^ 2 * r ^ 2 = ∫ r in (0 : ℝ)..1, v t r ^ 2 := fun t ht => by
        refine intervalIntegral.integral_congr fun r hr => ?_
        rw [uIcc_of_le zero_le_one] at hr
        simp only [((hsol t ht).1 r hr).1]; ring
      rw [e t (hs.trans_le hst), e s hs]
      exact key
