import OMAStatements.S_mo_80631
import Mathlib
-- Credit: @pankajarm

open Set

theorem OMA.solution : type_of% @OMA.S_mo_80631.main := by
  intro u u' u'' lam hu hu' hc h0 h1 hne hode
  set e : ℝ → ℝ := fun x => Real.exp (-x ^ 2 / 2) with he_def
  have hu_c : ContinuousOn u (Icc 0 1) := fun x hx => (hu x hx).continuousAt.continuousWithinAt
  have hu'_c : ContinuousOn u' (Icc 0 1) :=
    fun x hx => (hu' x hx).continuousAt.continuousWithinAt
  have he_c : Continuous e := by
    simp only [he_def]; fun_prop
  have he_d : ∀ x, HasDerivAt e (e x * (-x)) x := by
    intro x
    have hfun : (fun y : ℝ => -y ^ 2 / 2) = fun y => (-1 / 2) * y ^ 2 := by
      funext y; ring
    have hp : HasDerivAt (fun y : ℝ => -y ^ 2 / 2) (-x) x := by
      rw [hfun]
      refine ((hasDerivAt_pow 2 x).const_mul (-1 / 2)).congr_deriv ?_
      push_cast
      ring
    exact hp.exp
  have he_pos : ∀ x, 0 < e x := fun x => Real.exp_pos _
  -- F = e u u'
  have hF : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun x => e x * u x * u' x)
      (e x * u' x ^ 2 - lam * (e x * u x ^ 2)) x := by
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    have h := ((he_d x).mul (hu x hx)).mul (hu' x hx)
    refine h.congr_deriv ?_
    have := hode x hx
    have hu'' : u'' x = x * u' x - lam * u x := by linarith
    rw [hu'']
    simp only [Pi.mul_apply]
    ring
  have hint1 : IntervalIntegrable (fun x => e x * u' x ^ 2) MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact he_c.continuousOn.mul (hu'_c.pow 2)
  have hint2 : IntervalIntegrable (fun x => e x * u x ^ 2) MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact he_c.continuousOn.mul (hu_c.pow 2)
  have hFT := intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hint1.sub (hint2.const_mul lam))
  rw [intervalIntegral.integral_sub hint1 (hint2.const_mul lam),
    intervalIntegral.integral_const_mul] at hFT
  simp only [h0, h1, mul_zero, zero_mul, sub_zero] at hFT
  have key : (∫ x in (0 : ℝ)..1, e x * u' x ^ 2) = lam * ∫ x in (0 : ℝ)..1, e x * u x ^ 2 := by
    linarith
  refine ⟨key, ?_⟩
  -- positivity of the Dirichlet energy
  obtain ⟨x0, hx0, hux0⟩ := hne
  have hx0pos : 0 < x0 := by
    rcases eq_or_lt_of_le hx0.1 with h | h
    · subst h; exact absurd h0 hux0
    · exact h
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope u u' hx0pos
    (hu_c.mono (Icc_subset_Icc le_rfl hx0.2))
    (fun x hx => hu x ⟨hx.1.le, hx.2.le.trans hx0.2⟩)
  have hu'c : u' c ≠ 0 := by
    rw [hcd, h0, sub_zero, sub_zero]
    exact div_ne_zero hux0 hx0pos.ne'
  have hJ : 0 < ∫ x in (0 : ℝ)..1, e x * u' x ^ 2 := by
    apply intervalIntegral.integral_pos zero_lt_one (he_c.continuousOn.mul (hu'_c.pow 2))
    · intro x _
      exact mul_nonneg (he_pos x).le (sq_nonneg _)
    · exact ⟨c, ⟨hc.1.le, hc.2.le.trans hx0.2⟩, mul_pos (he_pos c) (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hu'c)))⟩
  have hI : 0 ≤ ∫ x in (0 : ℝ)..1, e x * u x ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one
      (fun x _ => mul_nonneg (he_pos x).le (sq_nonneg _))
  by_contra hlam
  push Not at hlam
  have : lam * (∫ x in (0 : ℝ)..1, e x * u x ^ 2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hlam hI
  linarith
