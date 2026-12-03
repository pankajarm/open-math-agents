import OMAStatements.S_mo_373689
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_373689.main := by
  intro ℓ hℓ f hf hper x
  have hdiff : Differentiable ℝ f := hf.differentiable (by simp)
  have hcd : Continuous (deriv f) := hf.continuous_deriv (by simp)
  have hcf : Continuous f := hdiff.continuous
  set h : ℝ → ℝ := fun t => f t ^ 2 + deriv f t ^ 2 with hh
  have hch : Continuous h := by fun_prop
  have hdper : Function.Periodic (deriv f) ℓ := by
    intro t
    have e : (fun s => f (s + ℓ)) = f := funext hper
    have := deriv_comp_add_const (f := f) (a := ℓ) (x := t)
    rw [e] at this
    exact this.symm
  have hhper : Function.Periodic h ℓ := by
    intro t
    show f (t + ℓ) ^ 2 + deriv f (t + ℓ) ^ 2 = f t ^ 2 + deriv f t ^ 2
    rw [hper t, hdper t]
  have hI : (∫ t in (0:ℝ)..ℓ, h t) = ∫ t in x..x + ℓ, h t := by
    have := hhper.intervalIntegral_add_eq 0 x
    simpa using this
  have hhnn : ∀ t, 0 ≤ h t := fun t => by positivity
  -- minimizer of f^2 on [x, x + ℓ]
  obtain ⟨y, hy, hymin⟩ := (isCompact_Icc (a := x) (b := x + ℓ)).exists_isMinOn
    (Set.nonempty_Icc.2 (by linarith)) ((hcf.pow 2).continuousOn)
  set g' : ℝ → ℝ := fun t => 2 * f t * deriv f t with hg'
  have hgd : ∀ t, HasDerivAt (fun s => f s ^ 2) (g' t) t := by
    intro t
    have h2 : HasDerivAt (fun s => f s ^ 2) ((2:ℕ) * f t ^ (2 - 1) * deriv f t) t :=
      (hdiff t).hasDerivAt.pow 2
    convert h2 using 1
    show 2 * f t * deriv f t = _
    norm_num
  have hcg' : Continuous g' := by fun_prop
  have hFTC : (∫ t in x..y, g' t) = f y ^ 2 - f x ^ 2 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hgd t)
      (hcg'.intervalIntegrable _ _)
  have habs : |∫ t in x..y, g' t| ≤ ∫ t in x..y, |g' t| :=
    intervalIntegral.abs_integral_le_integral_abs hy.1
  have hmono : (∫ t in x..y, |g' t|) ≤ ∫ t in x..y, h t := by
    apply intervalIntegral.integral_mono_on hy.1 (hcg'.abs.intervalIntegrable _ _)
      (hch.intervalIntegrable _ _)
    intro t _
    simp only [hg', hh]
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (f t - deriv f t), sq_nonneg (f t + deriv f t)]
  have hsplit : (∫ t in x..x + ℓ, h t) = (∫ t in x..y, h t) + ∫ t in y..x + ℓ, h t :=
    (intervalIntegral.integral_add_adjacent_intervals (hch.intervalIntegrable _ _)
      (hch.intervalIntegrable _ _)).symm
  have hrest : 0 ≤ ∫ t in y..x + ℓ, h t :=
    intervalIntegral.integral_nonneg hy.2 (fun t _ => hhnn t)
  -- lower bound on the integral of h by ℓ * f y ^ 2
  have hlow : ℓ * f y ^ 2 ≤ ∫ t in x..x + ℓ, h t := by
    have h1 : (∫ t in x..x + ℓ, f y ^ 2) ≤ ∫ t in x..x + ℓ, h t := by
      apply intervalIntegral.integral_mono_on (by linarith) (by simp)
        (hch.intervalIntegrable _ _)
      intro t ht
      have := hymin ht
      simp only [Pi.pow_apply] at this
      have this : f y ^ 2 ≤ f t ^ 2 := this
      simp only [hh]
      nlinarith [sq_nonneg (deriv f t)]
    simpa using h1
  set I := ∫ t in (0:ℝ)..ℓ, h t with hIdef
  have hInn : 0 ≤ I := intervalIntegral.integral_nonneg hℓ.le (fun t _ => hhnn t)
  have hfx : f x ^ 2 ≤ f y ^ 2 + I := by
    have := (abs_le.1 habs).1
    rw [hFTC] at this
    linarith
  have hfy : f y ^ 2 ≤ I / ℓ := by
    rw [le_div_iff₀ hℓ]; linarith
  have hconst : I / ℓ + I ≤ (ℓ / 2 + 2 / ℓ) * I := by
    have : I / ℓ + I = (1 / ℓ + 1) * I := by ring
    rw [this]
    apply mul_le_mul_of_nonneg_right _ hInn
    have : 1 / ℓ + 1 ≤ ℓ / 2 + 2 / ℓ := by
      rw [div_add_div _ _ (by norm_num) hℓ.ne', le_div_iff₀ (by positivity)]
      field_simp
      nlinarith [sq_nonneg (ℓ - 1)]
    exact this
  linarith
