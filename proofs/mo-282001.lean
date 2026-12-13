import OMAStatements.S_mo_282001
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.MeanValue

open intervalIntegral MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_282001.main := by
  intro u f a b c g₀ g₁ ha hb hc hu hf hpde hg0 hg1
  have h2 : ContDiff ℝ (1 + 1) u := hu
  obtain ⟨hud, -, hu1⟩ := contDiff_succ_iff_deriv.mp h2
  obtain ⟨hu'd, hu''c⟩ := contDiff_one_iff_deriv.mp hu1
  have hu'c : Continuous (deriv u) := hu1.continuous
  have huc : Continuous u := hud.continuous
  have hibp : ∫ x in (0:ℝ)..1, u x * deriv (deriv u) x =
      u 1 * deriv u 1 - u 0 * deriv u 0 - ∫ x in (0:ℝ)..1, deriv u x * deriv u x :=
    integral_mul_deriv_eq_deriv_mul (fun x _ => (hud x).hasDerivAt)
      (fun x _ => (hu'd x).hasDerivAt)
      (hu'c.intervalIntegrable _ _) (hu''c.intervalIntegrable _ _)
  have hfu : ∫ x in (0:ℝ)..1, f x * u x =
      ∫ x in (0:ℝ)..1, (-(u x * deriv (deriv u) x) + c * (u x)^2) := by
    apply integral_congr
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    simp only
    rw [← hpde x hx]; ring
  have hsplit : ∫ x in (0:ℝ)..1, (-(u x * deriv (deriv u) x) + c * (u x)^2) =
      -(∫ x in (0:ℝ)..1, u x * deriv (deriv u) x) + c * ∫ x in (0:ℝ)..1, (u x)^2 := by
    rw [intervalIntegral.integral_add, intervalIntegral.integral_neg,
      intervalIntegral.integral_const_mul]
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hsq : ∫ x in (0:ℝ)..1, deriv u x * deriv u x = ∫ x in (0:ℝ)..1, (deriv u x)^2 := by
    apply integral_congr; intro x _; simp only; ring
  have hd0 : deriv u 0 = (b * u 0 - g₀) / a := by field_simp; linarith
  have hd1 : deriv u 1 = (g₁ - b * u 1) / a := by field_simp; linarith
  have identity : (∫ x in (0 : ℝ)..1, (deriv u x) ^ 2) + c * (∫ x in (0 : ℝ)..1, (u x) ^ 2) +
        (b / a) * ((u 0) ^ 2 + (u 1) ^ 2) =
        (∫ x in (0 : ℝ)..1, f x * u x) + (1 / a) * (g₀ * u 0 + g₁ * u 1) := by
    rw [hfu, hsplit, hibp, hsq, hd0, hd1]
    field_simp
    ring
  have hA : 0 ≤ ∫ x in (0:ℝ)..1, (deriv u x)^2 :=
    integral_nonneg zero_le_one (fun x _ => sq_nonneg _)
  have hB : 0 ≤ ∫ x in (0:ℝ)..1, (u x)^2 := integral_nonneg zero_le_one (fun x _ => sq_nonneg _)
  have hcB : 0 ≤ c * ∫ x in (0:ℝ)..1, (u x)^2 := mul_nonneg hc hB
  have hpart2 : (∀ x ∈ Set.Icc (0 : ℝ) 1, f x = 0) → g₀ = 0 → g₁ = 0 →
      ∀ x ∈ Set.Icc (0 : ℝ) 1, u x = 0 := by
    intro hf0 hg0' hg1'
    have hfu0 : ∫ x in (0:ℝ)..1, f x * u x = 0 := by
      have : ∫ x in (0:ℝ)..1, f x * u x = ∫ x in (0:ℝ)..1, (0:ℝ) := by
        apply integral_congr
        intro x hx
        rw [Set.uIcc_of_le zero_le_one] at hx
        simp [hf0 x hx]
      rw [this]; simp
    have id2 := identity
    rw [hfu0, hg0', hg1'] at id2
    have hC : 0 ≤ (b / a) * ((u 0) ^ 2 + (u 1) ^ 2) := by positivity
    have hA0 : ∫ x in (0:ℝ)..1, (deriv u x)^2 = 0 := by linarith
    have hu0 : u 0 = 0 := by
      have h1 : (b / a) * ((u 0) ^ 2 + (u 1) ^ 2) = 0 := by linarith
      have hba : 0 < b / a := div_pos hb ha
      have h3 : (u 0)^2 + (u 1)^2 = 0 := by
        rcases mul_eq_zero.mp h1 with h | h
        · linarith
        · exact h
      have h4 : (u 0)^2 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h4
    have hzero : ∀ x ∈ Set.Ioo (0:ℝ) 1, deriv u x = 0 := by
      intro x hx
      by_contra hne
      have hpos : 0 < ∫ x in (0:ℝ)..1, (deriv u x)^2 := by
        rw [integral_pos_iff_support_of_nonneg_ae']
        · refine ⟨zero_lt_one, ?_⟩
          have hS : IsOpen (Function.support (fun x => (deriv u x)^2) ∩ Set.Ioo 0 1) :=
            (Continuous.isOpen_support (by fun_prop)).inter isOpen_Ioo
          have hne' : (Function.support (fun x => (deriv u x)^2) ∩ Set.Ioo 0 1).Nonempty :=
            ⟨x, by simp [hne], hx⟩
          refine lt_of_lt_of_le (hS.measure_pos volume hne') (measure_mono ?_)
          intro y hy
          exact ⟨hy.1, Set.Ioo_subset_Ioc_self hy.2⟩
        · exact Filter.Eventually.of_forall (fun y => sq_nonneg (deriv u y))
        · exact Continuous.intervalIntegrable (by fun_prop) _ _
      linarith
    have hderiv0 : ∀ x ∈ Set.Ico (0:ℝ) 1, HasDerivWithinAt u 0 (Set.Ici x) x := by
      intro x hx
      have hdx : deriv u x = 0 := by
        rcases eq_or_lt_of_le hx.1 with h | h
        · rw [← h, hd0, hu0, hg0']; simp
        · exact hzero x ⟨h, hx.2⟩
      rw [← hdx]
      exact (hud x).hasDerivAt.hasDerivWithinAt
    have hconst := constant_of_has_deriv_right_zero huc.continuousOn hderiv0
    intro x hx
    rw [hconst x hx, hu0]
  have hpart3 : (∫ x in (0 : ℝ)..1, (deriv u x) ^ 2) +
        c * (∫ x in (0 : ℝ)..1, (u x) ^ 2) +
        (b / (2 * a)) * ((u 0) ^ 2 + (u 1) ^ 2) ≤
        (∫ x in (0 : ℝ)..1, f x * u x) + (1 / (2 * a * b)) * (g₀ ^ 2 + g₁ ^ 2) := by
    have e : (b / (2*a)) * ((u 0)^2 + (u 1)^2) + (1 / (2*a*b)) * (g₀^2 + g₁^2) -
        (1/a) * (g₀ * u 0 + g₁ * u 1) = ((b * u 0 - g₀)^2 + (b * u 1 - g₁)^2) / (2*a*b) := by
      field_simp <;> ring
    have hnn : 0 ≤ ((b * u 0 - g₀)^2 + (b * u 1 - g₁)^2) / (2*a*b) := by positivity
    have e2 : (b / a) * ((u 0)^2 + (u 1)^2) = 2 * ((b / (2*a)) * ((u 0)^2 + (u 1)^2)) := by
      field_simp <;> ring
    linarith [identity, e, e2, hnn]
  have hpart4 : ∀ x ∈ Set.Icc (0:ℝ) 1, |deriv (deriv u) x| ≤ |f x| + c * |u x| := by
    intro x hx
    have := hpde x hx
    have e : deriv (deriv u) x = c * u x - f x := by linarith
    rw [e, abs_le]
    have h1 := le_abs_self (f x)
    have h2 := neg_abs_le (f x)
    have h3 := mul_le_mul_of_nonneg_left (le_abs_self (u x)) hc
    have h4 := mul_le_mul_of_nonneg_left (neg_abs_le (u x)) hc
    constructor <;> nlinarith
  exact ⟨identity, hpart2, hpart3, hpart4⟩
