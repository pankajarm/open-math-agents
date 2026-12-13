import OMAStatements.S_mo_423301
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory intervalIntegral

theorem OMA.solution : type_of% @OMA.S_mo_423301.main := by
  intro R t p p_t b σ q_x q_xx bp_x ρ f f' f'' hR ht hf0 hf hf' hf'c hf''c hpt hq hqq hbp
    hqc hqqc hbpc hptc hpde hρ hbd
  have hR' : Set.uIcc 0 R = Set.Icc 0 R := Set.uIcc_of_le hR
  have ht' : Set.uIcc 0 t = Set.Icc 0 t := Set.uIcc_of_le ht
  have hfc : ContinuousOn f (Set.Icc 0 R) := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have key : ∀ s ∈ Set.Icc (0:ℝ) t,
      ∫ x in (0:ℝ)..R, f x * p_t s x
        = ∫ x in (0:ℝ)..R, (b s x * f' x + (σ s x) ^ 2 / 2 * f'' x) * p s x := by
    intro s hs
    obtain ⟨hp0, hpR, hqR⟩ := hbd s hs
    have hbpc' : ContinuousOn (fun y => b s y * p s y) (Set.Icc 0 R) :=
      fun x hx => (hbp s hs x hx).continuousAt.continuousWithinAt
    have hσpc : ContinuousOn (fun y => (σ s y) ^ 2 * p s y) (Set.Icc 0 R) :=
      fun x hx => (hq s hs x hx).continuousAt.continuousWithinAt
    have I1 : ∫ x in (0:ℝ)..R, f x * q_xx s x
        = f R * q_x s R - f 0 * q_x s 0 - ∫ x in (0:ℝ)..R, f' x * q_x s x :=
      integral_mul_deriv_eq_deriv_mul (fun x hx => hf x (hR' ▸ hx))
        (fun x hx => hqq s hs x (hR' ▸ hx))
        (hf'c.intervalIntegrable_of_Icc hR) ((hqqc s hs).intervalIntegrable_of_Icc hR)
    have I2 : ∫ x in (0:ℝ)..R, f' x * q_x s x
        = f' R * ((σ s R) ^ 2 * p s R) - f' 0 * ((σ s 0) ^ 2 * p s 0)
          - ∫ x in (0:ℝ)..R, f'' x * ((σ s x) ^ 2 * p s x) :=
      integral_mul_deriv_eq_deriv_mul (fun x hx => hf' x (hR' ▸ hx))
        (fun x hx => hq s hs x (hR' ▸ hx))
        (hf''c.intervalIntegrable_of_Icc hR) ((hqc s hs).intervalIntegrable_of_Icc hR)
    have I3 : ∫ x in (0:ℝ)..R, f x * bp_x s x
        = f R * (b s R * p s R) - f 0 * (b s 0 * p s 0)
          - ∫ x in (0:ℝ)..R, f' x * (b s x * p s x) :=
      integral_mul_deriv_eq_deriv_mul (fun x hx => hf x (hR' ▸ hx))
        (fun x hx => hbp s hs x (hR' ▸ hx))
        (hf'c.intervalIntegrable_of_Icc hR) ((hbpc s hs).intervalIntegrable_of_Icc hR)
    rw [hqR, hf0] at I1
    rw [hpR, hp0] at I2
    rw [hpR, hf0] at I3
    simp only [mul_zero, zero_mul, sub_zero, zero_sub] at I1 I2 I3
    have e1 : ∫ x in (0:ℝ)..R, f x * p_t s x
        = ∫ x in (0:ℝ)..R, ((1/2 : ℝ) * (f x * q_xx s x) - f x * bp_x s x) := by
      apply integral_congr
      intro x hx
      rw [hR'] at hx
      simp only [hpde s hs x hx]
      ring
    have e2 : ∫ x in (0:ℝ)..R, (b s x * f' x + (σ s x) ^ 2 / 2 * f'' x) * p s x
        = ∫ x in (0:ℝ)..R, (f' x * (b s x * p s x)
            + (1/2 : ℝ) * (f'' x * ((σ s x) ^ 2 * p s x))) := by
      apply integral_congr
      intro x _
      simp only
      ring
    rw [e1, e2, intervalIntegral.integral_sub, intervalIntegral.integral_add,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, I1, I2, I3]
    · ring
    · exact (hf'c.mul hbpc').intervalIntegrable_of_Icc hR
    · exact (continuousOn_const.mul (hf''c.mul hσpc)).intervalIntegrable_of_Icc hR
    · exact (continuousOn_const.mul (hfc.mul (hqqc s hs))).intervalIntegrable_of_Icc hR
    · exact (hfc.mul (hbpc s hs)).intervalIntegrable_of_Icc hR
  have ftc : ∀ x ∈ Set.Icc (0:ℝ) R, p t x - ρ x = ∫ s in (0:ℝ)..t, p_t s x := by
    intro x hx
    have hint : IntervalIntegrable (fun s => p_t s x) volume 0 t := by
      apply ContinuousOn.intervalIntegrable_of_Icc ht
      have hc : ContinuousOn (fun s : ℝ => (s, x)) (Set.Icc 0 t) :=
        (Continuous.continuousOn (by fun_prop))
      exact hptc.comp hc (fun s hs => ⟨hs, hx⟩)
    rw [integral_eq_sub_of_hasDerivAt (fun s hs => hpt s (ht' ▸ hs) x hx) hint, hρ x hx]
  have step1 : ∫ x in (0:ℝ)..R, f x * (p t x - ρ x)
      = ∫ x in (0:ℝ)..R, ∫ s in (0:ℝ)..t, f x * p_t s x := by
    apply integral_congr
    intro x hx
    rw [hR'] at hx
    simp only
    rw [ftc x hx, ← intervalIntegral.integral_const_mul]
  have hFc : ContinuousOn (fun z : ℝ × ℝ => f z.1 * p_t z.2 z.1)
      (Set.Icc 0 R ×ˢ Set.Icc 0 t) := by
    apply ContinuousOn.mul
    · exact hfc.comp continuousOn_fst (fun z hz => hz.1)
    · exact hptc.comp continuous_swap.continuousOn (fun z hz => ⟨hz.2, hz.1⟩)
  have step2 : ∫ x in (0:ℝ)..R, ∫ s in (0:ℝ)..t, f x * p_t s x
      = ∫ s in (0:ℝ)..t, ∫ x in (0:ℝ)..R, f x * p_t s x := by
    apply MeasureTheory.intervalIntegral_intervalIntegral_swap
    have hint : IntegrableOn (fun z : ℝ × ℝ => f z.1 * p_t z.2 z.1)
        (Set.Icc 0 R ×ˢ Set.Icc 0 t) :=
      hFc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    refine hint.mono_set ?_
    rw [Set.uIoc_of_le hR, Set.uIoc_of_le ht]
    exact Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
  rw [step1, step2]
  apply integral_congr
  intro s hs
  rw [ht'] at hs
  exact key s hs
