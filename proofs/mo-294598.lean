import OMAStatements.S_mo_294598
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

theorem OMA.solution : type_of% @OMA.S_mo_294598.main := by
  intro a b ρ ρ' ha hab hρa hρb hder hcont
  have hb : 0 < b := ha.trans hab
  have hab' : a ≤ b := hab.le
  set Λ := Real.log (b / a) with hΛ
  have hΛpos : 0 < Λ := Real.log_pos (by rw [lt_div_iff₀ ha]; linarith)
  have huIcc : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab'
  have hpos : ∀ t ∈ Set.Icc a b, 0 < t := fun t ht => ha.trans_le ht.1
  have hcinv : ContinuousOn (fun t : ℝ => t⁻¹) (Set.Icc a b) :=
    ContinuousOn.inv₀ continuousOn_id (fun t ht => (hpos t ht).ne')
  have hc1 : ContinuousOn (fun t => t * ρ' t ^ 2) (Set.Icc a b) :=
    continuousOn_id.mul (hcont.pow 2)
  have hrcont : ContinuousOn (fun t : ℝ => -(Λ⁻¹ * t⁻¹)) (Set.Icc a b) :=
    (continuousOn_const.mul hcinv).neg
  have hgc : ContinuousOn (fun t => t * (ρ' t + Λ⁻¹ * t⁻¹) ^ 2) (Set.Icc a b) :=
    continuousOn_id.mul ((hcont.add (continuousOn_const.mul hcinv)).pow 2)
  have hg_def : ∀ t ∈ Set.Icc a b, t * (ρ' t + Λ⁻¹ * t⁻¹) ^ 2 =
      t * ρ' t ^ 2 + 2 * Λ⁻¹ * ρ' t + Λ⁻¹ ^ 2 * t⁻¹ := by
    intro t ht
    have := (hpos t ht).ne'
    field_simp
    ring
  have hi1 : IntervalIntegrable (fun t => t * ρ' t ^ 2) MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable; rw [huIcc]; exact hc1
  have hi2 : IntervalIntegrable ρ' MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable; rw [huIcc]; exact hcont
  have hi3 : IntervalIntegrable (fun t : ℝ => t⁻¹) MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable; rw [huIcc]; exact hcinv
  have hgi : IntervalIntegrable (fun t => t * (ρ' t + Λ⁻¹ * t⁻¹) ^ 2) MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable; rw [huIcc]; exact hgc
  have hFTC : ∫ t in a..b, ρ' t = ρ b - ρ a := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · rw [huIcc]; exact hder
    · exact hi2
  have hlog : ∫ t in a..b, t⁻¹ = Λ := integral_inv_of_pos ha hb
  have hmain : ∫ t in a..b, t * (ρ' t + Λ⁻¹ * t⁻¹) ^ 2 =
      (∫ t in a..b, t * ρ' t ^ 2) - Λ⁻¹ := by
    rw [intervalIntegral.integral_congr
      (g := fun t => t * ρ' t ^ 2 + 2 * Λ⁻¹ * ρ' t + Λ⁻¹ ^ 2 * t⁻¹)
      (fun t ht => by rw [huIcc] at ht; exact hg_def t ht)]
    have e1 : ∫ t in a..b, (t * ρ' t ^ 2 + 2 * Λ⁻¹ * ρ' t + Λ⁻¹ ^ 2 * t⁻¹) =
        (∫ t in a..b, (t * ρ' t ^ 2 + 2 * Λ⁻¹ * ρ' t)) + ∫ t in a..b, Λ⁻¹ ^ 2 * t⁻¹ :=
      intervalIntegral.integral_add (hi1.add (hi2.const_mul _)) (hi3.const_mul _)
    have e2 : ∫ t in a..b, (t * ρ' t ^ 2 + 2 * Λ⁻¹ * ρ' t) =
        (∫ t in a..b, t * ρ' t ^ 2) + ∫ t in a..b, 2 * Λ⁻¹ * ρ' t :=
      intervalIntegral.integral_add hi1 (hi2.const_mul _)
    have e3 : ∫ t in a..b, 2 * Λ⁻¹ * ρ' t = 2 * Λ⁻¹ * ∫ t in a..b, ρ' t :=
      intervalIntegral.integral_const_mul _ _
    have e4 : ∫ t in a..b, Λ⁻¹ ^ 2 * t⁻¹ = Λ⁻¹ ^ 2 * ∫ t in a..b, t⁻¹ :=
      intervalIntegral.integral_const_mul _ _
    rw [e1, e2, e3, e4, hFTC, hlog, hρa, hρb]
    field_simp
    ring
  have hgnn : 0 ≤ ∫ t in a..b, t * (ρ' t + Λ⁻¹ * t⁻¹) ^ 2 :=
    intervalIntegral.integral_nonneg hab' (fun t ht => mul_nonneg (hpos t ht).le (sq_nonneg _))
  have hρ0 : ∀ t, 0 < t → HasDerivAt (fun s => Real.log (b / s) / Λ) (-(Λ⁻¹ * t⁻¹)) t := by
    intro t ht
    have h1 : HasDerivAt (fun s => b / s) (-(b / t ^ 2)) t := by
      have := (hasDerivAt_inv ht.ne').const_mul b
      have e : (fun s : ℝ => b / s) = (fun y => b * y⁻¹) := by
        funext s
        rw [div_eq_mul_inv]
      rw [e]
      have e2 : -(b / t ^ 2) = b * -(t ^ 2)⁻¹ := by ring
      rw [e2]
      exact this
    have h2 := (h1.log (div_pos hb ht).ne').div_const Λ
    have hb0 : b ≠ 0 := hb.ne'
    have ht0 : t ≠ 0 := ht.ne'
    have hΛ0 : Λ ≠ 0 := hΛpos.ne'
    have e3 : -(b / t ^ 2) / (b / t) / Λ = -(Λ⁻¹ * t⁻¹) := by
      field_simp <;> ring
    rw [e3] at h2
    exact h2
  refine ⟨?_, ?_⟩
  · rw [one_div]
    linarith
  constructor
  · intro hI t ht
    have hg0 : ∫ t in a..b, t * (ρ' t + Λ⁻¹ * t⁻¹) ^ 2 = 0 := by
      rw [hmain, hI, one_div, sub_self]
    have hnn : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc a b)]
        (fun t => t * (ρ' t + Λ⁻¹ * t⁻¹) ^ 2) := by
      rw [Filter.EventuallyLE, MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
      exact Filter.Eventually.of_forall (fun s hs =>
        mul_nonneg (ha.trans hs.1).le (sq_nonneg _))
    have hae := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hab' hnn hgi).1 hg0
    have hae' : (fun t => t * (ρ' t + Λ⁻¹ * t⁻¹) ^ 2) =ᵐ[MeasureTheory.volume.restrict
        (Set.Ioo a b)] 0 :=
      MeasureTheory.ae_restrict_of_ae_restrict_of_subset Set.Ioo_subset_Ioc_self hae
    have heq := MeasureTheory.Measure.eqOn_open_of_ae_eq hae' isOpen_Ioo
      (hgc.mono Set.Ioo_subset_Icc_self) continuousOn_const
    have hr : Set.EqOn ρ' (fun t => -(Λ⁻¹ * t⁻¹)) (Set.Ioo a b) := by
      intro s hs
      have h1 := heq hs
      simp only [Pi.zero_apply] at h1
      have hs0 : 0 < s := ha.trans hs.1
      have h2 : (ρ' s + Λ⁻¹ * s⁻¹) ^ 2 = 0 := by
        rcases mul_eq_zero.1 h1 with h | h
        · exact absurd h hs0.ne'
        · exact h
      have h3 := pow_eq_zero_iff (two_ne_zero) |>.1 h2
      show ρ' s = -(Λ⁻¹ * s⁻¹)
      linarith
    have hr' : Set.EqOn ρ' (fun t => -(Λ⁻¹ * t⁻¹)) (Set.Icc a b) :=
      hr.of_subset_closure hcont hrcont Set.Ioo_subset_Icc_self (by rw [closure_Ioo hab.ne])
    have key := eq_of_has_deriv_right_eq (f := ρ) (g := fun s => Real.log (b / s) / Λ)
      (f' := ρ') (a := a) (b := b)
      (fun x hx => (hder x (Set.Ico_subset_Icc_self hx)).hasDerivWithinAt)
      (fun x hx => by
        rw [hr' (Set.Ico_subset_Icc_self hx)]
        exact (hρ0 x (ha.trans_le hx.1)).hasDerivWithinAt)
      (fun x hx => (hder x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hρ0 x (ha.trans_le hx.1)).continuousAt.continuousWithinAt)
      (by rw [hρa]; show 1 = Λ / Λ; rw [div_self hΛpos.ne'])
    exact key t ht
  · intro hρ
    have hr : ∀ s ∈ Set.Ioo a b, ρ' s = -(Λ⁻¹ * s⁻¹) := by
      intro s hs
      have hs0 : 0 < s := ha.trans hs.1
      have hev : ρ =ᶠ[nhds s] (fun x => Real.log (b / x) / Λ) := by
        filter_upwards [isOpen_Ioo.mem_nhds hs] with x hx
        exact hρ x (Set.Ioo_subset_Icc_self hx)
      have h1 := (hρ0 s hs0).congr_of_eventuallyEq hev
      exact (hder s (Set.Ioo_subset_Icc_self hs)).unique h1
    have hg0 : ∫ t in a..b, t * (ρ' t + Λ⁻¹ * t⁻¹) ^ 2 = 0 := by
      rw [intervalIntegral.integral_of_le hab', MeasureTheory.integral_Ioc_eq_integral_Ioo,
        MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (g := fun _ => (0:ℝ))
          (fun s hs => by simp only; rw [hr s hs]; ring)]
      simp
    rw [hmain] at hg0
    rw [one_div]
    linarith
