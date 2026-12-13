import OMAStatements.S_mo_292943
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_292943

theorem OMA.solution : type_of% @OMA.S_mo_292943.main := by
  intro L t u_t u_tt u_x u_xx u_tx w' w'' hL ht h1 h2 h3 h4 h5 hG hct hc0 hw' hw'' hwave hbc hode
  set G : ℝ → ℝ → ℝ := fun s x => u_t s x * u_tt s x + u_x s x * u_tx s x with hGdef
  have hG' : ContinuousOn (fun z : ℝ × ℝ => G z.1 z.2) (Set.Icc (0 : ℝ) t ×ˢ Set.Icc (0 : ℝ) L) :=
    hG
  -- step 1: pointwise FTC in s
  have step1 : ∀ x ∈ Set.Icc (0 : ℝ) L, (u_t t x ^ 2 + u_x t x ^ 2) - (u_t 0 x ^ 2 + u_x 0 x ^ 2) =
      ∫ s in (0 : ℝ)..t, 2 * G s x := by
    intro x hx
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => u_t s x ^ 2 + u_x s x ^ 2)]
    · intro s hs
      rw [Set.uIcc_of_le ht] at hs
      refine (((h1 s hs x hx).pow 2).add ((h2 s hs x hx).pow 2)).congr_deriv ?_
      rw [hGdef]; push_cast; ring
    · apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le ht]
      have : ContinuousOn (fun s => G s x) (Set.Icc 0 t) :=
        hG'.comp (continuousOn_id.prodMk continuousOn_const) (fun s hs => ⟨hs, hx⟩)
      exact continuousOn_const.mul this
  have hswap : ∫ x in (0 : ℝ)..L, ∫ s in (0 : ℝ)..t, 2 * G s x =
      ∫ s in (0 : ℝ)..t, ∫ x in (0 : ℝ)..L, 2 * G s x := by
    simp only [intervalIntegral.integral_of_le hL, intervalIntegral.integral_of_le ht]
    apply MeasureTheory.integral_integral_swap
    rw [MeasureTheory.Measure.prod_restrict]
    have hc : ContinuousOn (fun z : ℝ × ℝ => 2 * G z.2 z.1) (Set.Icc 0 L ×ˢ Set.Icc 0 t) := by
      apply continuousOn_const.mul
      exact hG'.comp continuous_swap.continuousOn (fun z hz => ⟨hz.2, hz.1⟩)
    have := hc.integrableOn_compact (μ := MeasureTheory.volume) (isCompact_Icc.prod isCompact_Icc)
    rw [MeasureTheory.Measure.volume_eq_prod] at this
    exact this.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have step3 : ∀ s ∈ Set.Icc (0 : ℝ) t, ∫ x in (0 : ℝ)..L, 2 * G s x = 2 * (w' s * u_x s L) := by
    intro s hs
    rw [intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => u_t s x * u_x s x)]
    · obtain ⟨hb0, hbL⟩ := hbc s hs
      rw [hb0, hbL]; ring
    · intro x hx
      rw [Set.uIcc_of_le hL] at hx
      refine ((h3 s hs x hx).mul (h4 s hs x hx)).congr_deriv ?_
      rw [hGdef]; simp only; rw [hwave s hs x hx]; ring
    · apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hL]
      exact hG'.comp (continuousOn_const.prodMk continuousOn_id) (fun x hx => ⟨hs, hx⟩)
  have hww : ∫ s in (0 : ℝ)..t, 2 * (w' s * w'' s) = w' t ^ 2 - w' 0 ^ 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => w' s ^ 2)]
    · intro s hs
      rw [Set.uIcc_of_le ht] at hs
      refine ((h5 s hs).pow 2).congr_deriv ?_
      push_cast; ring
    · apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le ht]
      exact continuousOn_const.mul (hw'.mul hw'')
  have hi1 : IntervalIntegrable (fun s => 2 * (w' s * w'' s)) MeasureTheory.volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le ht]
    exact continuousOn_const.mul (hw'.mul hw'')
  have hi2 : IntervalIntegrable (fun s => w' s ^ 2) MeasureTheory.volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le ht]
    exact hw'.pow 2
  have hit : IntervalIntegrable (fun x => u_t t x ^ 2 + u_x t x ^ 2) MeasureTheory.volume 0 L := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hL]; exact hct
  have hi0 : IntervalIntegrable (fun x => u_t 0 x ^ 2 + u_x 0 x ^ 2) MeasureTheory.volume 0 L := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hL]; exact hc0
  have key : (∫ x in (0 : ℝ)..L, (u_t t x ^ 2 + u_x t x ^ 2)) -
      (∫ x in (0 : ℝ)..L, (u_t 0 x ^ 2 + u_x 0 x ^ 2)) =
      -(w' t ^ 2 - w' 0 ^ 2) - 2 * ∫ s in (0 : ℝ)..t, (w' s) ^ 2 := by
    rw [← intervalIntegral.integral_sub hit hi0]
    rw [intervalIntegral.integral_congr (g := fun x => ∫ s in (0 : ℝ)..t, 2 * G s x)
      (fun x hx => by rw [Set.uIcc_of_le hL] at hx; exact step1 x hx)]
    rw [hswap]
    rw [intervalIntegral.integral_congr (g := fun s => -(2 * (w' s * w'' s)) - 2 * (w' s ^ 2))
      (fun s hs => by
        rw [Set.uIcc_of_le ht] at hs
        simp only
        rw [step3 s hs]
        have := hode s hs
        have e : u_x s L = -w'' s - w' s := by linarith
        rw [e]; ring)]
    have hi1' : IntervalIntegrable (fun s => -(2 * (w' s * w'' s))) MeasureTheory.volume 0 t := hi1.neg
    have hi2' : IntervalIntegrable (fun s => 2 * w' s ^ 2) MeasureTheory.volume 0 t := hi2.const_mul 2
    rw [intervalIntegral.integral_sub hi1' hi2', intervalIntegral.integral_neg, hww,
      intervalIntegral.integral_const_mul]
  refine ⟨?_, ?_⟩
  · unfold coupledEnergy
    linarith
  · have : 0 ≤ ∫ s in (0 : ℝ)..t, (w' s) ^ 2 := intervalIntegral.integral_nonneg ht (fun s _ => sq_nonneg _)
    unfold coupledEnergy
    linarith
