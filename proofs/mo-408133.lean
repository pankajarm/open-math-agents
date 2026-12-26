import OMAStatements.S_mo_408133
import Mathlib

open Real Set Filter Topology
open OMA.S_mo_408133

namespace OMA_H_S

theorem equiv (t g d : ℝ → ℝ) (h : Graph t g d) :
    test g d ↔ ∃ T : ℝ, Tendsto t atTop (𝓝 T) ∧
        StrictAntiOn (fun a => T - t a) (Ici 1) ∧
        ∀ a ≥ (1:ℝ), 0 < T - t a ∧
          Tendsto (fun y => t y - t a) atTop (𝓝 (T - t a)) := by
  obtain ⟨hd, hc, hg⟩ := h
  set k : ℝ → ℝ := fun y => g y / √(1 + (g y)^2) with hk
  have sq1 : ∀ y, 1 ≤ √(1 + (g y)^2) := fun y => by
    rw [one_le_sqrt]; nlinarith [sq_nonneg (g y)]
  have hkd : ∀ y ≥ (1:ℝ), HasDerivAt k (d y / (√(1 + (g y)^2))^3) y := by
    intro y hy
    have h1 := (hd y hy).2.1
    have hpos : (0:ℝ) < 1 + (g y)^2 := by positivity
    have h2 := ((h1.pow 2).const_add 1).sqrt hpos.ne'
    have h3 := h1.div h2 (by positivity)
    refine h3.congr_deriv ?_
    have hs : √(1 + (g y)^2) ^ 2 = 1 + (g y)^2 := sq_sqrt hpos.le
    have hs0 : √(1 + (g y)^2) ≠ 0 := by positivity
    simp only [Pi.pow_apply]
    field_simp
    rw [hs]
    push_cast
    ring
  have hgc : ContinuousOn g (Ici 1) := fun y hy => (hd y hy).2.1.continuousAt.continuousWithinAt
  have hkc : ContinuousOn k (Ici 1) := fun y hy => (hkd y hy).continuousAt.continuousWithinAt
  have hsub : ∀ R : ℝ, 1 ≤ R → uIcc 1 R ⊆ Ici 1 := fun R hR y hy => by
    rw [uIcc_of_le hR] at hy; exact hy.1
  have hki : ∀ R : ℝ, 1 ≤ R → IntervalIntegrable k MeasureTheory.volume 1 R := fun R hR =>
    (hkc.mono (hsub R hR)).intervalIntegrable
  set I : ℝ → ℝ := fun R => ∫ y in (1:ℝ)..R, k y with hI
  have hId : ∀ y, 1 < y → HasDerivAt I (k y) y := by
    intro y hy
    apply intervalIntegral.integral_hasDerivAt_right (hki y hy.le)
    · exact ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi (hkc.mono Ioi_subset_Ici_self) y hy
    · exact (hkd y hy.le).continuousAt
  have hIc : ∀ R, 1 ≤ R → ContinuousOn I (Icc 1 R) := by
    intro R hR
    have := intervalIntegral.continuousOn_primitive_interval (f := k) (a := 1) (b := R)
      (μ := MeasureTheory.volume) ((hkc.mono (hsub R hR)).integrableOn_compact isCompact_uIcc)
    rwa [uIcc_of_le hR] at this
  have key : ∀ R : ℝ, 1 ≤ R → (∫ y in (1:ℝ)..R, (y-1)*curvature g d y) = I R - (R-1) * k R := by
    intro R hR
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (a := 1) (b := R)
      (f := fun y => I y - (y-1) * k y) (f' := fun y => (y-1)*curvature g d y) hR
      ((hIc R hR).sub ((continuousOn_id.sub continuousOn_const).mul
        (hkc.mono Icc_subset_Ici_self))) (fun y hy => by
        have h3 := (hId y hy.1).sub (((hasDerivAt_id y).sub_const 1).mul (hkd y hy.1.le))
        refine h3.congr_deriv ?_
        simp only [curvature, id]
        ring) (by
        apply ContinuousOn.intervalIntegrable
        refine ContinuousOn.mono ?_ (hsub R hR)
        unfold curvature
        refine (continuousOn_id.sub continuousOn_const).mul (hc.neg.div ?_ ?_)
        · exact ((continuousOn_const.add (hgc.pow 2)).sqrt).pow 3
        · intro y _
          have := sq1 y
          positivity)
    rw [this]
    simp [hI]
  have hmono : StrictMonoOn t (Ici 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 1)
      (fun y hy => (hd y hy).1.continuousAt.continuousWithinAt)
    intro y hy
    rw [interior_Ici] at hy
    rw [(hd y (le_of_lt hy)).1.deriv]
    exact (hd y (le_of_lt hy)).2.2
  have hgi : ∀ R : ℝ, 1 ≤ R → IntervalIntegrable g MeasureTheory.volume 1 R := fun R hR =>
    (hgc.mono (hsub R hR)).intervalIntegrable
  have hgt : ∀ R : ℝ, 1 ≤ R → (∫ y in (1:ℝ)..R, g y) = t R - t 1 := fun R hR =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y hy => (hd y (hsub R hR hy)).1) (hgi R hR)
  have hk0 : ∀ y ≥ (1:ℝ), 0 ≤ k y := fun y hy => by
    have := (hd y hy).2.2
    positivity
  have hkg : ∀ y ≥ (1:ℝ), k y ≤ g y := fun y hy =>
    div_le_self (hd y hy).2.2.le (sq1 y)
  constructor
  · rintro ⟨B, hB⟩
    have hF : ∀ R, 1 ≤ R → I R - (R-1) * k R ≤ B := fun R hR => key R hR ▸ hB R hR
    have hktend : Tendsto k atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ hg
      · filter_upwards [eventually_ge_atTop 1] with y hy using hk0 y hy
      · filter_upwards [eventually_ge_atTop 1] with y hy using hkg y hy
    have hIB : ∀ R, 1 < R → I R ≤ B := by
      intro R hR
      by_contra hcon
      push Not at hcon
      set m := (I R - B) / (R - 1) with hm
      have hm0 : 0 < m := div_pos (by linarith) (by linarith)
      have hq : MonotoneOn (fun x => (I x - B) / (x - 1)) (Ici R) := by
        have hder : ∀ x, 1 < x → HasDerivAt (fun x => (I x - B) / (x - 1))
            ((k x * (x-1) - (I x - B) * 1) / (x-1)^2) x := fun x hx =>
          ((hId x hx).sub_const B).div ((hasDerivAt_id x).sub_const 1) (by simp; linarith)
        apply monotoneOn_of_deriv_nonneg (convex_Ici R)
        · exact fun x hx => (hder x (lt_of_lt_of_le hR hx)).continuousAt.continuousWithinAt
        · intro x hx
          rw [interior_Ici] at hx
          exact (hder x (hR.trans hx)).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Ici] at hx
          rw [(hder x (hR.trans hx)).deriv]
          apply div_nonneg _ (sq_nonneg _)
          have := hF x (hR.trans hx).le
          nlinarith
      have hev : ∀ᶠ y in atTop, k y < m/2 := hktend.eventually_lt_const (by linarith)
      obtain ⟨N, hN⟩ := eventually_atTop.1 hev
      set M := max N R with hM
      have hMR : R ≤ M := le_max_right _ _
      have hM1 : 1 ≤ M := by linarith
      set x := max M (2 * (I M - B - m/2 * (M-1)) / m + 2) with hx
      have hxM : M ≤ x := le_max_left _ _
      have h1 : m ≤ (I x - B) / (x - 1) := hq self_mem_Ici (hMR.trans hxM) (hMR.trans hxM)
      have hx1 : 0 < x - 1 := by linarith
      rw [le_div_iff₀ hx1] at h1
      have h2 : I x - I M ≤ m/2 * (x - M) := by
        have e : I x - I M = ∫ y in M..x, k y :=
          intervalIntegral.integral_interval_sub_left (hki x (hM1.trans hxM)) (hki M hM1)
        have hle : (∫ y in M..x, k y) ≤ ∫ _ in M..x, m/2 := by
          apply intervalIntegral.integral_mono_on hxM
            ((hki M hM1).symm.trans (hki x (hM1.trans hxM))) intervalIntegrable_const
          intro y hy
          exact (hN y (le_trans (le_max_left _ _) hy.1)).le
        rw [intervalIntegral.integral_const, smul_eq_mul] at hle
        rw [e]; linarith
      have h3 : 2 * (I M - B - m/2 * (M-1)) / m + 2 ≤ x := le_max_right _ _
      have h4 : 2 * (I M - B - m/2 * (M-1)) / m ≤ x - 2 := by linarith
      rw [div_le_iff₀ hm0] at h4
      nlinarith
    obtain ⟨C, hC⟩ : ∃ C, ∀ y ≥ (1:ℝ), g y ≤ C := by
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hg.eventually_lt_const (show (0:ℝ) < 1 by norm_num))
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := (1:ℝ)) (b := max N 1)).bddAbove_image
        (hgc.mono Icc_subset_Ici_self)
      refine ⟨max C 1, fun y hy => ?_⟩
      rcases le_total y (max N 1) with h | h
      · exact le_trans (hC (mem_image_of_mem g ⟨hy, h⟩)) (le_max_left _ _)
      · exact le_trans (hN y (le_trans (le_max_left _ _) h)).le (le_max_right _ _)
    have htb : ∀ R, 1 < R → t R ≤ t 1 + √(1 + C^2) * B := by
      intro R hR
      have hle : (∫ y in (1:ℝ)..R, g y) ≤ ∫ y in (1:ℝ)..R, √(1 + C^2) * k y := by
        apply intervalIntegral.integral_mono_on hR.le (hgi R hR.le) ((hki R hR.le).const_mul _)
        intro y hy
        have hgy := (hd y hy.1).2.2
        have hs : √(1 + (g y)^2) ≤ √(1 + C^2) :=
          sqrt_le_sqrt (by nlinarith [hC y hy.1])
        have hs0 : 0 < √(1 + (g y)^2) := by positivity
        have e : g y = √(1 + (g y)^2) * k y := by
          simp only [hk]; field_simp
        calc g y = √(1 + (g y)^2) * k y := e
          _ ≤ √(1 + C^2) * k y := mul_le_mul_of_nonneg_right hs (hk0 y hy.1)
      rw [intervalIntegral.integral_const_mul, hgt R hR.le] at hle
      have := mul_le_mul_of_nonneg_left (hIB R hR) (sqrt_nonneg (1 + C^2))
      simp only [hI] at this
      linarith
    set u : ℝ → ℝ := fun x => t (max x 2) with hu
    have um : Monotone u := fun x y hxy =>
      hmono.monotoneOn (show (1:ℝ) ≤ max x 2 from le_trans (by norm_num) (le_max_right _ _))
        (show (1:ℝ) ≤ max y 2 from le_trans (by norm_num) (le_max_right _ _))
        (max_le_max hxy le_rfl)
    have ub : BddAbove (range u) := ⟨t 1 + √(1 + C^2) * B, by
      rintro _ ⟨x, rfl⟩
      exact htb _ (lt_of_lt_of_le (by norm_num) (le_max_right _ _))⟩
    have ht : Tendsto t atTop (𝓝 (⨆ x, u x)) := by
      refine (tendsto_atTop_ciSup um ub).congr' ?_
      filter_upwards [eventually_ge_atTop 2] with y hy
      simp [hu, max_eq_left hy]
    set T := ⨆ x, u x
    refine ⟨T, ht, ?_, ?_⟩
    · intro a ha b hb hab
      have := hmono ha hb hab
      simp only; linarith
    · intro a ha
      refine ⟨?_, ht.sub_const _⟩
      have ha1 : (1:ℝ) ≤ a+1 := by linarith
      have h1 : t a < t (a+1) := hmono ha ha1 (by linarith)
      have h2 : t (a+1) ≤ T := by
        refine ge_of_tendsto ht ?_
        filter_upwards [eventually_ge_atTop (a+1)] with y hy
        exact hmono.monotoneOn ha1 (ha1.trans hy) hy
      linarith
  · rintro ⟨T, ht, -, hpos⟩
    refine ⟨T - t 1, fun R hR => ?_⟩
    rw [key R hR]
    have h1 : I R ≤ ∫ y in (1:ℝ)..R, g y :=
      intervalIntegral.integral_mono_on hR (hki R hR) (hgi R hR) (fun y hy => hkg y hy.1)
    rw [hgt R hR] at h1
    have h2 := (hpos R hR).1
    have h3 := mul_nonneg (sub_nonneg.2 hR) (hk0 R hR)
    linarith

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_408133.main := by
  have G1 : Graph log (fun y => y⁻¹) (fun y => -(y^2)⁻¹) := by
    refine ⟨fun y hy => ?_, ?_, tendsto_inv_atTop_zero⟩
    · have h0 : (0:ℝ) < y := by linarith
      exact ⟨Real.hasDerivAt_log h0.ne', hasDerivAt_inv h0.ne', inv_pos.2 h0⟩
    · refine (ContinuousOn.inv₀ (continuousOn_id.pow 2) (fun y hy => ?_)).neg
      have h0 : (0:ℝ) < y := lt_of_lt_of_le one_pos hy
      exact pow_ne_zero 2 h0.ne'
  have G2 : Graph (fun y => -y⁻¹) (fun y => (y^2)⁻¹) (fun y => -2 / y^3) := by
    refine ⟨fun y hy => ?_, ?_, (tendsto_pow_atTop two_ne_zero).inv_tendsto_atTop⟩
    · have h0 : (0:ℝ) < y := by linarith
      refine ⟨?_, ?_, by positivity⟩
      · exact (hasDerivAt_inv h0.ne').neg.congr_deriv (by ring)
      · have := (hasDerivAt_pow 2 y).inv (pow_ne_zero 2 h0.ne')
        refine this.congr_deriv ?_
        have := h0.ne'
        push_cast
        field_simp
    · refine continuousOn_const.div (continuousOn_id.pow 3) (fun y hy => ?_)
      have h0 : (0:ℝ) < y := lt_of_lt_of_le one_pos hy
      exact pow_ne_zero 3 h0.ne'
  refine ⟨OMA_H_S.equiv, ⟨G1, fun h => ?_⟩, G2, ?_, fun a _ => ?_⟩
  · obtain ⟨T, hT, -⟩ := (OMA_H_S.equiv _ _ _ G1).1 h
    exact not_tendsto_atTop_of_tendsto_nhds hT Real.tendsto_log_atTop
  · refine (OMA_H_S.equiv _ _ _ G2).2 ⟨0, ?_, ?_, fun a ha => ?_⟩
    · simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg
    · intro a ha b hb hab
      have h0 : (0:ℝ) < a := lt_of_lt_of_le one_pos ha
      have := inv_strictAnti₀ h0 hab
      simpa using this
    · have h0 : (0:ℝ) < a := lt_of_lt_of_le one_pos ha
      refine ⟨by simpa using h0, ?_⟩
      exact ((tendsto_inv_atTop_zero (𝕜 := ℝ)).neg.sub_const _).congr (fun _ => rfl) |>.trans (by simp)
  · simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg.add_const a⁻¹
