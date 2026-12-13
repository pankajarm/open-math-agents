import OMAStatements.S_mo_464374
import Mathlib

namespace OMA.W2694

open MeasureTheory Filter

theorem mainthm (X : Type) [MeasurableSpace X] (μ : Measure X) (q : ℝ) (hq : 0 < q)
    (f : X → ℝ) (hf : ¬ (f =ᵐ[μ] 0)) :
    Tendsto (fun p : ℝ => OMA.S_mo_464374.lorentzNorm μ f p q) atTop (nhds ⊤) := by
  have hne : μ {x | f x ≠ 0} ≠ 0 := by
    intro h
    apply hf
    rw [Filter.EventuallyEq, ae_iff]
    simpa using h
  have hU : {x | f x ≠ 0} = ⋃ n : ℕ, {x | 1 / ((n : ℝ) + 1) < |f x|} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro h
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.mpr h)
      exact ⟨n, hn⟩
    · rintro ⟨n, hn⟩ h
      rw [h, abs_zero] at hn
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  obtain ⟨n, hn⟩ : ∃ n : ℕ, μ {x | 1 / ((n : ℝ) + 1) < |f x|} ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hne
    rw [hU]
    exact measure_iUnion_null hc
  set t0 : ℝ := 1 / ((n : ℝ) + 1) with ht0d
  have ht0 : 0 < t0 := by positivity
  set a := μ {x | t0 < |f x|} with ha
  set b : ENNReal := min a 1 with hb
  have hb0 : b ≠ 0 := (lt_min (pos_iff_ne_zero.mpr hn) one_pos).ne'
  have hb1 : b ≤ 1 := min_le_right _ _
  set c : ℝ := min ((t0 / 2) ^ (q - 1)) (t0 ^ (q - 1)) with hcd
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  have hct : ∀ t ∈ Set.Icc (t0 / 2) t0, c ≤ t ^ (q - 1) := by
    intro t ht
    rcases le_total 0 (q - 1) with h | h
    · exact (min_le_left _ _).trans (Real.rpow_le_rpow (by positivity) ht.1 h)
    · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos (by linarith [ht.1]) ht.2 h)
  set L : ENNReal := ENNReal.ofReal c * b * ENNReal.ofReal (t0 / 2) with hL
  have hL0 : L ≠ 0 := by
    rw [hL]
    refine mul_ne_zero (mul_ne_zero ?_ hb0) ?_
    · exact (ENNReal.ofReal_pos.mpr hc).ne'
    · exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hI : ∀ p : ℝ, q ≤ p → L ≤ ∫⁻ t in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (t ^ (q - 1)) * (μ {x | t < |f x|}) ^ (q / p) := by
    intro p hp
    have hp0 : 0 < p := hq.trans_le hp
    have hqp : q / p ≤ 1 := (div_le_one hp0).mpr hp
    calc L = ∫⁻ t in Set.Icc (t0 / 2) t0, ENNReal.ofReal c * b := by
          rw [setLIntegral_const, Real.volume_Icc, hL]
          congr 2
          ring
      _ ≤ ∫⁻ t in Set.Icc (t0 / 2) t0,
            ENNReal.ofReal (t ^ (q - 1)) * (μ {x | t < |f x|}) ^ (q / p) := by
          apply lintegral_mono_ae
          refine ae_restrict_of_forall_mem measurableSet_Icc ?_
          intro t ht
          apply mul_le_mul' (ENNReal.ofReal_le_ofReal (hct t ht))
          have h1 : b ≤ b ^ (q / p) := by
            have := ENNReal.rpow_le_rpow_of_exponent_ge hb1 hqp
            rwa [ENNReal.rpow_one] at this
          have h2 : b ≤ μ {x | t < |f x|} := by
            refine (min_le_left _ _).trans (measure_mono ?_)
            intro x hx
            simp only [Set.mem_ofPred_eq] at hx ⊢
            linarith [ht.2]
          exact h1.trans (ENNReal.rpow_le_rpow h2 (by positivity))
      _ ≤ ∫⁻ t in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (t ^ (q - 1)) * (μ {x | t < |f x|}) ^ (q / p) := by
          apply lintegral_mono_set
          intro t ht
          simp only [Set.mem_Ioi]
          linarith [ht.1]
  have hlow : ∀ᶠ p in atTop, ENNReal.ofReal (p ^ (1 / q)) * L ^ (1 / q) ≤
      OMA.S_mo_464374.lorentzNorm μ f p q := by
    refine eventually_atTop.2 ⟨q, fun p hp => ?_⟩
    unfold OMA.S_mo_464374.lorentzNorm
    exact mul_le_mul_right (ENNReal.rpow_le_rpow (hI p hp) (by positivity)) _
  have hL' : L ^ (1 / q) ≠ 0 := by
    intro h
    rw [ENNReal.rpow_eq_zero_iff] at h
    rcases h with h | h
    · exact hL0 h.1
    · have := h.2; have : (0 : ℝ) < 1 / q := by positivity
      linarith [h.2]
  have hT : Tendsto (fun p : ℝ => ENNReal.ofReal (p ^ (1 / q)) * L ^ (1 / q)) atTop (nhds ⊤) := by
    have h1 : Tendsto (fun p : ℝ => ENNReal.ofReal (p ^ (1 / q))) atTop (nhds ⊤) :=
      ENNReal.tendsto_ofReal_atTop.comp (tendsto_rpow_atTop (by positivity))
    have h2 := ENNReal.Tendsto.mul_const (b := L ^ (1 / q)) h1 (Or.inl ENNReal.top_ne_zero)
    rwa [ENNReal.top_mul hL'] at h2
  exact tendsto_nhds_top_mono hT hlow

end OMA.W2694

theorem OMA.solution : type_of% @OMA.S_mo_464374.main :=
  fun X _ μ q hq f hf => OMA.W2694.mainthm X μ q hq f hf
