import OMAStatements.S_mo_479235_c2
import Mathlib

open MeasureTheory Filter Topology OMA.S_mo_479235_c2
open scoped ENNReal

namespace R5M479235

instance : IsProbabilityMeasure μ01 := by
  constructor
  simp [μ01]

lemma meas_bump (i : ℕ) : μ01 (Set.Icc (0 : ℝ) (1 / ((i : ℝ) + 1))) =
    ENNReal.ofReal (1 / ((i : ℝ) + 1)) := by
  have hpos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
  have hle : 1 / ((i : ℝ) + 1) ≤ 1 := by
    rw [div_le_one hpos]; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  rw [μ01, Measure.restrict_apply measurableSet_Icc,
    Set.Icc_inter_Icc, max_self, min_eq_left hle, Real.volume_Icc, sub_zero]

lemma bump_sub (i : ℕ) : bump i - (0 : ℝ → ℝ) =
    (Set.Icc (0 : ℝ) (1 / ((i : ℝ) + 1))).indicator (fun _ => (1 : ℝ)) := by
  rw [sub_zero]; rfl

end R5M479235

open R5M479235 in
theorem OMA.solution : type_of% @OMA.S_mo_479235_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro f h hf hh
    have mono : Monotone (fun p => F p f h) := by
      intro p q hpq
      apply limsup_le_limsup
      · exact Eventually.of_forall fun i =>
          eLpNorm_le_eLpNorm_of_exponent_le hpq ((hf i).sub hh)
      · isBoundedDefault
      · isBoundedDefault
    have monoN : Monotone (fun n : ℕ => F n f h) :=
      mono.comp (fun a b hab => by exact_mod_cast hab)
    refine ⟨mono, tendsto_atTop_iSup monoN, ?_⟩
    exact iSup_le fun n => mono le_top
  · intro p hp
    rcases eq_or_ne p 0 with rfl | hp0
    · simp [F]
    have hr : 0 < 1 / p.toReal := by
      have := ENNReal.toReal_pos hp0 hp
      positivity
    have key : ∀ i : ℕ, eLpNorm (bump i - 0) p μ01 =
        (ENNReal.ofReal (1 / ((i : ℝ) + 1))) ^ (1 / p.toReal) := by
      intro i
      rw [bump_sub, eLpNorm_indicator_const measurableSet_Icc hp0 hp, meas_bump]
      simp
    have lim : Tendsto (fun i : ℕ => (ENNReal.ofReal (1 / ((i : ℝ) + 1))) ^ (1 / p.toReal))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun i : ℕ => ENNReal.ofReal (1 / ((i : ℝ) + 1))) atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 := (ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto 0
      rw [ENNReal.zero_rpow_of_pos hr] at h2
      exact h2.comp h1
    unfold F
    simp_rw [key]
    exact lim.limsup_eq
  · have key : ∀ i : ℕ, eLpNorm (bump i - 0) ⊤ μ01 = 1 := by
      intro i
      have hpos : (0 : ℝ) < 1 / ((i : ℝ) + 1) := by positivity
      rw [bump_sub, eLpNorm_exponent_top, eLpNormEssSup_indicator_const_eq]
      · simp
      · rw [meas_bump]; simpa using hpos
    unfold F
    simp_rw [key]
    exact limsup_const 1
