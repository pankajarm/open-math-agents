import OMAStatements.S_mo_479292
import Mathlib

namespace OMA.S_mo_479292

open MeasureTheory Filter Topology

private lemma dirPorous_singleton_zero {α : ℝ} (hα0 : 0 < α) :
    DirPorous α ({(0 : UnitAddCircle)} : Set UnitAddCircle) := by
  let ε₀ : ℝ := min (1 / 4) ((1 / 2 : ℝ) ^ (1 / α))
  have hε₀ : 0 < ε₀ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨ε₀, hε₀, ?_⟩
  intro θ hθ ε hεpos hεlt
  rw [Set.mem_singleton_iff] at hθ
  subst hθ
  have hε4 : ε < 1 / 4 := lt_of_lt_of_le hεlt (min_le_left _ _)
  have hεrpow : ε < (1 / 2 : ℝ) ^ (1 / α) := lt_of_lt_of_le hεlt (min_le_right _ _)
  refine ⟨ε, 1 - ε, by linarith, by linarith, ?_, ?_, ?_⟩
  · have h1 : ε ^ α ≤ ((1 / 2 : ℝ) ^ (1 / α)) ^ α :=
      Real.rpow_le_rpow hεpos.le hεrpow.le hα0.le
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), one_div_mul_cancel hα0.ne',
      Real.rpow_one] at h1
    linarith
  · rw [Set.disjoint_singleton_right]
    rintro ⟨t, ⟨ht1, ht2⟩, hteq⟩
    have hmem : t ∈ AddSubgroup.zmultiples (1 : ℝ) := by
      have : ((t : ℝ) : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) := hteq
      rw [QuotientAddGroup.eq] at this
      simpa using this
    rw [AddSubgroup.mem_zmultiples_iff] at hmem
    obtain ⟨k, hk⟩ := hmem
    simp only [zsmul_eq_mul, mul_one] at hk
    have hk0 : (0 : ℝ) < (k : ℝ) := by linarith
    have hk1 : (k : ℝ) < 1 := by linarith
    have hk0' : (0 : ℤ) < k := by exact_mod_cast hk0
    have hk1' : k < 1 := by exact_mod_cast hk1
    omega
  · have hmem : ((ε : ℝ) : UnitAddCircle) ∈ arc ε (1 - ε) :=
      ⟨ε, ⟨le_rfl, by linarith⟩, rfl⟩
    refine le_trans (Metric.infDist_le_dist_of_mem hmem) ?_
    have hdist : dist (0 : UnitAddCircle) ((ε : ℝ) : UnitAddCircle) ≤ ‖ε‖ := by
      rw [dist_zero_left]
      exact QuotientAddGroup.norm_mk_le_norm
    refine le_trans hdist ?_
    rw [Real.norm_eq_abs, abs_of_pos hεpos]

private theorem w_disproof :
    ¬ (∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∃ φ : ℕ → ℝ, (∀ n, 0 < φ n) ∧ Tendsto φ atTop (𝓝 0) ∧
        ∀ (μ : Measure UnitAddCircle), IsFiniteMeasure μ → ∀ E : Set UnitAddCircle,
          IsClosed E → DirPorous α E → μ Eᶜ = 0 →
            ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ‖∫ θ, fourier (-(n : ℤ)) θ ∂μ‖ ≤ C * φ n) := by
  rintro ⟨α, hα0, -, φ, -, hφ0, hbound⟩
  let μ : Measure UnitAddCircle := Measure.dirac 0
  have hμc : μ ({(0 : UnitAddCircle)} : Set UnitAddCircle)ᶜ = 0 := by
    simp [μ, Measure.dirac_apply']
  obtain ⟨C, hC⟩ := hbound μ inferInstance {0} isClosed_singleton (dirPorous_singleton_zero hα0) hμc
  have hint : ∀ n : ℕ, ‖∫ θ, fourier (-(n : ℤ)) θ ∂μ‖ = 1 := by
    intro n
    rw [integral_dirac]
    simp [fourier_apply]
  have hle : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ C * φ n := by
    filter_upwards [hC] with n hn
    rwa [hint n] at hn
  have htend : Tendsto (fun n => C * φ n) atTop (𝓝 0) := by
    simpa using hφ0.const_mul C
  have h10 : (1 : ℝ) ≤ 0 := ge_of_tendsto htend hle
  norm_num at h10

end OMA.S_mo_479292

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_479292.main) := OMA.S_mo_479292.w_disproof
