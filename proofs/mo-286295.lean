import OMAStatements.S_mo_286295
import Mathlib
-- Credit: @pankajarm

open MeasureTheory Filter

theorem x214w7_inner (t ε s : ℝ) (hε : 0 < ε) (C : ℝ → ℝ)
    (hi : IntegrableOn C (Set.Icc 0 t))
    (h1 : ∀ u, C u ≤ 1) (h0 : ∀ u, ε ≤ |s - u| → C u = 0) :
    ∫ u in Set.Icc 0 t, C u ≤ 2 * ε := by
  have hle : ∀ u, C u ≤ (Set.Ioo (s - ε) (s + ε)).indicator (fun _ => (1:ℝ)) u := by
    intro u
    by_cases hu : u ∈ Set.Ioo (s - ε) (s + ε)
    · rw [Set.indicator_of_mem hu]; exact h1 u
    · rw [Set.indicator_of_notMem hu]
      have : ε ≤ |s - u| := by
        simp only [Set.mem_Ioo, not_and_or, not_lt] at hu
        rw [le_abs]; rcases hu with h | h
        · left; linarith
        · right; linarith
      rw [h0 u this]
  have hint : IntegrableOn ((Set.Ioo (s - ε) (s + ε)).indicator (fun _ => (1:ℝ))) (Set.Icc 0 t) := by
    apply Integrable.indicator _ measurableSet_Ioo
    exact integrableOn_const (by simp) |>.integrable
  calc ∫ u in Set.Icc 0 t, C u
      ≤ ∫ u in Set.Icc 0 t, (Set.Ioo (s - ε) (s + ε)).indicator (fun _ => (1:ℝ)) u :=
        integral_mono hi hint hle
    _ = (volume.restrict (Set.Icc 0 t)).real (Set.Ioo (s - ε) (s + ε)) := by
        have := integral_indicator_one (μ := volume.restrict (Set.Icc (0:ℝ) t))
          (measurableSet_Ioo (a := s - ε) (b := s + ε))
        exact this
    _ ≤ volume.real (Set.Ioo (s - ε) (s + ε)) := by
        rw [measureReal_restrict_apply measurableSet_Ioo]
        exact measureReal_mono Set.inter_subset_left (by simp)
    _ = 2 * ε := by
        rw [Real.volume_real_Ioo_of_le (by linarith)]; ring

theorem OMA.solution : type_of% @OMA.S_mo_286295.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have := h 0
    norm_num at this
  · intro u
    rcases lt_trichotomy u 0 with h | h | h
    · simp [h, h.ne, not_lt.mpr h.le]; norm_num
    · subst h; simp
    · simp [h, h.ne', not_lt.mpr h.le]
  · intro t C ht hi1 hi2 h1 h0
    have key : ∀ ε > 0, ∫ s in Set.Icc 0 t, ∫ u in Set.Icc 0 t, C ε s u ≤ 2 * ε * t := by
      intro ε hε
      calc ∫ s in Set.Icc 0 t, ∫ u in Set.Icc 0 t, C ε s u
          ≤ ∫ s in Set.Icc 0 t, (2 * ε) := by
            apply setIntegral_mono_on (hi2 ε hε) (integrableOn_const (by simp)) measurableSet_Icc
            intro s hs
            exact x214w7_inner t ε s hε (C ε s) (hi1 ε hε s hs) (h1 ε hε s) (h0 ε hε s)
        _ = 2 * ε * t := by
            simp [Real.volume_real_Icc_of_le ht]; ring
    refine ⟨key, fun hnn => ?_⟩
    have hlim : Tendsto (fun ε : ℝ => 2 * ε * t) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have : Tendsto (fun ε : ℝ => 2 * ε * t) (nhds 0) (nhds (2 * 0 * t)) := by
        exact ((continuous_const.mul continuous_id).mul continuous_const).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    · filter_upwards [self_mem_nhdsWithin] with ε hε using hnn ε hε
    · filter_upwards [self_mem_nhdsWithin] with ε hε using key ε hε
