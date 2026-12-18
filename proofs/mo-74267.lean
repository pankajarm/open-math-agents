import OMAStatements.S_mo_74267

open OMA.S_mo_74267 MeasureTheory
open scoped ContDiff

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_74267.main) := by
  intro hmain
  have hmaps : Set.MapsTo (0 : ℂ → ℂ) disk disk := by
    intro z _
    simp [disk]
  have hsob : Sobolev 3 (0 : ℂ → ℂ) := by
    refine ⟨MemLp.zero, 0, 0, MemLp.zero, MemLp.zero, ?_, ?_⟩
    · intro φ _ _ _
      simp
    · intro φ _ _ _
      simp
  have han : AnalyticOnNhd ℝ (0 : ℂ → ℂ) disk := analyticOnNhd_const
  have hbel : SolvesBeltrami (0 : ℂ → ℂ) (0 : ℂ → ℂ) := by
    intro z _
    refine ⟨differentiableAt_const 0, ?_⟩
    simp
  obtain ⟨⟨_, _, g, _, hinv, _⟩, _⟩ := hmain 3 (by norm_num) 0 hmaps hsob han 0 hbel
  have h0_mem : (0 : ℂ) ∈ disk := by simp [disk]
  have hhalf_mem : ((1 / 2 : ℝ) : ℂ) ∈ disk := by
    simp [disk, Metric.mem_ball]
    norm_num
  have h1 : g 0 = 0 := hinv.1 h0_mem
  have h2 : g 0 = ((1 / 2 : ℝ) : ℂ) := hinv.1 hhalf_mem
  rw [h1] at h2
  norm_num at h2
