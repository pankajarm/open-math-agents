import OMAStatements.S_mo_335706
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_335706.main := by
  intro k p _ _ root hli B
  classical
  let F : (Finset (Fin k) → ℤ) → (Fin k → ℝ) → ℝ :=
    fun c x => OMA.S_mo_335706.boundedCombination c x
  let S : Finset (Finset (Fin k) → ℤ) :=
    (Fintype.piFinset (fun _ : Finset (Fin k) => Finset.Icc (-(B : ℤ)) B)).filter (fun c => c ≠ 0)
  have hpos : ∀ c ∈ S, 0 < |F c root| := by
    intro c hc
    have hc0 : c ≠ 0 := (Finset.mem_filter.mp hc).2
    rw [abs_pos]
    intro h0
    apply hc0
    have hz := Fintype.linearIndependent_iff.mp hli (fun s => (c s : ℚ)) (by
      simp only [F, OMA.S_mo_335706.boundedCombination] at h0
      simpa only [Rat.smul_def, Rat.cast_intCast] using h0)
    funext s
    exact_mod_cast hz s
  obtain ⟨δ, hδ, hδle⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ c ∈ S, δ ≤ |F c root| / 2 := by
    by_cases hS : S.Nonempty
    · refine ⟨(S.image (fun c => |F c root| / 2)).min' (hS.image _), ?_, ?_⟩
      · obtain ⟨c, hc, he⟩ := Finset.mem_image.mp
          (Finset.min'_mem (S.image (fun c => |F c root| / 2)) (hS.image _))
        rw [← he]
        exact half_pos (hpos c hc)
      · intro c hc
        exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hc)
    · refine ⟨1, one_pos, ?_⟩
      intro c hc
      exact absurd ⟨c, hc⟩ hS
  have hev : ∀ᶠ x in nhds root, ∀ c ∈ S, δ ≤ |F c x| := by
    rw [Filter.eventually_all_finset]
    intro c hc
    have hcont : Continuous (F c) := by
      simp only [F, OMA.S_mo_335706.boundedCombination, OMA.S_mo_335706.radicalProduct]
      fun_prop
    have h1 := (hcont.tendsto root).eventually
      (Metric.ball_mem_nhds (F c root) (half_pos (hpos c hc)))
    filter_upwards [h1] with x hx
    rw [Real.dist_eq] at hx
    have := hδle c hc
    have h2 : |F c root| - |F c x| ≤ |F c x - F c root| := by
      have := abs_sub_abs_le_abs_sub (F c root) (F c x)
      rwa [abs_sub_comm (F c root)] at this
    linarith
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨ε, δ, hε, hδ, ?_⟩
  intro a ha c hc hB
  have hd : dist (fun i => ((a i : ℚ) : ℝ)) root < ε := by
    rw [dist_pi_lt_iff hε]
    intro i
    rw [Real.dist_eq]
    exact ha i
  have hcS : c ∈ S := by
    refine Finset.mem_filter.mpr ⟨?_, hc⟩
    rw [Fintype.mem_piFinset]
    intro s
    rw [Finset.mem_Icc]
    exact abs_le.mp (hB s)
  exact hball hd c hcS
