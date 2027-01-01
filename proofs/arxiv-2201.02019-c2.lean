import OMAStatements.S_arxiv_2201_02019_c2
import Mathlib

namespace WF03b

lemma bounded_attained (γ : ℝ → ℝ × ℝ) (T : ℝ) (hT : 0 < T) (hc : Continuous γ)
    (hp : ∀ t, γ (t + T) = γ t) :
    ∃ t₀, ∀ t, ‖γ t‖ ≤ ‖γ t₀‖ := by
  have hK : IsCompact (Set.Icc 0 T) := isCompact_Icc
  obtain ⟨t₀, ht₀, hmax⟩ := hK.exists_isMaxOn (Set.nonempty_Icc.2 hT.le)
    (hc.norm.continuousOn)
  refine ⟨t₀, fun t => ?_⟩
  have hper : Function.Periodic γ T := hp
  obtain ⟨s, hs, hst⟩ := hper.exists_mem_Ico₀ hT t
  rw [hst]
  exact hmax (Set.Ico_subset_Icc_self hs)

end WF03b

open WF03b in
theorem OMA.solution : type_of% @OMA.S_arxiv_2201_02019_c2.main := by
  intro L γ T hT hd hp hnc ε hε
  have hc : Continuous γ := continuous_iff_continuousAt.2 (fun t => (hd t).continuousAt)
  obtain ⟨t₀, hmax⟩ := bounded_attained γ T hT hc hp
  set M := ‖γ t₀‖ with hM
  have hMpos : 0 < M := by
    obtain ⟨s, t, hst⟩ := hnc
    by_contra h
    push_neg at h
    have h0 : ∀ u, γ u = 0 := fun u => norm_le_zero_iff.1 (le_trans (hmax u) h)
    exact hst (by rw [h0 s, h0 t])
  set c : ℝ := 1 + ε / (2 * M) with hcdef
  have hc1 : 1 < c := by
    have : 0 < ε / (2 * M) := div_pos hε (by linarith)
    linarith
  refine ⟨fun t => c • γ t, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    have := (hd t).const_smul c
    rw [map_smul]
    exact this
  · intro t
    simp [hp t]
  · obtain ⟨s, t, hst⟩ := hnc
    refine ⟨s, t, fun h => hst ?_⟩
    exact smul_right_injective _ (by linarith : c ≠ 0) h
  · intro h
    have hmem : c • γ t₀ ∈ Set.range γ := h ▸ ⟨t₀, rfl⟩
    obtain ⟨u, hu⟩ := hmem
    have h1 := hmax u
    rw [hu, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)] at h1
    nlinarith
  · intro t
    rw [dist_eq_norm]
    have e : c • γ t - γ t = (ε / (2 * M)) • γ t := by
      rw [hcdef, add_smul, one_smul]; abel
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hε (by linarith))]
    have h1 := hmax t
    calc ε / (2 * M) * ‖γ t‖ ≤ ε / (2 * M) * M :=
          mul_le_mul_of_nonneg_left h1 (div_pos hε (by linarith)).le
      _ = ε / 2 := by field_simp
      _ < ε := by linarith
