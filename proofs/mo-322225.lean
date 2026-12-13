import OMAStatements.S_mo_322225
import Mathlib
-- Credit: @pankajarm

theorem OMA.x213w5_part1 (k : ℕ) (φ : (Fin k → ℝ) →ₗ[ℝ] ℝ) (hφ : φ ≠ 0) :
    ¬ IsConnected {x : Fin k → ℝ | φ x ≠ 0} := by
  intro hc
  obtain ⟨v, hv⟩ : ∃ v, φ v ≠ 0 := by
    by_contra h
    push Not at h
    exact hφ (LinearMap.ext h)
  have hcont : Continuous φ := LinearMap.continuous_of_finiteDimensional φ
  have hi := hc.isPreconnected.image φ hcont.continuousOn
  have h1 : φ v ∈ φ '' {x : Fin k → ℝ | φ x ≠ 0} := ⟨v, hv, rfl⟩
  have h2 : -φ v ∈ φ '' {x : Fin k → ℝ | φ x ≠ 0} :=
    ⟨-v, by simpa using hv, by simp⟩
  have h0 : (0 : ℝ) ∈ φ '' {x : Fin k → ℝ | φ x ≠ 0} := by
    rcases lt_or_gt_of_ne hv with h | h
    · exact hi.Icc_subset h1 h2 ⟨h.le, by linarith⟩
    · exact hi.Icc_subset h2 h1 ⟨by linarith, h.le⟩
  obtain ⟨x, hx, hx0⟩ := h0
  exact hx hx0

theorem OMA.x213w5_part2 (k : ℕ) (V : Submodule ℝ (Fin k → ℝ))
    (hV : Module.finrank ℝ V + 2 ≤ k) : IsPathConnected (V : Set (Fin k → ℝ))ᶜ := by
  apply isPathConnected_compl_of_one_lt_codim
  have h := Submodule.finrank_quotient_add_finrank V
  rw [Module.finrank_fin_fun] at h
  have h1 : 1 < Module.finrank ℝ ((Fin k → ℝ) ⧸ V) := by omega
  rw [← Module.finrank_eq_rank]
  exact_mod_cast h1

theorem OMA.solution : type_of% @OMA.S_mo_322225.main := by
  intro k
  exact ⟨fun φ hφ => OMA.x213w5_part1 k φ hφ, fun V hV => OMA.x213w5_part2 k V hV⟩
