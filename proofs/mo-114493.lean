import OMAStatements.S_mo_114493
import Mathlib

namespace OMA.S_mo_114493

theorem w_disproof : ¬ (∀ k : ℕ, 2 ≤ k → ∀ (n : ℕ) (f : Fin n → (Fin k → ℂ) → ℂ), (∀ i, BddHol (f i)) →
      (∀ z ∈ Metric.ball (0 : Fin k → ℂ) 1, ∃ i, f i z ≠ 0) →
      ∃ g : Fin n → (Fin k → ℂ) → ℂ, (∀ i, BddHol (g i)) ∧
        ∀ z ∈ Metric.ball (0 : Fin k → ℂ) 1, ∑ i, f i z * g i z = 1) := by
  intro H
  let f : Fin 1 → (Fin 2 → ℂ) → ℂ := fun _ z => 1 - z 0
  have hf : ∀ i, BddHol (f i) := by
    intro i
    refine ⟨?_, 2, fun z hz => ?_⟩
    · exact ((differentiable_const (1 : ℂ)).sub (differentiable_apply (0 : Fin 2))).differentiableOn
    · rw [Metric.mem_ball, dist_zero_right] at hz
      have h0 : ‖z 0‖ ≤ ‖z‖ := norm_le_pi_norm z 0
      calc ‖1 - z 0‖ ≤ ‖(1 : ℂ)‖ + ‖z 0‖ := norm_sub_le 1 (z 0)
        _ = 1 + ‖z 0‖ := by simp
        _ ≤ 2 := by linarith
  have hnz : ∀ z ∈ Metric.ball (0 : Fin 2 → ℂ) 1, ∃ i, f i z ≠ 0 := by
    intro z hz
    refine ⟨0, ?_⟩
    intro h0
    rw [Metric.mem_ball, dist_zero_right] at hz
    have h1 : z 0 = 1 := sub_eq_zero.mp h0 |>.symm
    have h2 : ‖z 0‖ ≤ ‖z‖ := norm_le_pi_norm z 0
    rw [h1, norm_one] at h2
    linarith
  obtain ⟨g, hg, hsum⟩ := H 2 le_rfl 1 f hf hnz
  obtain ⟨_, M, hM⟩ := hg 0
  set d : ℝ := max M 0 + 2 with hd_def
  have hd_pos : 0 < d := by positivity
  have hd_gt : 1 < d := by
    have : 0 ≤ max M 0 := le_max_right M 0
    linarith
  set r : ℝ := 1 - 1 / d with hr_def
  have hr_pos : 0 < r := by
    rw [hr_def]
    have : 1 / d < 1 := (div_lt_one hd_pos).mpr hd_gt
    linarith
  have hr_lt : r < 1 := by
    rw [hr_def]
    have : 0 < 1 / d := div_pos one_pos hd_pos
    linarith
  let z : Fin 2 → ℂ := fun _ => (r : ℂ)
  have hz : z ∈ Metric.ball (0 : Fin 2 → ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff zero_lt_one]
    intro i
    show ‖(r : ℂ)‖ < 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
    exact hr_lt
  have heq := hsum z hz
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, f] at heq
  have hsub : (1 : ℂ) - z 0 = ((1 / d : ℝ) : ℂ) := by
    show (1 : ℂ) - (r : ℂ) = ((1 / d : ℝ) : ℂ)
    rw [hr_def]
    push_cast
    ring
  rw [hsub] at heq
  have hnorm : ‖((1 / d : ℝ) : ℂ)‖ * ‖g 0 z‖ = 1 := by
    rw [← norm_mul, heq, norm_one]
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hd_pos)] at hnorm
  have hgz : ‖g 0 z‖ = d := by
    have hne : (1 / d : ℝ) ≠ 0 := (div_pos one_pos hd_pos).ne'
    have := congrArg (fun t => d * t) hnorm
    field_simp at this
    linarith
  have hle := hM z hz
  have hMd : M < d := by
    have : M ≤ max M 0 := le_max_left M 0
    linarith
  linarith

end OMA.S_mo_114493

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_114493.main) := OMA.S_mo_114493.w_disproof
