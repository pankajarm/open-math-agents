import OMAStatements.S_mo_349838
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_349838

theorem fwd (θ f : ℝ → ℝ)
    (h : ∀ h : ℕ, (∫ s in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * (θ s : ℂ)) * (Real.cos ((h : ℝ) * f s) : ℂ)) = 0) :
    (∫ s in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (θ s : ℂ))) = 0 := by
  have := h 0
  simpa using this

theorem bwd (θ : ℝ → ℝ)
    (h0 : (∫ s in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (θ s : ℂ))) = 0) (h : ℕ) :
    (∫ s in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * (θ s : ℂ)) * (Real.cos ((h : ℝ) * (fun _ => (1 : ℝ)) s) : ℂ)) = 0 := by
  rw [intervalIntegral.integral_mul_const, h0, zero_mul]

theorem one_ne : (fun _ : ℝ => (1 : ℝ)) ≠ 0 := by
  intro hc
  have := congrFun hc 0
  simp at this

theorem full_statement :
    ∀ (θ : ℝ → ℝ), Function.Periodic θ (2 * Real.pi) → ContDiff ℝ ⊤ θ →
      ((∃ f : ℝ → ℝ, Function.Periodic f (2 * Real.pi) ∧ ContDiff ℝ ⊤ f ∧ f ≠ 0 ∧
          ∀ h : ℕ, (∫ s in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (Complex.I * (θ s : ℂ)) * (Real.cos ((h : ℝ) * f s) : ℂ)) = 0) ↔
        (∫ s in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (θ s : ℂ))) = 0) ∧
      ((∃ f : ℝ → ℝ, Function.Periodic f (2 * Real.pi) ∧ AnalyticOnNhd ℝ f Set.univ ∧ f ≠ 0 ∧
          ∀ h : ℕ, (∫ s in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (Complex.I * (θ s : ℂ)) * (Real.cos ((h : ℝ) * f s) : ℂ)) = 0) ↔
        (∫ s in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (θ s : ℂ))) = 0) := by
  intro θ _ _
  refine ⟨⟨fun ⟨f, _, _, _, hf⟩ => fwd θ f hf, fun h0 => ⟨fun _ => 1, fun _ => rfl, contDiff_const, one_ne, bwd θ h0⟩⟩,
    ⟨fun ⟨f, _, _, _, hf⟩ => fwd θ f hf, fun h0 => ⟨fun _ => 1, fun _ => rfl,
      fun x _ => analyticAt_const, one_ne, bwd θ h0⟩⟩⟩

end OMA.S_mo_349838

theorem OMA.solution : type_of% @OMA.S_mo_349838.main := OMA.S_mo_349838.full_statement
