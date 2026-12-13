import OMAStatements.S_mo_382521
import Mathlib
-- Credit: @pankajarm

theorem OMA.normconst382521 (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (H : E →ₗ[ℂ] E) (hH : ∀ u v : E, inner ℂ (H u) v = inner ℂ u (H v))
    (ψ : ℝ → E) (hψ : ∀ t : ℝ, HasDerivAt ψ (-Complex.I • H (ψ t)) t) (t : ℝ) :
    ‖ψ t‖ = ‖ψ 0‖ := by
  have hd : ∀ s : ℝ, HasDerivAt (fun s => inner ℂ (ψ s) (ψ s)) (0 : ℂ) s := by
    intro s
    have := (hψ s).inner ℂ (hψ s)
    have h0 : inner ℂ (ψ s) (-Complex.I • H (ψ s)) + inner ℂ (-Complex.I • H (ψ s)) (ψ s)
        = 0 := by
      rw [inner_smul_right, inner_smul_left, hH]
      simp
    rwa [h0] at this
  have hdiff : Differentiable ℝ (fun s => inner ℂ (ψ s) (ψ s)) :=
    fun s => (hd s).differentiableAt
  have hc := is_const_of_deriv_eq_zero hdiff (fun s => (hd s).deriv) t 0
  simp only [inner_self_eq_norm_sq_to_K] at hc
  have h2 : ‖ψ t‖ ^ 2 = ‖ψ 0‖ ^ 2 := by exact_mod_cast hc
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2

theorem OMA.solution : type_of% @OMA.S_mo_382521.main := by
  intro E _ _ H hH
  refine ⟨fun ψ hψ t => OMA.normconst382521 E H hH ψ hψ t, ?_⟩
  intro ψ₁ ψ₂ h₁ h₂ h0 t
  have hφ : ∀ s : ℝ, HasDerivAt (fun s => ψ₁ s - ψ₂ s)
      (-Complex.I • H ((fun s => ψ₁ s - ψ₂ s) s)) s := by
    intro s
    show HasDerivAt _ (-Complex.I • H (ψ₁ s - ψ₂ s)) s
    rw [map_sub, smul_sub]
    exact (h₁ s).sub (h₂ s)
  have := OMA.normconst382521 E H hH _ hφ t
  simp only [h0, sub_self, norm_zero, norm_eq_zero] at this
  exact sub_eq_zero.mp this
