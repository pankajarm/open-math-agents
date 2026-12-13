import OMAStatements.S_mo_450502
import Mathlib

-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_450502.main := by
  intro t b₁ b₂ f g ht hb hf hg hfg s hs
  have mem : ∀ τ ∈ Set.Icc (0 : ℝ) t, t - τ ∈ Set.Icc (0 : ℝ) t := fun τ hτ =>
    ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have dg : ∀ τ ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt (fun τ => g (t - τ)) (-b₂ (t - τ) (g (t - τ))) τ :=
    fun τ hτ => HasDerivAt.comp_const_sub t τ (hg _ (mem τ hτ))
  have df : ∀ τ ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt (fun τ => f (t - τ)) (-b₁ (t - τ) (f (t - τ))) τ :=
    fun τ hτ => HasDerivAt.comp_const_sub t τ (hf _ (mem τ hτ))
  have key := image_le_of_deriv_right_lt_deriv_boundary' (a := 0) (b := t)
    (f := fun τ => g (t - τ)) (f' := fun τ => -b₂ (t - τ) (g (t - τ)))
    (B := fun τ => f (t - τ)) (B' := fun τ => -b₁ (t - τ) (f (t - τ)))
    (fun τ hτ => (dg τ hτ).continuousAt.continuousWithinAt)
    (fun τ hτ => (dg τ (Set.Ico_subset_Icc_self hτ)).hasDerivWithinAt)
    (by simp [hfg])
    (fun τ hτ => (df τ hτ).continuousAt.continuousWithinAt)
    (fun τ hτ => (df τ (Set.Ico_subset_Icc_self hτ)).hasDerivWithinAt)
    (fun τ _ he => by
      rw [he]
      linarith [hb (t - τ) (f (t - τ))])
  have := key (x := t - s) (mem s hs)
  simpa using this
