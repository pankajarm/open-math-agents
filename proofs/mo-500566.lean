import OMAStatements.S_mo_500566
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_500566.main := by
  refine ⟨?_, ?_⟩
  · intro α β _ _ _ _ e₁ e₂
    exact Subsingleton.elim e₁ e₂
  · intro ι α β₁ β₂ _ _ _ _ _ _ f e₁ e₂ h₁ h₂
    let φ : β₁ ≃o β₂ :=
      { toEquiv := e₁.symm.trans e₂
        map_rel_iff' := by
          intro b b'
          simp only [Equiv.trans_apply]
          have k1 : ∀ x : β₁, (f ∘ e₂.symm) (e₂ (e₁.symm x)) = (f ∘ e₁.symm) x := by
            intro x; simp
          rw [← h₂.le_iff_le, k1, k1, h₁.le_iff_le] }
    refine ⟨φ, ?_, ?_⟩
    · intro i
      show e₂ (e₁.symm (e₁ i)) = e₂ i
      simp
    · intro ψ hψ
      ext b
      have := hψ (e₁.symm b)
      rw [Equiv.apply_symm_apply] at this
      rw [this]
      rfl
