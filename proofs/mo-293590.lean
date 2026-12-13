import OMAStatements.S_mo_293590
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_293590.main := by
  intro G X _ _ _ _ _
  have hc : IsClosed {x : X | ∀ g : G, g • x = x} := by
    have : {x : X | ∀ g : G, g • x = x} = ⋂ g : G, {x : X | g • x = x} := by
      ext x; simp
    rw [this]
    exact isClosed_iInter fun g => isClosed_eq (continuous_const_smul g) continuous_id
  exact ⟨hc, fun _ => hc.isCompact⟩
