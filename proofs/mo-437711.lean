import OMAStatements.S_mo_437711
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_437711.main := by
  intro n X E _ _ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rfl
  · intro σ τ x
    funext i
    simp [OMA.S_mo_437711.permAction, mul_inv_rev]
  · intro σ
    exact continuous_pi fun i => continuous_apply _
  · intro hfree σ p hp
    exact hfree σ p.2 (congrArg Prod.snd hp)
  · intro hc σ
    exact Continuous.prodMk (continuous_pi fun i => (continuous_apply _).comp continuous_fst)
      ((hc σ).comp continuous_snd)
