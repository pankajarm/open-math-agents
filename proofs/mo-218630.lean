import OMAStatements.S_mo_218630
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_218630 in
theorem OMA.solution : type_of% @OMA.S_mo_218630.main := by
  intro M k
  have inj : ∀ (x : Conf M k) (σ τ : Equiv.Perm (Fin k)), permAct σ x = permAct τ x → σ = τ := by
    intro x σ τ h
    have h' : σ⁻¹ = τ⁻¹ := by
      ext i
      have := congrArg (fun y : Conf M k => y.1 i) h
      simp only [permAct] at this
      exact congrArg Fin.val (x.2 this)
    simpa using congrArg (fun p : Equiv.Perm (Fin k) => p⁻¹) h'
  refine ⟨fun x => ?_, fun σ τ x => ?_, fun σ x h => ?_, fun x => ?_⟩
  · apply Subtype.ext; funext i; simp [permAct]
  · apply Subtype.ext; funext i; simp [permAct, mul_inv_rev]
  · have h1 : permAct 1 x = x := by apply Subtype.ext; funext i; simp [permAct]
    exact inj x σ 1 (h.trans h1.symm)
  · rw [Nat.card_range_of_injective (fun σ τ h => inj x σ τ h), Nat.card_eq_fintype_card,
      Fintype.card_perm, Fintype.card_fin]
