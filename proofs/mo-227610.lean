import OMAStatements.S_mo_227610
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_227610.main := by
  intro n
  refine ⟨⟨fun f => ⟨1, fun x => rfl⟩, ?_, ?_⟩, ?_⟩
  · rintro f g ⟨π, h⟩
    refine ⟨π⁻¹, fun x => ?_⟩
    rw [h (x ∘ ⇑π⁻¹)]
    congr 1
    funext i
    simp
  · rintro f g k ⟨π, h⟩ ⟨σ, h'⟩
    refine ⟨π * σ, fun x => ?_⟩
    rw [h, h']
    rfl
  · rintro f g ⟨π, h⟩
    refine Finset.card_bij (fun x _ => x ∘ ⇑π) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [← h]; exact hx
    · intro a _ b _ hab
      funext i
      have := congrFun hab (π⁻¹ i)
      simpa using this
    · intro y hy
      refine ⟨y ∘ ⇑π⁻¹, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        rw [h]
        have : (y ∘ ⇑π⁻¹) ∘ ⇑π = y := by funext i; simp
        rw [this]; exact hy
      · funext i; simp
