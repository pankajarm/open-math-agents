import OMAStatements.S_mo_350517
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_350517.main := by
  intro ΩX Ω0 _ _ dX del delBar Fp iStar rStar hdd hi hr hs k ω η₁ σ hη₁ hF hσ
  have key : del (k + 1) (del k σ - iStar (k + 1) η₁) +
      delBar (k + 1) (del k σ - iStar (k + 1) η₁) = 0 := by
    have h1 := hi (k + 1) η₁
    rw [hη₁] at h1
    rw [map_sub, map_sub, hdd, hσ, ← h1]
    abel
  have hd : dX (k + 1) (η₁ + rStar (k + 1) (del k σ - iStar (k + 1) η₁)) = ω := by
    rw [map_add, hr, key, map_zero, add_zero, hη₁]
  have hi' : iStar (k + 1) (η₁ + rStar (k + 1) (del k σ - iStar (k + 1) η₁)) = del k σ := by
    rw [map_add, hs]
    abel
  generalize η₁ + rStar (k + 1) (del k σ - iStar (k + 1) η₁) = η at hd hi'
  refine ⟨η, hd, hi' ▸ hF, hi', ?_⟩
  intro η'
  rw [map_sub, map_sub, hd, hi', sub_eq_zero]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (Fp (k + 1)).sub_mem h2 hF⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have := (Fp (k + 1)).add_mem h2 hF
    simpa using this
