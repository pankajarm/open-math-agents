import OMAStatements.S_mo_307591
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_307591.main := by
  intro A B _ _ pull s h
  have hinj : Function.Injective pull := Function.LeftInverse.injective h
  refine ⟨hinj, ?_, ?_⟩
  · intro hg
    have hr : ∀ b, pull (s b) = b := by
      intro b
      obtain ⟨x, y, rfl⟩ := hg b
      rw [← map_sub, h]
    exact ⟨{ toFun := pull, invFun := s, left_inv := h, right_inv := hr, map_add' := map_add pull },
      fun _ => rfl, fun _ => rfl⟩
  · rintro ⟨e, he, _⟩ b
    refine ⟨e.symm b, 0, ?_⟩
    rw [map_zero, sub_zero, ← he, e.apply_symm_apply]
