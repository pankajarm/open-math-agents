import OMAStatements.S_mo_353748
import Mathlib.Tactic

theorem OMA.solution : type_of% @OMA.S_mo_353748.main := by
  refine ⟨?_, by decide, by decide, ?_, ?_⟩
  · intro x y
    constructor
    · intro h
      refine ⟨(x - y) / 2, y, ?_⟩
      simp only [OMA.S_mo_353748.angles, Prod.mk.injEq, and_true]
      omega
    · rintro ⟨a, b, h⟩
      simp only [OMA.S_mo_353748.angles, Prod.mk.injEq] at h
      omega
  · intro x y
    refine ⟨y + 2*x, -x, ?_, ?_⟩
    · simp only [Prod.mk.injEq]
      constructor <;> ring
    · intro i j h
      simp only [Prod.mk.injEq] at h ⊢
      omega
  · intro A B U V ra rb sa sb ca cb h1 h2 h3 h4 h
    have ha : ∀ a, ra a = false := fun a => by
      have := h1 a
      rw [h3] at this
      cases hr : ra a
      · rfl
      · rw [hr] at this
        exact absurd this (by decide)
    have hb : ∀ b, rb b = false := fun b => by
      have := h2 b
      rw [h4] at this
      cases hr : rb b
      · rfl
      · rw [hr] at this
        exact absurd this (by decide)
    obtain ⟨a, b, hab⟩ := h true
    simp [ha, hb] at hab
