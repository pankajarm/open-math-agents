import OMAStatements.S_mo_384363
import Mathlib
-- Credit: @pankajarm

theorem OMA.eh_helper384363 {M : Type*} (m₁ m₂ : M → M → M) (e₁ e₂ : M)
    (h₁ : ∀ x, m₁ e₁ x = x ∧ m₁ x e₁ = x) (h₂ : ∀ x, m₂ e₂ x = x ∧ m₂ x e₂ = x)
    (hi : ∀ a b c d, m₁ (m₂ a b) (m₂ c d) = m₂ (m₁ a c) (m₁ b d)) :
    e₁ = e₂ ∧ m₁ = m₂ ∧ (∀ a b, m₁ a b = m₁ b a) ∧
      (∀ a b c, m₁ (m₁ a b) c = m₁ a (m₁ b c)) := by
  have he : e₁ = e₂ := by
    have := hi e₂ e₁ e₁ e₂
    simp only [fun x => (h₁ x).1, fun x => (h₁ x).2, fun x => (h₂ x).1,
      fun x => (h₂ x).2] at this
    exact this
  subst he
  have hm : m₁ = m₂ := by
    funext a b
    have := hi a e₁ e₁ b
    simp only [fun x => (h₁ x).1, fun x => (h₁ x).2, fun x => (h₂ x).1,
      fun x => (h₂ x).2] at this
    exact this
  subst hm
  refine ⟨rfl, rfl, fun a b => ?_, fun a b c => ?_⟩
  · have := hi e₁ a b e₁
    simp only [fun x => (h₁ x).1, fun x => (h₁ x).2] at this
    exact this
  · have := hi a b e₁ c
    simp only [fun x => (h₁ x).1, fun x => (h₁ x).2] at this
    exact this

theorem OMA.solution : type_of% @OMA.S_mo_384363.main :=
  fun _ m₁ m₂ e₁ e₂ h₁ h₂ hi => OMA.eh_helper384363 m₁ m₂ e₁ e₂ h₁ h₂ hi
