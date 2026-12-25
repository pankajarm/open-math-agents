import OMAStatements.S_mo_166016
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_166016.main := by
  intro G V _ _ X hX S hS v
  constructor
  · intro h
    exact ⟨fun u => ⟨1, by rw [one_smul]; exact h.preconnected v u⟩, fun s _ => h.preconnected _ _⟩
  · rintro ⟨h1, h2⟩
    have mv : ∀ (g : G) (a b : V), X.Reachable a b → X.Reachable (g • a) (g • b) := by
      intro g a b h
      exact h.map (⟨fun x => g • x, fun hab => hX g _ _ hab⟩ : X →g X)
    have all : ∀ g : G, X.Reachable v (g • v) := by
      intro g
      have hg : g ∈ Subgroup.closure S := by rw [hS]; trivial
      induction hg using Subgroup.closure_induction with
      | mem x hx => exact h2 x hx
      | one => rw [one_smul]
      | mul x y _ _ hx hy =>
        rw [mul_smul]
        exact hx.trans (mv x _ _ hy)
      | inv x _ hx =>
        have := mv x⁻¹ _ _ hx
        rw [inv_smul_smul] at this
        exact this.symm
    have : Nonempty V := ⟨v⟩
    refine ⟨fun a b => ?_⟩
    have key : ∀ u, X.Reachable v u := by
      intro u
      obtain ⟨g, hg⟩ := h1 u
      have := mv g⁻¹ _ _ hg
      rw [inv_smul_smul] at this
      exact (all g⁻¹).trans this
    exact (key a).symm.trans (key b)
