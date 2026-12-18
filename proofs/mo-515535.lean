import OMAStatements.S_mo_515535
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_515535 in
theorem OMA.helper_515535_part1 {X Y : Type} (a : X → X) (b : Y → Y) (f : Y → X)
    (_ha : Function.Involutive a) (hb : Function.Involutive b) (hf : ∀ y, f (b y) = a (f y)) :
    ((∀ y, a (f y) = f y → b y = y) ↔
        ∀ {Z : Type} (d : Z → Z) (g : Z → X), Function.Involutive d →
          (∀ z, g (d z) = a (g z)) → covers a b d f g ∧ separates b d f g) := by
  constructor
  · intro H Z d g hd hg
    refine ⟨?_, ?_⟩
    · intro y z hs
      rcases hs with h | h
      · exact ⟨y, z, Or.inl rfl, Or.inl rfl, h.symm⟩
      · exact ⟨b y, z, Or.inr rfl, Or.inl rfl, by rw [hf, h]⟩
    · intro y z y' z' h1 h2 hy hz
      rcases hy with hy | hy <;> rcases hz with hz | hz <;> rw [hy, hz] at h2 ⊢
      · exact Or.inl ⟨rfl, rfl⟩
      · have h3 : a (f y) = f y := by rw [h1, ← hg, ← h2, h1]
        have := H y h3
        exact Or.inr ⟨this.symm, rfl⟩
      · have h3 : a (f y) = f y := by rw [← hf, h2, h1]
        have := H y h3
        exact Or.inl ⟨this, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
  · intro H y hy
    have hs := (H b f hb hf).2 y y y (b y) rfl (by rw [hf, hy]) (Or.inl rfl) (Or.inr rfl)
    rcases hs with ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · exact h.symm

open OMA.S_mo_515535 in
theorem OMA.helper_515535_restr (u v : ℂ →ₐ[ℝ] ℂ) : restrictReal u = restrictReal v := by
  apply AlgHom.ext
  intro r
  have h1 := u.commutes r
  have h2 := v.commutes r
  simp only [restrictReal, AlgHom.comp_apply, Algebra.ofId_apply]
  rw [h1, h2]

theorem OMA.solution : type_of% @OMA.S_mo_515535.main := by
  refine ⟨fun a b f ha hb hf => OMA.helper_515535_part1 a b f ha hb hf, ?_, ?_, ?_⟩
  · intro u
    apply AlgHom.ext
    intro x
    simp [OMA.S_mo_515535.bar]
  · intro u
    apply AlgHom.ext
    intro x
    simp [OMA.S_mo_515535.bar, OMA.S_mo_515535.restrictReal]
  · intro h
    have hs := h (AlgHom.id ℝ ℂ) (AlgHom.id ℝ ℂ) (AlgHom.id ℝ ℂ)
      (OMA.S_mo_515535.bar (AlgHom.id ℝ ℂ)) rfl (OMA.helper_515535_restr _ _)
      (Or.inl rfl) (Or.inr rfl)
    have hne : OMA.S_mo_515535.bar (AlgHom.id ℝ ℂ) ≠ AlgHom.id ℝ ℂ := by
      intro e
      have := congrArg (fun φ : ℂ →ₐ[ℝ] ℂ => φ Complex.I) e
      simp [OMA.S_mo_515535.bar, Complex.ext_iff] at this
      norm_num at this
    rcases hs with ⟨_, h2⟩ | ⟨h2, _⟩
    · exact hne h2
    · exact hne h2.symm
