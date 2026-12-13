import OMAStatements.S_mo_500399
import Mathlib

-- Credit: @pankajarm

open CategoryTheory CategoryTheory.Sigma OMA.S_mo_500399

theorem OMA.x202w5_eqToHom {I : Type} {D : I → Type} [∀ i, Category.{0} (D i)] (i : I)
    {a b : D i} (h : a = b) :
    eqToHom (congrArg (Sigma.mk i) h) = (SigmaHom.mk (eqToHom h) : (⟨i, a⟩ : Σ i, D i) ⟶ ⟨i, b⟩) := by
  subst h; rfl

theorem OMA.x202w5_comp {I : Type} {D : I → Type} [∀ i, Category.{0} (D i)] (i : I)
    {a b c : D i} (f : a ⟶ b) (g : b ⟶ c) :
    @CategoryStruct.comp (Σ i, D i) _ ⟨i, a⟩ ⟨i, b⟩ ⟨i, c⟩ (SigmaHom.mk f) (SigmaHom.mk g) =
      SigmaHom.mk (f ≫ g) := rfl

theorem OMA.solution : type_of% @OMA.S_mo_500399.main := by
  intro I D' D _ _ γ hγ x y g
  obtain ⟨i, x0⟩ := x
  obtain ⟨j, y0⟩ := y
  change SigmaHom (⟨i, (γ i).obj x0⟩ : Σ i, D i) ⟨j, y0⟩ at g
  cases g with
  | @mk _ _ y0 g0 =>
  obtain ⟨⟨⟨x', f⟩, hx'⟩, hlift, huniq⟩ := hγ i x0 y0 g0
  refine ⟨⟨⟨⟨i, x'⟩, SigmaHom.mk f⟩, congrArg (Sigma.mk i) hx'⟩, ?_, ?_⟩
  · show (SigmaHom.mk ((γ i).map f) : (⟨i, (γ i).obj x0⟩ : Σ i, D i) ⟶ ⟨i, (γ i).obj x'⟩) ≫
      eqToHom (congrArg (Sigma.mk i) hx') = SigmaHom.mk g0
    rw [OMA.x202w5_eqToHom i hx', OMA.x202w5_comp]
    exact congrArg SigmaHom.mk hlift
  · rintro ⟨⟨⟨k, x''⟩, f'⟩, h'⟩ hf'
    change SigmaHom (⟨i, x0⟩ : Σ i, D' i) ⟨k, x''⟩ at f'
    cases f' with
    | @mk _ _ x'' f0 =>
    have h0 : (γ i).obj x'' = y0 := eq_of_heq (Sigma.mk.inj h').2
    have hf0 : (γ i).map f0 ≫ eqToHom h0 = g0 := by
      have : (SigmaHom.mk ((γ i).map f0) : (⟨i, (γ i).obj x0⟩ : Σ i, D i) ⟶ ⟨i, (γ i).obj x''⟩) ≫
          eqToHom (congrArg (Sigma.mk i) h0) = SigmaHom.mk g0 := hf'
      rw [OMA.x202w5_eqToHom i h0, OMA.x202w5_comp] at this
      exact SigmaHom.mk.inj this
    have := huniq ⟨⟨x'', f0⟩, h0⟩ hf0
    have e1 := congrArg Subtype.val this
    obtain ⟨rfl, e2⟩ := Sigma.mk.inj e1
    cases e2
    rfl
