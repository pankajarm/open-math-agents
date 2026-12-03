import OMAStatements.S_mo_203469
import Mathlib

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_203469.main := by
  intro C _ A B D f g _ _ _ hg _ _
  by_contra hcon
  push Not at hcon
  apply hg
  constructor
  intro T x y hxy
  obtain ⟨P₁, e₁, a₁, he₁, h₁⟩ := hcon T x
  obtain ⟨P₂, e₂, a₂, he₂, h₂⟩ := hcon P₁ (e₁ ≫ y)
  have hE : Epi (e₂ ≫ e₁) := @epi_comp _ _ _ _ _ _ he₂ _ he₁
  have key : (e₂ ≫ a₁) ≫ (f ≫ g) = a₂ ≫ (f ≫ g) := by
    calc (e₂ ≫ a₁) ≫ (f ≫ g) = e₂ ≫ (a₁ ≫ f) ≫ g := by simp only [Category.assoc]
      _ = e₂ ≫ (e₁ ≫ x) ≫ g := by rw [h₁]
      _ = e₂ ≫ e₁ ≫ (x ≫ g) := by simp only [Category.assoc]
      _ = e₂ ≫ e₁ ≫ (y ≫ g) := by rw [hxy]
      _ = (e₂ ≫ e₁ ≫ y) ≫ g := by simp only [Category.assoc]
      _ = (a₂ ≫ f) ≫ g := by rw [h₂]
      _ = a₂ ≫ (f ≫ g) := by simp only [Category.assoc]
  have k2 : e₂ ≫ a₁ = a₂ := (cancel_mono _).1 key
  apply (cancel_epi (e₂ ≫ e₁)).1
  calc (e₂ ≫ e₁) ≫ x = e₂ ≫ (e₁ ≫ x) := Category.assoc _ _ _
    _ = e₂ ≫ (a₁ ≫ f) := by rw [h₁]
    _ = (e₂ ≫ a₁) ≫ f := (Category.assoc _ _ _).symm
    _ = a₂ ≫ f := by rw [k2]
    _ = e₂ ≫ e₁ ≫ y := h₂.symm
    _ = (e₂ ≫ e₁) ≫ y := (Category.assoc _ _ _).symm
