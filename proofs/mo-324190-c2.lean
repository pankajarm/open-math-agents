import OMAStatements.S_mo_324190_c2
import Mathlib

open CategoryTheory Limits Pretriangulated OMA.S_mo_324190_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_324190_c2.main := by
  intro C _ _ _ _ _ _ J S F
  refine ⟨?_, ?_⟩
  · rintro K σ c ⟨hc⟩
    have h1 : Detected S c.pt F := fun t t' h =>
      Cofan.IsColimit.hom_ext hc _ _ fun k => h (σ k) (c.inj k)
    refine ⟨h1, fun E e t t' h => ?_⟩
    have h2 : e.r ≫ t = e.r ≫ t' := h1 _ _ fun j a => by
      rw [← Category.assoc, ← Category.assoc]
      exact h j (a ≫ e.r)
    rw [← Category.id_comp t, ← Category.id_comp t', ← e.retract, Category.assoc, Category.assoc, h2]
  · intro P W E i p δ hT hlift hW
    have hpd : p ≫ δ = 0 := comp_distTriang_mor_zero₂₃ _ hT
    have hdi : δ ≫ i⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hT
    have h1 : ∀ t : E ⟶ F,
        (∀ (j : J) (a : S j ⟶ E), a ≫ t = 0) ↔ ∃ g : P⟦(1 : ℤ)⟧ ⟶ F, t = δ ≫ g := by
      intro t
      constructor
      · intro h
        have h0 : p ≫ t = 0 := hW _ _ fun j a => by
          rw [← Category.assoc, h, comp_zero]
        exact Triangle.yoneda_exact₃ _ hT t h0
      · rintro ⟨g, rfl⟩ j a
        obtain ⟨b, rfl⟩ := hlift j a
        rw [Category.assoc, ← Category.assoc p, hpd, zero_comp, comp_zero]
    have h2 : Detected S E F ↔
        ∀ g : P⟦(1 : ℤ)⟧ ⟶ F, ∃ h : W⟦(1 : ℤ)⟧ ⟶ F, g = i⟦(1 : ℤ)⟧' ≫ h := by
      constructor
      · intro hE g
        have h0 : δ ≫ g = 0 := hE _ _ fun j a => by
          rw [(h1 (δ ≫ g)).mpr ⟨g, rfl⟩ j a, comp_zero]
        obtain ⟨h, hh⟩ : ∃ h : W⟦(1 : ℤ)⟧ ⟶ F, g = (-(i⟦(1 : ℤ)⟧')) ≫ h :=
          Triangle.yoneda_exact₃ _ (rot_of_distTriang _ hT) g h0
        refine ⟨-h, ?_⟩
        have e : i⟦(1 : ℤ)⟧' ≫ (-h) = (-(i⟦(1 : ℤ)⟧')) ≫ h := by
          rw [Preadditive.comp_neg, Preadditive.neg_comp]
        exact hh.trans e.symm
      · intro H t t' h
        obtain ⟨g, hg⟩ := (h1 (t - t')).mp fun j a => by rw [Preadditive.comp_sub, h, sub_self]
        obtain ⟨k, hk⟩ := H g
        rw [hk, ← Category.assoc, hdi, zero_comp] at hg
        exact sub_eq_zero.mp hg
    exact ⟨h1, h2, fun H => h2.mpr fun g => ⟨0, by rw [H g, comp_zero]⟩⟩
