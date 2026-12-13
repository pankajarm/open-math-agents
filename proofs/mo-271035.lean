import OMAStatements.S_mo_271035
import Mathlib

-- Credit: @pankajarm

theorem OMA.sr_part1 (A : Type) [AddCommGroup A] (L : A) :
    (∀ n : ℕ, 0 < n → n • L ≠ 0) ↔
      (∀ (B : Type) [AddCommGroup B] (d : ℕ), 0 < d →
        ∀ (φ : A →+ B), (∀ x : A, φ x = 0 → d • x = 0) →
          φ L ≠ 0 ∧ φ (-L) ≠ 0) := by
  constructor
  · intro h B _ d hd φ hφ
    refine ⟨fun h0 => h d hd (hφ L h0), fun h0 => h d hd ?_⟩
    have := hφ (-L) h0
    rw [smul_neg, neg_eq_zero] at this
    exact this
  · intro h n hn hL
    have := (h A n hn (nsmulAddMonoidHom n) (fun x hx => by simpa using hx)).1
    exact this (by simpa using hL)

theorem OMA.sr_part2 (V₁ : Type) [AddCommGroup V₁]
      (V₂ : Type) [AddCommGroup V₂]
      (V₃ : Type) [AddCommGroup V₃]
      (f : V₁ →+ V₂) (g : V₂ →+ V₃)
      (hf : Function.Injective f)
      (hex : ∀ x : V₂, g x = 0 → ∃ y : V₁, f y = x) :
      ((Subsingleton V₁ ∧ Subsingleton V₃ → Subsingleton V₂) ∧
       (Subsingleton V₂ → Subsingleton V₁)) := by
  refine ⟨fun ⟨h1, h3⟩ => ⟨fun x y => ?_⟩, fun h2 => ⟨fun x y => hf (Subsingleton.elim _ _)⟩⟩
  have hz : ∀ z : V₂, z = 0 := by
    intro z
    obtain ⟨w, hw⟩ := hex z (Subsingleton.elim _ _)
    rw [← hw, Subsingleton.elim w 0, map_zero]
  rw [hz x, hz y]

theorem OMA.solution : type_of% @OMA.S_mo_271035.main :=
  ⟨fun A _ L => OMA.sr_part1 A L, fun V₁ _ V₂ _ V₃ _ f g hf hex => OMA.sr_part2 V₁ V₂ V₃ f g hf hex⟩
