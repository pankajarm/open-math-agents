import OMAStatements.S_mo_495984
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_495984

theorem x202w7_refl (A : Set (ℕ → ℕ)) : wadgeLE A A := ⟨id, continuous_id, rfl⟩

theorem x202w7_trans {A B C : Set (ℕ → ℕ)} (h1 : wadgeLE A B) (h2 : wadgeLE B C) :
    wadgeLE A C := by
  obtain ⟨f, hf, rfl⟩ := h1
  obtain ⟨g, hg, rfl⟩ := h2
  exact ⟨g ∘ f, hg.comp hf, rfl⟩

theorem x202w7_compl (A B : Set (ℕ → ℕ)) : wadgeLE A B ↔ wadgeLE Aᶜ Bᶜ := by
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f, hf, rfl⟩
  · rintro ⟨f, hf, h⟩
    refine ⟨f, hf, ?_⟩
    rw [← compl_compl A, h, Set.preimage_compl, compl_compl]

theorem OMA.solution : type_of% @OMA.S_mo_495984.main := by
  refine ⟨x202w7_compl, ?_⟩
  refine ⟨Quot.lift₂ wadgeLE ?_ ?_, ?_, ?_, ?_, ?_⟩
  · intro a b₁ b₂ h
    exact propext ⟨fun h' => x202w7_trans h' h.1, fun h' => x202w7_trans h' h.2⟩
  · intro a₁ a₂ b h
    exact propext ⟨fun h' => x202w7_trans h.2 h', fun h' => x202w7_trans h.1 h'⟩
  · intro A B; exact Iff.rfl
  · intro x
    induction x using Quot.ind with
    | mk A => exact x202w7_refl A
  · intro x y z
    induction x using Quot.ind with
    | mk A =>
    induction y using Quot.ind with
    | mk B =>
    induction z using Quot.ind with
    | mk C => exact x202w7_trans
  · intro x y
    induction x using Quot.ind with
    | mk A =>
    induction y using Quot.ind with
    | mk B => exact fun h1 h2 => Quot.sound ⟨h1, h2⟩
