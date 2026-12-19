import OMAStatements.S_mo_514801
import Mathlib
-- Credit: @pankajarm

namespace OMA.X266w1

open OMA.S_mo_514801

theorem bdry (F : V → V → Prop) : ∀ p, ray F p → (-1 : Int) + boundary F p = 0 := by
  intro p hp
  unfold boundary
  split_ifs <;> simp_all

theorem inside_ed (p : V) : inside e d p ↔ p.2 ≤ p.1 := by
  constructor
  · rintro ⟨i, j, h1, h2⟩
    simp [e, d] at h1 h2
    omega
  · intro h
    exact ⟨p.1 - p.2, p.2, by simp [e, d]; omega, by simp [e, d]⟩

theorem inside_df (p : V) : inside d f p ↔ p.1 ≤ p.2 := by
  constructor
  · rintro ⟨i, j, h1, h2⟩
    simp [f, d] at h1 h2
    omega
  · intro h
    exact ⟨p.1, p.2 - p.1, by simp [f, d], by simp [f, d]; omega⟩

theorem inside_ef (p : V) : inside e f p :=
  ⟨p.1, p.2, by simp [e, f], by simp [e, f]⟩

theorem orig : model original := by
  refine ⟨?_, ?_, ?_, bdry _⟩
  · intro p
    exact ⟨e, f, ⟨rfl, rfl⟩, inside_ef p⟩
  · rintro a b ⟨rfl, rfl⟩
    rfl
  · refine ⟨fun p => p.1 + p.2, ?_⟩
    rintro a b ⟨rfl, rfl⟩
    refine ⟨1, 1, fun p => ⟨by simp only []; omega, ?_⟩⟩
    simp [inside_ef p]

theorem blow : model blowup := by
  refine ⟨?_, ?_, ?_, bdry _⟩
  · intro p
    by_cases h : p.2 ≤ p.1
    · exact ⟨e, d, Or.inl ⟨rfl, rfl⟩, (inside_ed p).2 h⟩
    · exact ⟨d, f, Or.inr ⟨rfl, rfl⟩, (inside_df p).2 (by omega)⟩
  · rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl
  · refine ⟨fun p => p.1 + p.2 + max p.1 p.2, ?_⟩
    rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine ⟨2, 1, fun p => ⟨by simp only []; omega, ?_⟩⟩
      rw [inside_ed]; dsimp only
      omega
    · refine ⟨1, 2, fun p => ⟨by simp only []; omega, ?_⟩⟩
      rw [inside_df]; dsimp only
      omega

end OMA.X266w1

open OMA.S_mo_514801 in
theorem OMA.solution : type_of% @OMA.S_mo_514801.main := by
  refine ⟨OMA.X266w1.orig, OMA.X266w1.blow, ?_, ?_, ?_⟩
  · intro p h1 h2
    rw [OMA.X266w1.inside_ed] at h1
    rw [OMA.X266w1.inside_df] at h2
    omega
  · exact ⟨f, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  · rintro ⟨q, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · simp [d, f] at h2
    · simp [d, e] at h1
