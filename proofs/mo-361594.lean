import OMAStatements.S_mo_361594
import Mathlib

-- Credit: @pankajarm

open OMA.S_mo_361594

theorem OMA.x202w5_memUp {n : ℕ} (A : Finset (Finset (Fin n))) (y : Finset (Fin n)) :
    y ∈ upClosure A ↔ ∃ x ∈ A, x ⊆ y := by
  simp [upClosure]

theorem OMA.x202w5_memMin {n : ℕ} (U : Finset (Finset (Fin n))) (x : Finset (Fin n)) :
    x ∈ minElts U ↔ x ∈ U ∧ ∀ y ∈ U, y ⊆ x → y = x := by
  simp [minElts]

theorem OMA.solution : type_of% @OMA.S_mo_361594.main := by
  intro n
  refine ⟨fun A => ⟨?_, ?_⟩, fun U => ⟨?_, ?_⟩⟩
  · intro x hx y hxy
    rw [OMA.x202w5_memUp] at hx ⊢
    obtain ⟨z, hz, hzx⟩ := hx
    exact ⟨z, hz, hzx.trans hxy⟩
  · ext x
    rw [OMA.x202w5_memMin, OMA.x202w5_memUp]
    constructor
    · rintro ⟨⟨z, hz, hzx⟩, hmin⟩
      have : z = x := hmin z ((OMA.x202w5_memUp _ _).mpr ⟨z, hz, le_refl z⟩) hzx
      exact this ▸ hz
    · intro hx
      refine ⟨⟨x, hx, le_refl x⟩, fun y hy hyx => ?_⟩
      rw [OMA.x202w5_memUp] at hy
      obtain ⟨z, hz, hzy⟩ := hy
      have : z = x := A.2 z hz x hx (hzy.trans hyx)
      subst this
      exact le_antisymm hyx hzy
  · intro x hx y hy hxy
    rw [OMA.x202w5_memMin] at hx hy
    exact hy.2 x hx.1 hxy
  · ext y
    rw [OMA.x202w5_memUp]
    constructor
    · rintro ⟨z, hz, hzy⟩
      exact U.2 z ((OMA.x202w5_memMin _ _).mp hz).1 y hzy
    · intro hy
      have hne : (U.1.filter (· ⊆ y)).Nonempty := ⟨y, by simp [hy]⟩
      obtain ⟨z, hz, hmin⟩ := Finset.exists_min_image _ Finset.card hne
      rw [Finset.mem_filter] at hz
      refine ⟨z, (OMA.x202w5_memMin _ _).mpr ⟨hz.1, fun w hw hwz => ?_⟩, hz.2⟩
      have := hmin w (by rw [Finset.mem_filter]; exact ⟨hw, hwz.trans hz.2⟩)
      exact Finset.eq_of_subset_of_card_le hwz this
