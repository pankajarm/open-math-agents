import OMAStatements.S_mo_376700
import Mathlib
-- Credit: @pankajarm
open OMA.S_mo_376700

theorem stalk_nontrivial_iff' (r s : ℕ) (j : ℤ) : Nontrivial (stalk r s j) ↔
    ∃ i : ℕ, i ≤ r ∧ j = 2*(i : ℤ) - ((r : ℤ)+s+1) := by
  constructor
  · intro hnt
    rcases isEmpty_or_nonempty {i : Fin (r+1) // 2*(i.val : ℤ) = (r : ℤ) + s + 1 + j} with he | ⟨⟨i, hi⟩⟩
    · exfalso
      obtain ⟨x, y, hxy⟩ := hnt
      exact hxy (funext fun a => (he.false a).elim)
    · exact ⟨i.val, by omega, by omega⟩
  · rintro ⟨i, hi, hj⟩
    have : Nonempty {i : Fin (r+1) // 2*(i.val : ℤ) = (r : ℤ) + s + 1 + j} :=
      ⟨⟨⟨i, by omega⟩, by simp; omega⟩⟩
    exact Function.nontrivial

theorem costalk_nontrivial_iff' (r s : ℕ) (j : ℤ) : Nontrivial (costalk r s j) ↔
    ∃ i : ℕ, i ≤ r ∧ j = (r : ℤ)+s+1 - 2*(i : ℤ) := by
  rw [costalk, Module.nontrivial_dual_iff, stalk_nontrivial_iff']
  constructor
  · rintro ⟨i, hi, hj⟩; exact ⟨i, hi, by omega⟩
  · rintro ⟨i, hi, hj⟩; exact ⟨i, hi, by omega⟩

theorem OMA.solution : type_of% @OMA.S_mo_376700.main := by
  intro r s hr hrs
  refine ⟨?_, ?_, by omega, stalk_nontrivial_iff' r s, costalk_nontrivial_iff' r s, ?_⟩
  · ext L
    simp [fibre]
  · rintro A hA ⟨L, hL⟩
    refine ⟨L, hL, ?_⟩
    have key : ∀ M ∈ fibre A, M = L := by
      obtain ⟨i, hi⟩ : ∃ i, A i ≠ 0 := by
        by_contra h; push Not at h; exact hA (funext h)
      have h1 : ∀ M ∈ fibre A, M = Submodule.span ℂ {A i} := by
        rintro M ⟨⟨v, hv, rfl⟩, hM⟩
        have := hM i
        rw [Submodule.mem_span_singleton] at this
        obtain ⟨c, hc⟩ := this
        have hc0 : c ≠ 0 := by rintro rfl; simp at hc; exact hi hc.symm
        rw [← hc, Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc0)]
      intro M hM; rw [h1 M hM, h1 L hL]
    intro M hM; exact key M hM
  · intro k
    have h0 := (stalk_nontrivial_iff' r s (2*(0:ℕ) - ((r:ℤ)+s+1))).2 ⟨0, by omega, rfl⟩
    have h1 := (stalk_nontrivial_iff' r s (2*(1:ℕ) - ((r:ℤ)+s+1))).2 ⟨1, hr, rfl⟩
    have c0 := (costalk_nontrivial_iff' r s ((r:ℤ)+s+1 - 2*(0:ℕ))).2 ⟨0, by omega, rfl⟩
    have c1 := (costalk_nontrivial_iff' r s ((r:ℤ)+s+1 - 2*(1:ℕ))).2 ⟨1, hr, rfl⟩
    refine ⟨?_, ?_⟩
    · by_cases hk : k = 2*(0:ℕ) - ((r:ℤ)+s+1)
      · exact ⟨_, by push_cast at hk ⊢; omega, h1⟩
      · exact ⟨_, Ne.symm hk, h0⟩
    · by_cases hk : k = (r:ℤ)+s+1 - 2*(0:ℕ)
      · exact ⟨_, by push_cast at hk ⊢; omega, c1⟩
      · exact ⟨_, Ne.symm hk, c0⟩
