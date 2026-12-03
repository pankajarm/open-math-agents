import OMAStatements.S_mo_151747
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_151747.main := by
  intro b x c h0 h1 h2 h3
  obtain ⟨d, rfl⟩ : ∃ d : ℂ, b = d + 3/2 := ⟨b - 3/2, by ring⟩
  have hc : c = d := by simp only [c]; ring
  rw [hc] at h0 h1 h2 h3 ⊢
  simp only [OMA.S_mo_151747.trunc, OMA.S_mo_151747.rising, Finset.sum_range_succ, Finset.prod_range_succ,
    Finset.sum_range_zero, Finset.prod_range_zero, Nat.factorial]
  push_cast
  have e1 : d + 1 + 1 ≠ 0 := by rw [add_assoc]; norm_num; exact h2
  field_simp
  ring
