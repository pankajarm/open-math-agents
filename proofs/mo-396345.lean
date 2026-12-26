import OMAStatements.S_mo_396345
import Mathlib

open OMA.S_mo_396345

theorem OMA.solution : type_of% @OMA.S_mo_396345.main := by
  have half : ∀ (h : ℕ → ℕ → ℕ), (∀ p q : ℕ, h p q = h q p) → ∀ r : ℕ, betti h (2 * r + 1) = 2 * ∑ p ∈ Finset.range (r + 1), h p (2 * r + 1 - p) := by
    intro h hs r
    unfold betti
    rw [show Finset.range (2 * r + 1 + 1) = Finset.range ((r+1) + (r+1)) from congrArg _ (by omega), Finset.sum_range_add, two_mul (Finset.sum _ _)]
    congr 1
    rw [← Finset.sum_range_reflect (fun p => h p (2 * r + 1 - p)) (r+1)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.1 hi
    rw [hs]
    congr 1 <;> omega
  have ev : ∀ (h : ℕ → ℕ → ℕ), (∀ p q : ℕ, h p q = h q p) → ∀ r : ℕ, Even (betti h (2 * r + 1)) := by
    intro h hs r
    rw [half h hs r]
    exact even_two_mul _
  refine ⟨ev, half, ?_, ?_⟩
  · rintro b ⟨r, hr⟩ h hs rfl
    exact hr (ev h hs r)
  · rintro b hb h hs rfl
    have := ev h hs 0
    rw [show 2 * 0 + 1 = 1 by norm_num, hb] at this
    exact Nat.not_even_one this
