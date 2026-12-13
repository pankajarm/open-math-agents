import OMAStatements.S_mo_44152
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_44152

theorem OMA.dc_term {K : Type} [Field K] [CharZero K] (q q' : K) (hq : q ≠ 0) (m : ℕ) :
    derivCoeff q (m + 1) / ((m + 1).factorial : K) * (q' - q) ^ (m + 1) =
      -((1 - q' * q⁻¹) ^ (m + 1) / ((m + 1 : ℕ) : K)) := by
  simp only [derivCoeff]
  rw [Nat.factorial_succ]
  have h1 : (1 - q' * q⁻¹) = -((q' - q) * q⁻¹) := by field_simp; ring
  rw [h1, neg_pow ((q' - q) * q⁻¹), mul_pow (q' - q)]
  have hm : ((m + 1 : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hf : (m.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  push_cast at hm ⊢
  rw [pow_succ (-1 : K) m, inv_pow]
  field_simp

theorem OMA.solution : type_of% @OMA.S_mo_44152.main := by
  intro K _ _ q q' hq
  refine ⟨?_, ?_, ?_⟩
  · simp [derivCoeff]
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [derivCoeff]
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring
  · intro N
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by simp at hi; omega⟩
    exact OMA.dc_term q q' hq m
