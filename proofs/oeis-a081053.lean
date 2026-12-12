import OMAStatements.S_oeis_a081053
import Mathlib
-- Credit: @pankajarm

def primesL : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107]

lemma prime_iff_mem (q : ℕ) (hq : q ≤ 108) : q.Prime ↔ q ∈ primesL := by
  interval_cases q <;> simp [primesL] <;> norm_num

lemma good_iff (k : ℕ) (hk : k ≤ 108) :
    OMA.S_oeis_a081053.Good k ↔ ∃ p ∈ [2,3,5,7], ∃ q ∈ primesL, k = p ^ 2 + q := by
  constructor
  · rintro ⟨p, q, hp, hq, rfl⟩
    have h1 : p ≤ 10 := by nlinarith [hq.two_le]
    have h2 : q ≤ 108 := by nlinarith
    refine ⟨p, ?_, q, (prime_iff_mem q h2).1 hq, rfl⟩
    interval_cases p <;> simp_all <;> norm_num at hp
  · rintro ⟨p, hp, q, hq, rfl⟩
    have h2 : q ≤ 108 := by nlinarith
    refine ⟨p, q, ?_, (prime_iff_mem q h2).2 hq, rfl⟩
    simp at hp; rcases hp with rfl | rfl | rfl | rfl <;> norm_num

set_option maxRecDepth 100000 in
theorem a081053_aux : ∀ k ∈ Finset.Icc 1 108, (OMA.S_oeis_a081053.Good k ↔ k ∈ OMA.S_oeis_a081053.terms) := by
  intro k hk
  rw [Finset.mem_Icc] at hk
  rw [good_iff k hk.2]
  obtain ⟨h1, h2⟩ := hk
  interval_cases k <;> decide

theorem OMA.solution : type_of% @OMA.S_oeis_a081053.main := a081053_aux
