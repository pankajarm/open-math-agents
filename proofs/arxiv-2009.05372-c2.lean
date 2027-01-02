import OMAStatements.S_arxiv_2009_05372_c2
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

open OMA.S_arxiv_2009_05372_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_05372_c2.main := by
  intro k m μ s f t hk hm hμ hs root hf ht
  have mf : 0 < f := pos_of_mul_pos_right (by rw [hf]; linarith : 0 < m*f) hm.le
  have branch : ∀ p : ℝ, 0 < p →
      (p ≤ s ↔ Q k m μ p ≤ 0) ∧ (s ≤ p ↔ 0 ≤ Q k m μ p) := by
    intro p hp
    have hp' : 0 < (m+μ-1)*s*p + 2*(1-k) :=
      add_pos (mul_pos (mul_pos (by linarith) hs) hp) (by linarith)
    have fac : s*Q k m μ p = (p-s)*((m+μ-1)*s*p + 2*(1-k)) := by
      unfold Q at *
      linear_combination p*root
    constructor
    · symm
      rw [← mul_le_mul_iff_right₀ hs, fac, mul_zero, ← zero_mul ((m+μ-1)*s*p + 2*(1-k)),
        mul_le_mul_iff_left₀ hp', sub_nonpos]
    · symm
      rw [← mul_le_mul_iff_right₀ hs, fac, mul_zero, ← zero_mul ((m+μ-1)*s*p + 2*(1-k)),
        mul_le_mul_iff_left₀ hp', sub_nonneg]
  have evalf : m^2*Q k m μ f = 2*(m+2)*(μ-t) := by
    unfold Q
    linear_combination ((m+μ-1)*(m*f+m+2)-(m+μ+1+2*k)*m)*hf + 2*ht
  have pm : 0 < m^2 := pow_pos hm _
  have pm' : 0 < 2*(m+2) := by linarith
  have le : s ≤ f ↔ t ≤ μ := by
    rw [(branch f mf).2, ← mul_le_mul_iff_right₀ pm, evalf, mul_zero,
      ← mul_zero (2*(m+2)), mul_le_mul_iff_right₀ pm', sub_nonneg]
  have ge : f ≤ s ↔ μ ≤ t := by
    rw [(branch f mf).1, ← mul_le_mul_iff_right₀ pm, evalf, mul_zero,
      ← mul_zero (2*(m+2)), mul_le_mul_iff_right₀ pm', sub_nonpos]
  refine ⟨le, ge, ?_, ?_⟩
  · rw [le_antisymm_iff, le, ge, and_comm, ← le_antisymm_iff]
  · intro p h
    rw [le_max_iff, (branch p (by linarith)).1, ← hf, mul_le_mul_iff_right₀ hm]
