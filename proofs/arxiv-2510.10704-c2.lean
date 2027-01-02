import OMAStatements.S_arxiv_2510_10704_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2510_10704_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_10704_c2.main := by
  intro I X inst dec w a b c u v sep div tr
  have isol : ∀ f, weak w f → ∀ i, f i = 0 := by
    intro f hf i
    obtain ⟨x, hx⟩ := sep i
    have h := hf x
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at h
    · simpa [hx] using h
    · intro j _ hji
      simp [hx, hji]
  have faces : ∀ i, a i = b i ∧ (u i = v i ∨ a i = c i) := by
    intro i
    have e : b i = a i := sub_eq_zero.mp (isol _ div i)
    have h := isol _ tr i
    unfold jump at h
    rw [e, ← mul_sub] at h
    refine ⟨e.symm, ?_⟩
    rcases mul_eq_zero.mp h with eq | eq
    · exact Or.inr (sub_eq_zero.mp eq)
    · exact Or.inl (sub_eq_zero.mp eq).symm
  refine ⟨faces, ?_⟩
  intro β x
  apply Finset.sum_eq_zero
  intro i _
  obtain ⟨e, e'⟩ := faces i
  rcases e' with h | h <;> simp [jump, ← e, h]
