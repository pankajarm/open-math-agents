import OMAStatements.S_mo_319896
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_319896.main := by
  intro X op hsd n
  refine ⟨?_, ?_⟩
  · intro i h x
    funext k
    obtain ⟨k, hk⟩ := k
    simp only [OMA.S_mo_319896.s]
    have b1 : i ≠ i + 1 + 1 := by omega
    have b2 : i + 1 + 1 ≠ i := by omega
    have b3 : i ≠ i + 1 := by omega
    have b4 : i + 1 ≠ i := by omega
    have b5 : i + 1 + 1 ≠ i + 1 := by omega
    by_cases h0 : k = i
    · subst h0
      simp only [b1, b2, b3, b4, b5, if_true, if_false]
      exact (hsd _ _ _).symm
    by_cases h1 : k = i + 1
    · subst h1
      simp [b1, b2, b3, b4]
    by_cases h2 : k = i + 2
    · subst h2
      simp [b1, b2, b3, b4]
    · simp [h0, h1, h2]
  · intro i j hi hj x hij
    funext k
    obtain ⟨k, hk⟩ := k
    simp only [OMA.S_mo_319896.s]
    by_cases h0 : k = i
    · subst h0
      have a1 : k ≠ j := by omega
      have a2 : k ≠ j + 1 := by omega
      have a3 : k + 1 ≠ j := by omega
      simp [a1, a2, a3]
    by_cases h1 : k = i + 1
    · subst h1
      have a2 : i ≠ j := by omega
      have a3 : i ≠ j + 1 := by omega
      simp [a2, a3, a2.symm]
      omega
    by_cases h2 : k = j
    · subst h2
      have a5 : k + 1 ≠ i := by omega
      simp [h0, h1, a5]
    by_cases h3 : k = j + 1
    · subst h3
      have a2 : i ≠ j := by omega
      have a6 : j ≠ i + 1 := by omega
      simp [h0, h1, a2.symm, a6]
    · simp [h0, h1, h2, h3]
