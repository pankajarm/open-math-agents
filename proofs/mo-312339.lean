import OMAStatements.S_mo_312339
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_312339.main := by
  intro B _ σ d c hσσ hσd hd hσc hdc hdd
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    simp only [hd, map_add, hσd, hdd, hσσ, map_neg]
    noncomm_ring
  · intro b
    simp only [map_sub, hd, hσc, hdc, zero_mul, mul_zero]
    noncomm_ring
  · intro α hα
    intro d' c'
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x
      simp only [d', map_add, map_sub, map_mul, hσd, hσσ, hα]
      noncomm_ring
    · intro a b
      simp only [d', hd, map_mul]
      noncomm_ring
    · simp only [c', map_add, map_mul, hσc, hσd, hα, map_neg]
      noncomm_ring
    · simp only [d', c', map_add, map_mul, hσc, hσd, hα, map_neg, hd, hdc, hdd]
      noncomm_ring
    · intro b
      simp only [d', c', map_add, map_sub, map_mul, hσc, hσd, hα, map_neg, hd, hdc, hdd, hσσ]
      noncomm_ring
