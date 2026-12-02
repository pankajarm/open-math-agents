import OMAStatements.S_mo_185646
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_185646.main := by
  intro K _ d n f s t
  constructor
  · rintro ⟨hst, hf⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hst
    refine ⟨Pi.single i (s i - t i)⁻¹, hf, ?_⟩
    rw [Finset.sum_eq_single i]
    · simp only [Pi.single_eq_same]
      exact inv_mul_cancel₀ (sub_ne_zero.mpr hi)
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · intro h; exact absurd (Finset.mem_univ i) h
  · rintro ⟨u, hf, hu⟩
    refine ⟨?_, hf⟩
    rintro rfl
    simp at hu
