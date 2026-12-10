import OMAStatements.S_mo_278779
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_278779.main := by
  refine ⟨fun E _ _ x y a h => h a, ?_⟩
  intro a ha
  refine ⟨((1 : ℝ), (2 : ℝ)), (1 / a, (0 : ℝ)), ?_, ?_⟩
  · have h1 : a * (1 / a) = 1 := by field_simp
    simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, h1, mul_zero]
    norm_num
  · intro h
    have h2 := h (3 * a)
    have h1 : 3 * a * (1 / a) = 3 := by field_simp
    simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, h1, mul_zero] at h2
    norm_num at h2

