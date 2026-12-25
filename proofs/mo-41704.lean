import OMAStatements.S_mo_41704
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_41704.main := by
  intro a b s t ha hb c
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  refine ⟨?_, ?_, ?_⟩
  · intro m n
    simp only [c]
    push_cast
    ring
  · intro h
    have h1 := congrFun h 1
    simp only [c, Int.cast_one, one_mul] at h1
    refine ⟨b / a, div_pos hb ha, ?_, ?_⟩
    · field_simp
    · push_cast
      rw [Real.log_div hb'.ne' ha'.ne']
      linarith
  · rintro ⟨q, hq, rfl, rfl⟩
    have hq' : (0:ℝ) < q := by exact_mod_cast hq
    funext n
    simp only [c]
    push_cast
    rw [Real.log_mul hq'.ne' ha'.ne']
    ring
