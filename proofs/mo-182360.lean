import OMAStatements.S_mo_182360
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_182360.main := by
  intro a b c d k hk h
  refine ⟨by ring, ?_, fun t => ⟨?_, ?_⟩⟩
  · by_contra hc
    push Not at hc
    have hb : b = 0 := by linarith [hc.1]
    have hd : d = 0 := by
      have := hc.2.2.1
      rcases mul_eq_zero.mp this with h1 | h1
      · linarith
      · exact h1
    have hc' : c = 0 := by
      rcases mul_eq_zero.mp hc.2.2.2 with h1 | h1
      · linarith
      · exact h1
    rw [hb, hd, hc', hc.2.1] at h
    norm_num at h
  · nlinarith [Real.sin_sq_add_cos_sq t]
  · nlinarith [Real.sin_sq_add_cos_sq (k*t)]
