import OMAStatements.S_mo_348073
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_348073.main := by
  intro B _ ⟨f, hf, h⟩
  obtain ⟨c, hc⟩ := h !![1, 1; 0, 1] (by simp [Matrix.det_fin_two])
  have h1 := hc ![1, 0] (by
    intro h0
    have := congrFun h0 0
    simp at this)
  have h2 := hc ![0, 1] (by
    intro h0
    have := congrFun h0 1
    simp at this)
  have e1 : (Matrix.mulVec !![(1:ℝ), 1; 0, 1] ![1, 0]) = ![1, 0] := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have e2 : (Matrix.mulVec !![(1:ℝ), 1; 0, 1] ![0, 1]) = ![1, 1] := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [e1] at h1
  have hc0 : c = 0 := by
    have := h1
    exact (add_eq_left.mp this.symm)
  rw [e2, hc0, add_zero] at h2
  have := congrFun (hf h2) 0
  simp at this
