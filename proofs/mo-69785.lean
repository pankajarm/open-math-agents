import OMAStatements.S_mo_69785
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_69785.main := by
  intro Q d hQ hd
  have hp := Real.pi_pos
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    have hpos : 0 < Q * t / Real.pi := by positivity
    have h1 : HasDerivAt (fun s : ℝ => Q * s / Real.pi) (Q * 1 / Real.pi) t :=
      ((hasDerivAt_id' t).const_mul Q).div_const Real.pi
    have h2 := h1.sqrt hpos.ne'
    have hs : Real.sqrt (Q * t / Real.pi) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    refine h2.congr_deriv ?_
    generalize Real.sqrt (Q * t / Real.pi) = r at hs
    have hpi := hp.ne'
    field_simp
  · intro t ht
    rw [Real.sqrt_lt' hd, div_lt_iff₀ hp, lt_div_iff₀ hQ, mul_comm Q t, mul_comm (d ^ 2)]
  · have : Q * (Real.pi * d ^ 2 / Q) / Real.pi = d ^ 2 := by
      have hpi := hp.ne'
      have hq := hQ.ne'
      field_simp
    rw [this, Real.sqrt_sq hd.le]
