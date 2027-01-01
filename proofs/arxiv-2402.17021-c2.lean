import OMAStatements.S_arxiv_2402_17021_c2
import Mathlib

namespace W2402_17021

open OMA.S_arxiv_2402_17021_c2

/-- The defect from Liggett's condition, in closed form. -/
theorem defect (q u r : ℝ) (hq : 0 < q) (hr1 : q ^ r < 1) :
    1 - (alphaRate q u r + gammaRate q u r / q) =
      (q + q ^ u) * (1 - q ^ r / q) / ((1 - q ^ r) * (1 + q ^ u)) := by
  unfold alphaRate gammaRate
  have hX : 0 < 1 - q ^ r := by linarith
  have hY : 0 < 1 + q ^ u := by positivity
  rw [Real.rpow_add hq]
  field_simp
  ring

end W2402_17021

open OMA.S_arxiv_2402_17021_c2 W2402_17021 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2402_17021_c2.main := by
  intro q u r hq hq1 hr
  have hXlt : q ^ r < 1 := Real.rpow_lt_one hq.le hq1 hr
  have hX : 0 < 1 - q ^ r := by linarith
  have hY : 0 < 1 + q ^ u := by positivity
  have hD : 0 < (1 - q ^ r) * (1 + q ^ u) := mul_pos hX hY
  have hN : 0 < q + q ^ u := by positivity
  have hd := defect q u r hq hXlt
  -- comparison of `q ^ r` with `q = q ^ 1`
  have hlt : q ^ r < q ↔ 1 < r := by
    have := Real.rpow_lt_rpow_left_iff_of_base_lt_one (x := q) (y := r) (z := 1) hq hq1
    rw [Real.rpow_one] at this
    exact this
  have heq : q ^ r = q ↔ r = 1 := by
    constructor
    · intro h
      rcases lt_trichotomy r 1 with h1 | h1 | h1
      · have := Real.rpow_lt_rpow_of_exponent_gt hq hq1 h1
        rw [Real.rpow_one] at this; linarith
      · exact h1
      · have := hlt.mpr h1; linarith
    · intro h; rw [h, Real.rpow_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold alphaRate; exact div_pos (by linarith) hD
  · unfold gammaRate; exact div_pos (mul_pos (by positivity) (by linarith)) hD
  · constructor
    · intro h
      rw [h, sub_self] at hd
      have h0 : (q + q ^ u) * (1 - q ^ r / q) = 0 := by
        rcases div_eq_zero_iff.mp hd.symm with h' | h'
        · exact h'
        · exact absurd h' hD.ne'
      rcases mul_eq_zero.mp h0 with h' | h'
      · exact absurd h' hN.ne'
      · apply heq.mp
        have : q ^ r / q = 1 := by linarith
        field_simp at this
        exact this
    · intro h
      have h2 : q ^ r = q := heq.mpr h
      rw [h2, div_self hq.ne', sub_self, mul_zero, zero_div] at hd
      linarith
  · constructor
    · intro h
      have hpos : 0 < (q + q ^ u) * (1 - q ^ r / q) / ((1 - q ^ r) * (1 + q ^ u)) := by
        rw [← hd]; linarith
      have h3 : 0 < (q + q ^ u) * (1 - q ^ r / q) := by
        by_contra hc
        have hc := not_lt.mp hc
        have := div_nonpos_of_nonpos_of_nonneg hc hD.le
        linarith
      have h4 : 0 < 1 - q ^ r / q := by
        by_contra hc
        have hc := not_lt.mp hc
        have := mul_nonpos_of_nonneg_of_nonpos hN.le hc
        linarith
      apply hlt.mp
      have : q ^ r / q < 1 := by linarith
      rwa [div_lt_one hq] at this
    · intro h
      have h1 : q ^ r < q := hlt.mpr h
      have h2 : 0 < 1 - q ^ r / q := by
        have : q ^ r / q < 1 := by rwa [div_lt_one hq]
        linarith
      have : 0 < (q + q ^ u) * (1 - q ^ r / q) / ((1 - q ^ r) * (1 + q ^ u)) :=
        div_pos (mul_pos hN h2) hD
      linarith
