import OMAStatements.S_arxiv_2304_04823_c2
import Mathlib

namespace WG00c

lemma tanh_hd (x : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have h : HasDerivAt (fun y => Real.sinh y / Real.cosh y) _ x :=
    (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hc
  have e : (fun y => Real.sinh y / Real.cosh y) = Real.tanh := by
    funext y; rw [Real.tanh_eq_sinh_div_cosh]
  rw [e] at h
  refine h.congr_deriv ?_
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp

lemma d1 : deriv Real.tanh = fun x => 1 - Real.tanh x ^ 2 := by
  funext x; exact (tanh_hd x).deriv

lemma d2 : deriv (deriv Real.tanh) = fun x => -2 * Real.tanh x * (1 - Real.tanh x ^ 2) := by
  rw [d1]; funext x
  have h : HasDerivAt (fun y => 1 - Real.tanh y ^ 2) _ x := ((tanh_hd x).pow 2).const_sub 1
  rw [h.deriv]; simp

lemma d3 : deriv (deriv (deriv Real.tanh)) =
    fun x => (6 * Real.tanh x ^ 2 - 2) * (1 - Real.tanh x ^ 2) := by
  rw [d2]; funext x
  have h : HasDerivAt (fun y => -2 * Real.tanh y * (1 - Real.tanh y ^ 2)) _ x :=
    ((tanh_hd x).const_mul (-2)).mul (((tanh_hd x).pow 2).const_sub 1)
  rw [h.deriv]; simp; ring

lemma g_sq_bound (ε k : ℝ) (hε : 0 < ε) (h2 : ε ^ 2 ≤ 1 / 2) :
    k ^ 2 * (4 + k ^ 2) ≤ (1 / ε ^ 2 * (1 + ε ^ 2 * k ^ 2)) ^ 2 := by
  have he : 0 < ε ^ 2 := by positivity
  have e : 1 / ε ^ 2 * (1 + ε ^ 2 * k ^ 2) = 1 / ε ^ 2 + k ^ 2 := by field_simp
  rw [e]
  have h4 : 2 ≤ 1 / ε ^ 2 := by rw [le_div_iff₀ he]; linarith
  nlinarith [sq_nonneg k, sq_nonneg (1 / ε ^ 2)]

end WG00c

open WG00c OMA.S_arxiv_2304_04823_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2304_04823_c2.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; rw [d2]; ring
  · intro x; rw [d2]; ring
  · intro x; rw [d3, d1]; ring
  · intro x
    rw [d1]
    have h1 : Real.tanh x ^ 2 < 1 := by
      have := Real.abs_tanh_lt_one x
      have h0 : |Real.tanh x| ^ 2 < 1 := by
        have ha : 0 ≤ |Real.tanh x| := abs_nonneg _
        nlinarith
      rwa [sq_abs] at h0
    simp only
    linarith
  · intro ε hε h2 k
    have hden : 0 < 1 + ε ^ 2 * k ^ 2 := by positivity
    have he : 0 < ε ^ 2 := by positivity
    unfold g
    rw [abs_div, abs_of_pos hden, div_le_iff₀ hden, abs_mul]
    have hs : |k| * |Real.sqrt (4 + k ^ 2)| = Real.sqrt (k ^ 2 * (4 + k ^ 2)) := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq_eq_abs]
    rw [hs]
    have hr : 0 ≤ 1 / ε ^ 2 * (1 + ε ^ 2 * k ^ 2) := by positivity
    calc Real.sqrt (k ^ 2 * (4 + k ^ 2)) ≤ Real.sqrt ((1 / ε ^ 2 * (1 + ε ^ 2 * k ^ 2)) ^ 2) :=
          Real.sqrt_le_sqrt (g_sq_bound ε k hε h2)
      _ = 1 / ε ^ 2 * (1 + ε ^ 2 * k ^ 2) := Real.sqrt_sq hr
  · intro ε hε h2
    have he : 0 < ε ^ 2 := by positivity
    set a : ℝ := 1 / ε ^ 2 with ha
    have ha0 : 0 < a := by positivity
    have ha2 : a < 2 := by rw [ha, div_lt_iff₀ he]; linarith
    -- take k with k^2 = a^2/(4-2a) + 1
    set K : ℝ := a ^ 2 / (4 - 2 * a) + 1 with hK
    have hK0 : 0 < K := by
      have : 0 < 4 - 2 * a := by linarith
      positivity
    refine ⟨Real.sqrt K, ?_⟩
    have hsq : Real.sqrt K ^ 2 = K := Real.sq_sqrt hK0.le
    have hden : 0 < 1 + ε ^ 2 * Real.sqrt K ^ 2 := by positivity
    have hε2 : ε ^ 2 * a = 1 := by rw [ha]; field_simp
    unfold g
    rw [lt_div_iff₀ hden]
    have e : a * (1 + ε ^ 2 * Real.sqrt K ^ 2) = a + K := by
      rw [hsq]; linear_combination K * hε2
    rw [e]
    have hs : Real.sqrt K * Real.sqrt (4 + Real.sqrt K ^ 2) = Real.sqrt (K * (4 + K)) := by
      rw [hsq, ← Real.sqrt_mul hK0.le]
    rw [hs]
    have hpos : 0 ≤ a + K := by linarith
    rw [← Real.sqrt_sq hpos]
    apply Real.sqrt_lt_sqrt (by positivity)
    have h42 : 0 < 4 - 2 * a := by linarith
    have hKe : K * (4 - 2 * a) = a ^ 2 + (4 - 2 * a) := by
      rw [hK, add_mul, div_mul_cancel₀ _ h42.ne', one_mul]
    nlinarith
