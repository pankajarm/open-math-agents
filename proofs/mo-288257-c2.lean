import OMAStatements.S_mo_288257_c2
import Mathlib

namespace HscSignExample

open scoped ComplexConjugate
open OMA.S_mo_288257_c2

/-- Components: `R₀₀₀₀ = -1`, `R₁₁₁₁ = -25`, and `R(e_i, ē_i, e_k, ē_k) = R(e_i, ē_k, e_k, ē_i) = 2`
for `i ≠ k`. -/
def T (i j k l : Fin 2) : ℂ :=
  if i = j ∧ j = k ∧ k = l then (if i = 0 then -1 else -25)
  else if (i = j ∧ k = l) ∨ (i = l ∧ k = j) then 2 else 0

lemma T_kahler : IsKahlerTensor T := by
  refine ⟨?_, ?_, ?_⟩ <;> intro i j k l <;>
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [T, map_ofNat]

lemma hsc_T (x y : ℂ) :
    hsc T ![x, y] = -(x * conj x) ^ 2 - 25 * (y * conj y) ^ 2 + 8 * ((x * conj x) * (y * conj y)) := by
  simp only [hsc, hbc, Fin.sum_univ_two, T]
  simp
  ring

lemma hsc_T_re (x y : ℂ) :
    (hsc T ![x, y]).re = -(Complex.normSq x - 4 * Complex.normSq y) ^ 2 - 9 * Complex.normSq y ^ 2 := by
  rw [hsc_T, Complex.mul_conj, Complex.mul_conj]
  simp only [Complex.sub_re, Complex.add_re, Complex.neg_re, Complex.mul_re, pow_two,
    Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

lemma hbc_T_e0e1 : hbc T ![1, 0] ![0, 1] = 2 := by
  simp [hbc, Fin.sum_univ_two, T]

lemma ric_T (x y : ℂ) :
    ric T ![x, y] = x * conj x - 23 * (y * conj y) := by
  simp only [ric, Fin.sum_univ_two, T]
  simp
  ring

end HscSignExample

open HscSignExample in
theorem OMA.solution : type_of% @OMA.S_mo_288257_c2.main := by
  refine ⟨T, T_kahler, ?_, ⟨![1, 0], ![0, 1], ?_⟩, ⟨![1, 0], ?_⟩, ⟨![0, 1], ?_⟩⟩
  · intro X hX
    have hXe : X = ![X 0, X 1] := by
      ext i; fin_cases i <;> rfl
    rw [hXe, hsc_T_re]
    have hne : X 0 ≠ 0 ∨ X 1 ≠ 0 := by
      by_contra h
      rw [not_or, not_not, not_not] at h
      apply hX
      ext i; fin_cases i <;> simp [h.1, h.2]
    rcases hne with h0 | h1
    · by_cases h1 : X 1 = 0
      · have hx : 0 < Complex.normSq (X 0) := Complex.normSq_pos.mpr h0
        rw [h1, map_zero]
        nlinarith
      · have hy : 0 < Complex.normSq (X 1) := Complex.normSq_pos.mpr h1
        nlinarith [sq_nonneg (Complex.normSq (X 0) - 4 * Complex.normSq (X 1))]
    · have hy : 0 < Complex.normSq (X 1) := Complex.normSq_pos.mpr h1
      nlinarith [sq_nonneg (Complex.normSq (X 0) - 4 * Complex.normSq (X 1))]
  · rw [hbc_T_e0e1]; norm_num
  · rw [ric_T]; simp
  · rw [ric_T]; simp
