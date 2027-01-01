import OMAStatements.S_mo_16332_c2
import Mathlib

open Complex

namespace W6MNOP

lemma part2 (d : ℕ) (u : ℂ) (hs : Complex.sin (d * u / 2) ≠ 0) :
    -(cexp (I * u)) ^ d / (1 - (cexp (I * u)) ^ d) ^ 2 = 1 / (2 * Complex.sin (d * u / 2)) ^ 2 := by
  set w := cexp (d * u / 2 * I) with hwdef
  have hw : w ≠ 0 := Complex.exp_ne_zero _
  have hinv : cexp (-(d * u / 2) * I) = w⁻¹ := by
    rw [neg_mul, Complex.exp_neg]
  have hsin : Complex.sin (d * u / 2) = (w⁻¹ - w) * I / 2 := by
    rw [Complex.sin, hinv]
  have hpow : (cexp (I * u)) ^ d = w ^ 2 := by
    rw [← Complex.exp_nat_mul, hwdef, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hne : w⁻¹ - w ≠ 0 := by
    intro h; apply hs; rw [hsin, h]; simp
  have hne2 : 1 - w ^ 2 ≠ 0 := by
    have : 1 - w ^ 2 = w * (w⁻¹ - w) := by field_simp
    rw [this]; exact mul_ne_zero hw hne
  rw [hpow, hsin]
  have hI : I ^ 2 = -1 := Complex.I_sq
  have e : (2 * ((w⁻¹ - w) * I / 2)) ^ 2 = -(w⁻¹ - w) ^ 2 := by
    rw [show (2 * ((w⁻¹ - w) * I / 2)) = (w⁻¹ - w) * I by ring, mul_pow, hI]; ring
  rw [e]
  have e2 : 1 - w ^ 2 = w * (w⁻¹ - w) := by field_simp
  rw [e2, mul_pow]
  field_simp

end W6MNOP

theorem OMA.solution : type_of% @OMA.S_mo_16332_c2.main := by
  refine ⟨fun u q hq => ⟨?_, ?_⟩, fun d u q _ hq hs => ?_⟩
  · rw [hq]; exact neg_ne_zero.2 (Complex.exp_ne_zero _)
  · rw [hq, mul_neg, Complex.exp_neg, inv_neg]
  · rw [hq, neg_neg]; exact W6MNOP.part2 d u hs
