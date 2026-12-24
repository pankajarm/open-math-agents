import OMAStatements.S_mo_491981
import Mathlib
namespace OMA_H_O
open Polynomial OMA.S_mo_491981
lemma hs (a : ℤ) (q : ℤ[X]) : a • q = C a * q := Polynomial.smul_eq_C_mul a
lemma r1 (p : ℤ[X]) : reflPoly (reflPoly p) = p := by
  unfold reflPoly
  rw [comp_assoc]
  simp
lemma r2 (p : ℤ[X]) : X * diffQuot p = p - reflPoly p := by
  have h := divX_mul_X_add (p - reflPoly p)
  have h0 : (p - reflPoly p).coeff 0 = 0 := by
    simp [reflPoly, coeff_zero_eq_eval_zero, eval_comp]
  rw [h0, C_0, add_zero] at h
  rw [mul_comm]; exact h
lemma r3 (p : ℤ[X]) : reflPoly (X * p) = -(X * reflPoly p) := by
  simp [reflPoly, mul_comp]
lemma r4 (p : ℤ[X]) : diffQuot (X * p) = p + reflPoly p := by
  apply mul_left_cancel₀ (X_ne_zero (R := ℤ))
  rw [r2, r3]; ring
lemma r5 (p : ℤ[X]) : reflPoly (diffQuot p) = - diffQuot (reflPoly p) := by
  apply mul_left_cancel₀ (X_ne_zero (R := ℤ))
  have h := r3 (diffQuot p)
  rw [r2] at h
  have h2 := r2 (reflPoly p)
  rw [r1] at h2
  have h3 : reflPoly (p - reflPoly p) = reflPoly p - p := by
    have := r1 p
    unfold reflPoly at *
    rw [sub_comp, this]
  rw [h3] at h
  linear_combination h + h2
lemma r6 (p : ℤ[X]) : derivative (reflPoly p) = - reflPoly (derivative p) := by
  simp [reflPoly, derivative_comp]
lemma r7 (c : ℤ) (p : ℤ[X]) : reflPoly (dunkl c p) = -dunkl c (reflPoly p) := by
  have h : reflPoly (dunkl c p) = reflPoly (derivative p) - C c * reflPoly (diffQuot p) := by
    unfold dunkl
    rw [hs]
    simp [reflPoly, sub_comp, mul_comp]
  rw [h, r5]
  unfold dunkl
  rw [r6, hs]; ring
lemma r8 (c : ℤ) (p : ℤ[X]) : dunkl c (X * p) - X * dunkl c p = p - (2 * c) • reflPoly p := by
  unfold dunkl
  rw [r4, hs, hs, hs, derivative_mul, derivative_X, C_mul]
  have h2 : (C (2:ℤ) : ℤ[X]) = 2 := rfl
  rw [h2]
  linear_combination C c * r2 p
end OMA_H_O
open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_491981.main := by
  refine ⟨fun p q k => ⟨?_, ?_, ?_⟩, fun u v => ⟨?_, ?_, neg_neg u, ?_⟩, fun c p =>
    ⟨OMA_H_O.r1 p, OMA_H_O.r2 p, OMA_H_O.r4 p, OMA_H_O.r8 c p, OMA_H_O.r3 p, OMA_H_O.r7 c p⟩⟩
  · rw [derivative_mul, derivative_X]; ring
  · exact derivative_mul
  · rw [OMA_H_O.hs, derivative_mul, derivative_X_pow]
    simp only [map_natCast]
    try ring
  · unfold OMA.S_mo_491981.stdSymp; ring
  · simp [OMA.S_mo_491981.stdSymp]
  · intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg, Prod.fst_zero, Prod.snd_zero] at h1 h2
    ext
    · simp only [Prod.fst_zero]; linarith
    · simp only [Prod.snd_zero]; linarith
