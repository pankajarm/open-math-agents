import OMAStatements.S_mo_455401_c2
import Mathlib

namespace MO455401C2

open LaurentPolynomial Polynomial

/-- Every complex number is `z + z⁻¹` for a nonzero `z`. -/
theorem onto (w : ℂ) : ∃ z : ℂˣ, (z : ℂ) + ((z⁻¹ : ℂˣ) : ℂ) = w := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (w ^ 2 - 4) two_pos
  have hz : (w + s) / 2 ≠ 0 := by
    intro h
    have : s = -w := by linear_combination 2 * h
    rw [this] at hs
    have : (4 : ℂ) = 0 := by linear_combination hs
    norm_num at this
  refine ⟨Units.mk0 _ hz, ?_⟩
  have hinv : ((w + s) / 2)⁻¹ = (w - s) / 2 := by
    apply inv_eq_of_mul_eq_one_right
    linear_combination (-1 / 4 : ℂ) * hs
  simp only [Units.val_inv_eq_inv_val, Units.val_mk0, hinv]
  ring

/-- The fibres of `z ↦ z + z⁻¹` are the orbits `{u, u⁻¹}`. -/
theorem fibre (z u : ℂˣ) :
    (z : ℂ) + ((z⁻¹ : ℂˣ) : ℂ) = (u : ℂ) + ((u⁻¹ : ℂˣ) : ℂ) ↔ z = u ∨ z = u⁻¹ := by
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  have hu : (u : ℂ) ≠ 0 := u.ne_zero
  simp only [Units.val_inv_eq_inv_val]
  constructor
  · intro h
    have key : ((z : ℂ) - u) * ((z : ℂ) * u - 1) = 0 := by
      field_simp at h
      linear_combination h
    rcases mul_eq_zero.mp key with h1 | h1
    · left; exact Units.ext (sub_eq_zero.mp h1)
    · right
      apply Units.ext
      rw [Units.val_inv_eq_inv_val]
      field_simp
      linear_combination h1
  · rintro (rfl | rfl)
    · rfl
    · simp only [Units.val_inv_eq_inv_val, inv_inv]
      ring

/-- Evaluating `q (z + z⁻¹)` in `ℂ[T;T⁻¹]` at `T = z`. -/
theorem eval_aeval (q : ℂ[X]) (z : ℂˣ) :
    LaurentPolynomial.eval₂ (RingHom.id ℂ) z (aeval (T 1 + T (-1) : ℂ[T;T⁻¹]) q) =
      q.eval ((z : ℂ) + ((z⁻¹ : ℂˣ) : ℂ)) := by
  rw [aeval_def, Polynomial.hom_eval₂]
  have hc : (LaurentPolynomial.eval₂ (RingHom.id ℂ) z).comp (algebraMap ℂ ℂ[T;T⁻¹]) =
      RingHom.id ℂ := by
    ext a
    simp [LaurentPolynomial.eval₂_C]
  rw [hc, Polynomial.eval₂_id]
  congr 1
  simp [LaurentPolynomial.eval₂_T]

theorem transc : Transcendental ℂ (T 1 + T (-1) : ℂ[T;T⁻¹]) := by
  rintro ⟨q, hq, h0⟩
  apply hq
  apply Polynomial.funext
  intro w
  obtain ⟨z, rfl⟩ := onto w
  have := eval_aeval q z
  rw [h0, map_zero] at this
  rw [← this, Polynomial.eval_zero]

end MO455401C2

theorem OMA.solution : type_of% @OMA.S_mo_455401_c2.main :=
  ⟨MO455401C2.transc, MO455401C2.onto, MO455401C2.fibre⟩
