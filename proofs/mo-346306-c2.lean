import OMAStatements.S_mo_346306_c2
import Mathlib

namespace ConePf
open OMA.S_mo_346306_c2 Polynomial

/-- The shift computation behind both equivalences. -/
lemma key {R : Type} [CommRing R] (C : R →+ R) (a U V : R) :
    (shift C a U * shift C a V
      - (shift C a (U * shift C a V + shift C a U * V + (2 * a - C 1) * U * V)
        + (a * a - C 1 * a + D C) * U * V))
    = C U * C V - (C (J C U V) + D C * U * V) := by
  have h : U * shift C a V + shift C a U * V + (2 * a - C 1) * U * V = J C U V := by
    simp only [shift, J, AddMonoidHom.sub_apply, AddMonoidHom.coe_mulLeft]; ring
  rw [h]
  simp only [shift, J, AddMonoidHom.sub_apply, AddMonoidHom.coe_mulLeft]; ring

lemma equiv {R : Type} [CommRing R] (C : R →+ R) (a : R) :
    ConeProduct C ↔ RotaBaxter (shift C a) (2 * a - C 1) (a * a - C 1 * a + D C) := by
  constructor
  · intro h U V
    have := key C a U V
    rw [h U V, sub_self] at this
    exact sub_eq_zero.mp this
  · intro h U V
    have := key C a U V
    rw [h U V, sub_self] at this
    exact sub_eq_zero.mp this.symm

lemma cone_monomial (n : ℕ) (c : ℚ) :
    polyCone (monomial n c) = monomial (n + 1) (c + c / (n + 1)) := by
  show X * monomial n c + (monomial n c).sum _ = _
  rw [sum_monomial_index (f := fun n c => monomial (n + 1) (c / ((n : ℚ) + 1))) c (by simp), X_mul_monomial, ← map_add]

lemma cone_one : polyCone 1 = monomial 1 2 := by
  have := cone_monomial 0 1
  simp only [monomial_zero_left, map_one] at this
  rw [this]; norm_num

lemma D_poly : D polyCone = monomial 2 1 := by
  rw [D, cone_one, cone_monomial, monomial_mul_monomial, ← map_sub]; norm_num

lemma poly_formula : ConeProduct polyCone := by
  intro U V
  rw [D_poly]
  simp only [J, cone_one]
  induction U using Polynomial.induction_on' with
  | add p q hp hq =>
    have e : (p + q) * polyCone V + polyCone (p + q) * V - monomial 1 2 * (p + q) * V
      = (p * polyCone V + polyCone p * V - monomial 1 2 * p * V)
        + (q * polyCone V + polyCone q * V - monomial 1 2 * q * V) := by
      rw [map_add]; ring
    rw [e, map_add, map_add, add_mul, hp, hq]; ring
  | monomial m a =>
    induction V using Polynomial.induction_on' with
    | add p q hp hq =>
      have e : monomial m a * polyCone (p + q) + polyCone (monomial m a) * (p + q)
          - monomial 1 2 * monomial m a * (p + q)
        = (monomial m a * polyCone p + polyCone (monomial m a) * p - monomial 1 2 * monomial m a * p)
          + (monomial m a * polyCone q + polyCone (monomial m a) * q
            - monomial 1 2 * monomial m a * q) := by
        rw [map_add]; ring
      rw [e, map_add, map_add, mul_add, hp, hq]; ring
    | monomial n b =>
      have h1 : m + (n + 1) = m + n + 1 := by ring
      have h2 : m + 1 + n = m + n + 1 := by ring
      have h3 : 1 + m + n = m + n + 1 := by ring
      have h4 : m + 1 + (n + 1) = m + n + 1 + 1 := by ring
      have h5 : 2 + m + n = m + n + 1 + 1 := by ring
      simp only [cone_monomial, monomial_mul_monomial, h1, h2, h3, h4, h5]
      rw [← map_add, ← map_sub, cone_monomial, ← map_add]
      congr 1
      have hm : (m : ℚ) + 1 ≠ 0 := by positivity
      have hn : (n : ℚ) + 1 ≠ 0 := by positivity
      have hmn : (m : ℚ) + n + 1 + 1 ≠ 0 := by positivity
      push_cast
      field_simp
      ring

end ConePf

open OMA.S_mo_346306_c2 ConePf Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_346306_c2.main := by
  refine ⟨?_, ?_, ?_, poly_formula, ?_⟩
  · intro R _ C i h
    rw [equiv C (i * C 1)]
    have e1 : 2 * (i * C 1) - C 1 = 0 := by linear_combination C 1 * h
    have e2 : i * C 1 * (i * C 1) - C 1 * (i * C 1) + D C
        = D C - i * i * (C 1 * C 1) := by
      linear_combination (i * C 1 * C 1) * h
    rw [e1, e2]
  · intro R _ C a ha
    rw [equiv C a, ha]
  · intro R _ C h
    refine ⟨fun U V => by simp only [J]; ring, fun U V W => ?_⟩
    have h1 := h U V
    have h2 := h V W
    have e1 : J C (J C U V) W = J C U V * C W + C (J C U V) * W - C 1 * J C U V * W := rfl
    have e2 : J C U (J C V W) = U * C (J C V W) + C U * J C V W - C 1 * U * J C V W := rfl
    rw [e1, e2, ← sub_eq_iff_eq_add.mpr h1, ← sub_eq_iff_eq_add.mpr h2]
    simp only [J]; ring
  · intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      have e : ((n : ℚ[X]) + 1) * X ^ n = monomial n ((n : ℚ) + 1) := by
        rw [← C_mul_X_pow_eq_monomial]; simp
      rw [e, cone_monomial, ← C_mul_X_pow_eq_monomial]
      have : (n : ℚ) + 1 ≠ 0 := by positivity
      rw [div_self this]; simp
