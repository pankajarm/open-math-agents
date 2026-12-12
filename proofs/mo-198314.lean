import OMAStatements.S_mo_198314
import Mathlib
-- Credit: @pankajarm
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_198314.main := by
  intro u v p q hu hv hnn hu1 hv1 hu0 hv0 hp0 hp1 hq0 hq1
  have hpq : 0 < p + q := by linarith
  have hpq' : p + q ≠ 0 := ne_of_gt hpq
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    unfold OMA.S_mo_198314.g
    have h1 := hnn y
    split_ifs
    · have : 0 ≤ 1 - p := by linarith
      exact add_nonneg (mul_nonneg this h1.1) (mul_nonneg hp0.le h1.2)
    · have : 0 ≤ 1 - q := by linarith
      exact add_nonneg (mul_nonneg hq0.le h1.1) (mul_nonneg this h1.2)
  · intro x
    unfold OMA.S_mo_198314.g
    split_ifs
    · rw [integral_add (hu.const_mul _) (hv.const_mul _), integral_const_mul,
        integral_const_mul, hu1, hv1]
      ring
    · rw [integral_add (hu.const_mul _) (hv.const_mul _), integral_const_mul,
        integral_const_mul, hu1, hv1]
      ring
  · intro x
    unfold OMA.S_mo_198314.f
    have h1 := hnn x
    exact add_nonneg (mul_nonneg (div_nonneg hq0.le hpq.le) h1.1)
      (mul_nonneg (div_nonneg hp0.le hpq.le) h1.2)
  · unfold OMA.S_mo_198314.f
    rw [integral_add (hu.const_mul _) (hv.const_mul _), integral_const_mul,
      integral_const_mul, hu1, hv1]
    field_simp
    ring
  · intro y
    have hpt : (fun x => OMA.S_mo_198314.f u v p q x * OMA.S_mo_198314.g u v p q x y) =
        fun x => (((1-p)*u y + p*v y) * (q/(p+q))) * u x +
          ((q*u y + (1-q)*v y) * (p/(p+q))) * v x := by
      funext x
      unfold OMA.S_mo_198314.f OMA.S_mo_198314.g
      split_ifs with hx
      · rw [hv0 x hx]; ring
      · rw [hu0 x (not_lt.mp hx)]; ring
    rw [hpt, integral_add (hu.const_mul _) (hv.const_mul _), integral_const_mul,
      integral_const_mul, hu1, hv1]
    unfold OMA.S_mo_198314.f
    field_simp
    ring
