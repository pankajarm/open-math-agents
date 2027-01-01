import OMAStatements.S_mo_371152_c2
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Basic

open OMA.S_mo_371152_c2

private theorem spectral {K : Type} [Field K] (a b d : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    a * b * (a+b) * riesz a b d = -lap a b d := by
  unfold riesz lap
  calc
    _ = (a * a⁻¹) * (b * (a+b) * d) - (b * b⁻¹) * (a * (a+b) * d) := by ring
    _ = _ := by rw [mul_inv_cancel₀ ha, mul_inv_cancel₀ hb]; ring

theorem OMA.solution : type_of% @OMA.S_mo_371152_c2.main := by
  intro K I _ _ _ S m a b D hm hs
  have he : ∀ i ∈ S, a i * b i * (a i + b i) * riesz (a i) (b i) (D i)
      = -lap (a i) (b i) (D i) := by
    intro i hi
    exact spectral _ _ _ (lt_of_lt_of_le hm (hs i hi).1).ne'
      (lt_of_lt_of_le hm (hs i hi).2).ne'
  refine ⟨he, Finset.sum_le_sum ?_⟩
  intro i hi
  obtain ⟨ha,hb⟩ := hs i hi
  have hm' := hm.le
  have hpos : 0 ≤ 2 * m^3 := mul_nonneg zero_le_two (pow_nonneg hm' _)
  have low : 2 * m^3 ≤ a i * b i * (a i + b i) := by
    rw [show 2 * m^3 = m * m * (m+m) by ring]
    exact mul_le_mul (mul_le_mul ha hb hm' (hm'.trans ha)) (add_le_add ha hb)
      (add_nonneg hm' hm') (mul_nonneg (hm'.trans ha) (hm'.trans hb))
  have h := mul_le_mul_of_nonneg_right (mul_self_le_mul_self hpos low)
    (sq_nonneg (riesz (a i) (b i) (D i)))
  rw [← sq, ← sq (a i * b i * (a i + b i)), ← mul_pow, ← mul_pow,
    he i hi, neg_sq] at h
  exact h
