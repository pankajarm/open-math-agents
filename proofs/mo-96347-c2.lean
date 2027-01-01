import OMAStatements.S_mo_96347_c2
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open OMA.S_mo_96347_c2

theorem OMA.solution : type_of% @OMA.S_mo_96347_c2.main := by
  intro L mul tan
  have exact3 : ∀ p : ℝ, 0 < p → p < 1 →
      fib3 L p = (3-p*(1-p))*binary L p := by
    intro p hp hp'
    have hq : 0 < 1-p := by linarith
    unfold fib3 binary term
    dsimp only
    rw [show (1-p)*p*p+p*(1-p)*(1-p) = p*(1-p) by ring]
    simp only [mul _ _ hq hq, mul _ _ hp hq, mul _ _ hp hp,
      mul _ _ (mul_pos hq hq) hq, mul _ _ (mul_pos hp hq) hq,
      mul _ _ (mul_pos hp hp) hq, mul _ _ (mul_pos hp hp) hp]
    ring
  have l1 : L 1 = 0 := by
    have h := mul 1 1 (by norm_num) (by norm_num)
    rw [one_mul] at h
    linarith
  have half : L (1/2) = -L 2 := by
    have h := mul 2 (1/2) (by norm_num) (by norm_num)
    rw [show (2:ℝ)*(1/2)=1 by norm_num, l1] at h
    linarith
  have center : fib3 L (1/2) = 11/4*L 2 := by
    rw [exact3 _ (by norm_num) (by norm_num)]
    unfold binary term
    rw [show (1:ℝ)-1/2=1/2 by norm_num,half]
    ring
  have pair : ∀ x y : ℝ, 0 < x → 0 < y → L y - L x ≤ y/x - 1 := by
    intro x y hx hy
    have h := mul (y/x) x (div_pos hy hx) hx
    rw [div_mul_cancel₀ _ hx.ne'] at h
    linarith [tan _ (div_pos hy hx)]
  have lower : ∀ x : ℝ, 0 < x →
      x*(L x + L 2) ≥ x-(2*x+1)/4 + x*(2*x-1)/(2*x+1) := by
    intro x hx
    let r := (2*x+1)/4
    have hr : 0 < r := by unfold r; positivity
    have h := mul_le_mul_of_nonneg_left
      (add_le_add (pair x r hx hr) (pair r (1/2) hr (by norm_num))) hx.le
    rw [half] at h
    have e : x * (r/x - 1 + (1/2)/r - 1) =
        r - x - x*(2*x-1)/(2*x+1) := by
      unfold r
      field_simp
      ring
    change _ ≥ x-r + _
    linarith
  refine ⟨center, ?_⟩
  intro p hp hp'
  have hq : 0 < 1-p := by linarith
  have hu : 0 < 2*p+1 := by linarith
  have hv : 0 < 2*(1-p)+1 := by linarith
  have gain : (p-1/2)^2 ≤ p*(2*p-1)/(2*p+1) +
      (1-p)*(2*(1-p)-1)/(2*(1-p)+1) := by
    field_simp
    nlinarith [sq_nonneg ((2*p-1)^2)]
  have bound : binary L p ≤ L 2 - (p-1/2)^2 := by
    unfold binary term
    linarith [lower p hp, lower (1-p) hq]
  have h3 := exact3 p hp hp'
  have eq : fib3 L p = fib3 L (1-p) := by
    rw [h3,exact3 _ hq (by linarith)]
    unfold binary
    rw [sub_sub_cancel]
    ring
  have est : fib3 L p + (7/4)*(p-1/2)^2 ≤ fib3 L (1/2) := by
    rw [h3,center]
    have c : 0 ≤ 3-p*(1-p) := by nlinarith [sq_nonneg (p-1/2)]
    have hu := mul_le_mul_of_nonneg_left bound c
    have ht := mul_le_mul_of_nonneg_left (tan 2 (by norm_num)) (sq_nonneg (p-1/2))
    linarith [sq_nonneg ((p-1/2)^2)]
  refine ⟨h3,eq,est,?_⟩
  intro h
  linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h)]
