import OMAStatements.S_mo_162046
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_162046 in
theorem OMA.x162046_ux (t y : ℝ) : ux t y = 4 / 3 * t ^ ((4 : ℝ) / 3 - 1) := by
  unfold ux aronsson
  exact ((Real.hasDerivAt_rpow_const (x := t) (p := (4 : ℝ) / 3)
    (Or.inr (by norm_num))).sub_const _).deriv

open OMA.S_mo_162046 in
theorem OMA.x162046_uy (x s : ℝ) : uy x s = -(4 / 3 * s ^ ((4 : ℝ) / 3 - 1)) := by
  unfold uy aronsson
  exact ((Real.hasDerivAt_rpow_const (x := s) (p := (4 : ℝ) / 3)
    (Or.inr (by norm_num))).const_sub _).deriv

theorem OMA.x162046_d2 (x : ℝ) (hx : 0 < x) :
    deriv (fun t : ℝ => 4 / 3 * t ^ ((4 : ℝ) / 3 - 1)) x =
      4 / 3 * (((4 : ℝ) / 3 - 1) * x ^ ((4 : ℝ) / 3 - 1 - 1)) :=
  ((Real.hasDerivAt_rpow_const (x := x) (p := (4 : ℝ) / 3 - 1)
    (Or.inl hx.ne')).const_mul _).deriv

theorem OMA.x162046_key (x : ℝ) (hx : 0 < x) :
    (x ^ ((4 : ℝ) / 3 - 1)) ^ 2 * x ^ ((4 : ℝ) / 3 - 1 - 1) = 1 := by
  rw [sq, ← Real.rpow_add hx, ← Real.rpow_add hx]
  norm_num

open OMA.S_mo_162046 in
theorem OMA.solution : type_of% @OMA.S_mo_162046.main := by
  intro x y hx hy
  have hxx : uxx x y = 4 / 3 * (((4 : ℝ) / 3 - 1) * x ^ ((4 : ℝ) / 3 - 1 - 1)) := by
    unfold uxx
    simp only [OMA.x162046_ux]
    exact OMA.x162046_d2 x hx
  have hyy : uyy x y = -(4 / 3 * (((4 : ℝ) / 3 - 1) * y ^ ((4 : ℝ) / 3 - 1 - 1))) := by
    unfold uyy
    simp only [OMA.x162046_uy]
    rw [deriv.fun_neg]
    rw [OMA.x162046_d2 y hy]
  have hxy : uxy x y = 0 := by
    unfold uxy
    simp only [OMA.x162046_ux]
    simp
  rw [hxx, hyy, hxy, OMA.x162046_ux, OMA.x162046_uy]
  have k1 := OMA.x162046_key x hx
  have k2 := OMA.x162046_key y hy
  linear_combination (4 / 3 * (4 / 3) * (4 / 3 * ((4 : ℝ) / 3 - 1))) * k1 -
    (4 / 3 * (4 / 3) * (4 / 3 * ((4 : ℝ) / 3 - 1))) * k2
