import OMAStatements.S_mo_486678_c2
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Tactic.Ring

open OMA.S_mo_486678_c2

theorem OMA.solution : type_of% @OMA.S_mo_486678_c2.main := by
  intro n a u v h
  refine ⟨?_, ?_, ?_⟩
  · intro G inst x y rel kill
    have hx : x^u = (y^v)⁻¹ := (inv_eq_of_mul_eq_one_left kill).symm
    have hy : y^v = (x^u)⁻¹ := (inv_eq_of_mul_eq_one_right kill).symm
    constructor
    · calc
        x = x^(a*u + n*v) := by rw [h, zpow_one]
        _ = 1 := by
          rw [zpow_add, zpow_mul, zpow_mul, zpow_comm x a u, hx, rel,
            inv_zpow, zpow_comm y v a, inv_mul_cancel]
    · calc
        y = y^(a*u + n*v) := by rw [h, zpow_one]
        _ = 1 := by
          rw [zpow_add, zpow_mul, zpow_mul, zpow_comm y n v, hy, ← rel,
            inv_zpow, zpow_comm x u n, mul_inv_cancel]
  · rintro ⟨i, j⟩
    apply Prod.ext
    · change v*(n*i + u*j) - u*(-a*i + v*j) = i
      calc
        _ = (a*u+n*v)*i := by ring
        _ = i := by rw [h, one_mul]
    · change a*(n*i + u*j) + n*(-a*i + v*j) = j
      calc
        _ = (a*u+n*v)*j := by ring
        _ = j := by rw [h, one_mul]
  · rintro ⟨i, j⟩
    apply Prod.ext
    · change n*(v*i - u*j) + u*(a*i + n*j) = i
      calc
        _ = (a*u+n*v)*i := by ring
        _ = i := by rw [h, one_mul]
    · change -a*(v*i - u*j) + v*(a*i + n*j) = j
      calc
        _ = (a*u+n*v)*j := by ring
        _ = j := by rw [h, one_mul]
