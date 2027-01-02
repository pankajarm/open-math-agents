import OMAStatements.S_mo_217830_c2
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.Torsion.Field

open OMA.S_mo_217830_c2

theorem OMA.solution : type_of% @OMA.S_mo_217830_c2.main := by
  intro K R _ _ _ n x y w hn hx hxy hp a b h
  have nz : x*y ≠ 0 := by
    intro e
    exact hp (by rw [e,zero_mul])
  have one : x*y*w ≠ 0 := by
    intro e
    apply hp
    have eq : n - 1 = (n-2) + 1 := by omega
    rw [eq, pow_succ', ← mul_assoc, e,zero_mul]
  have sq : x*y*(x*y) = 0 := by
    rw [← mul_assoc, mul_assoc x y x, hxy, mul_neg, ← mul_assoc x x y,
      hx, zero_mul,neg_zero,zero_mul]
  have ha : a = 0 := by
    have e := congrArg (fun u => x*y*u) h
    change x*y*(a • w + b • (x*y)) = x*y*0 at e
    rw [mul_add,Algebra.mul_smul_comm,Algebra.mul_smul_comm, sq,smul_zero, add_zero,mul_zero] at e
    exact (smul_eq_zero.mp e).resolve_right one
  rw [ha,zero_smul,zero_add] at h
  exact ⟨ha,(smul_eq_zero.mp h).resolve_right nz⟩
