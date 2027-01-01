import OMAStatements.S_mo_366654_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Finite.Defs
import Mathlib.Logic.ExistsUnique

open OMA.S_mo_366654_c2

theorem OMA.solution : type_of% @OMA.S_mo_366654_c2.main := by
  intro Q K _ _ _ T inj const prod trans
  classical
  let e : Q → K := fun z => if z = 1 then 1 else 0
  have nonzero : ∃ y, T e y ≠ 0 := by
    apply Classical.byContradiction
    intro h
    have eq : T e = T (fun _ => 0) := by
      funext y
      rw [const]
      exact Classical.byContradiction fun t => h ⟨y,t⟩
    have z := congrFun (inj eq) 1
    simp [e] at z
  obtain ⟨y,hy⟩ := nonzero
  let a := fun z => e (z*y)
  have ha : T a 1 ≠ 0 := by
    unfold a
    rw [trans,one_mul]
    exact hy
  have onOne (f : Q → K) : T f 1 = f y⁻¹ := by
    have mul : (fun z => a z * f z) = (fun z => a z * f y⁻¹) := by
      funext z
      by_cases hz : z*y = 1
      · have h : z = y⁻¹ := by
          calc
            _ = z*y*y⁻¹ := by rw [mul_assoc,mul_inv_cancel,mul_one]
            _ = _ := by rw [hz,one_mul]
        rw [h]
      · simp [a,e,hz]
    have t := congrArg (fun h => T h 1) mul
    rw [prod,prod a (fun _ => f y⁻¹),const] at t
    exact mul_left_cancel₀ ha t
  refine ⟨y⁻¹,?_,?_⟩
  · intro f x
    have h := onOne (fun z => f (z*x))
    rw [trans,one_mul] at h
    exact h
  · intro v hv
    let b : Q → K := fun z => if z = v then 1 else 0
    have t := (hv b 1).symm.trans (onOne b)
    by_cases h : v = y⁻¹
    · exact h
    · have h' : y⁻¹ ≠ v := Ne.symm h
      simp [b,h'] at t
