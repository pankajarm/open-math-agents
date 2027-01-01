import OMAStatements.S_mo_370616_c2
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.ExistsUnique

open OMA.S_mo_370616_c2

variable {I K : Type} [Field K] [Fintype I] [DecidableEq I]

private def unitM (i j : I) : Matrix I I K :=
  Matrix.of fun r s => if r=i then if s=j then 1 else 0 else 0

private theorem units (i j : I) :
    unitM i j * unitM j i = (unitM i i : Matrix I I K) := by
  apply Matrix.ext
  intro r s
  by_cases hr : r = i <;>
    simp [Matrix.mul_apply,unitM,hr,ite_mul]

private theorem diagonal (i : I) (X : Matrix I I K) :
    unitM i i * X * unitM i i = X i i • unitM i i := by
  apply Matrix.ext
  intro r s
  by_cases hr : r = i <;> by_cases hs : s = i <;>
    simp [Matrix.mul_apply,unitM,hr,hs,ite_mul,mul_ite,Matrix.smul_apply]

private theorem idsum :
    (∑ i : I, unitM i i : Matrix I I K) = 1 := by
  apply Matrix.ext
  intro r s
  let ev : Matrix I I K →+ K := {
    toFun := fun X => X r s
    map_zero' := rfl
    map_add' := fun _ _ => rfl }
  change ev (∑ i : I, unitM i i) = (1 : Matrix I I K) r s
  rw [map_sum]
  change (∑ i : I, (unitM i i : Matrix I I K) r s) = _
  simp [unitM,Matrix.one_apply,eq_comm]

private theorem trace_mul (X Y : Matrix I I K) : tr (X*Y) = tr (Y*X) := by
  simp only [tr,Matrix.mul_apply]
  rw [Finset.sum_comm]
  simp only [mul_comm]

private theorem cyclic {f : Matrix I I K →ₗ[K] K} (hf : closed f) (X Y : Matrix I I K) :
    f (X * Y) = f (Y * X) := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact hf X Y

theorem OMA.solution : type_of% @OMA.S_mo_370616_c2.main := by
  intro I K inst fin dec ne
  constructor
  · intro f
    constructor
    · intro hf
      obtain ⟨r⟩ := ne
      have same (i : I) : f (unitM i i) = f (unitM r r) := by
        rw [← units i r, cyclic hf, units]
      refine ⟨f (unitM r r),?_,?_⟩
      · intro X
        have piece (i : I) : f (unitM i i * X) = f (unitM r r) * X i i := by
          have h := cyclic hf (unitM i i * X) (unitM i i)
          rw [diagonal, ← Matrix.mul_assoc, units, map_smul, same, smul_eq_mul] at h
          exact h.symm.trans (mul_comm _ _)
        calc
          f X = f ((∑ i, unitM i i) * X) := by rw [idsum,one_mul]
          _ = _ := by simp only [Finset.sum_mul,map_sum,piece,tr,Finset.mul_sum]
      · intro c hc
        have h := hc (unitM r r)
        have h1 : tr (unitM r r : Matrix I I K) = 1 := by simp [tr,unitM]
        rw [h1,mul_one] at h
        exact h.symm
    · rintro ⟨c,hc,_⟩ X Y
      rw [map_sub,hc,hc (Y*X),trace_mul,sub_self]
  · intro f hf U V h X
    rw [cyclic hf (U*X) V,← Matrix.mul_assoc,h,one_mul]
