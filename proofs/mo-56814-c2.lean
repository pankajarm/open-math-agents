import OMAStatements.S_mo_56814_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Ring.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Logic.ExistsUnique

open OMA.S_mo_56814_c2

theorem OMA.solution : type_of% @OMA.S_mo_56814_c2.main := by
  let fst : A →+* ℝ := {
    toFun := fun x => x.1
    map_one' := rfl
    map_zero' := rfl
    map_add' := fun _ _ => rfl
    map_mul' := fun _ _ => rfl }
  let p₀ : realPoint := ⟨fst,fun _ => rfl⟩
  have form (p : realPoint) (x : A) : ev x p = x.1 := by
    let e : A := (0,1)
    let j : A := (0,Complex.I)
    have ee : e*e = e := Prod.ext (zero_mul _) (one_mul _)
    have jj : j*j = -e := by
      exact Prod.ext (by change (0 : ℝ) * 0 = -0; simp) Complex.I_mul_I
    have t : p.val e * p.val e = p.val e := by rw [← map_mul,ee]
    have s : p.val j * p.val j = -p.val e := by rw [← map_mul,jj,map_neg]
    have z : p.val e = 0 := by nlinarith [sq_nonneg (p.val e),sq_nonneg (p.val j)]
    have gone (w : ℂ) : p.val (0,w) = 0 := by
      have h : e*(0,w) = ((0,w) : A) := Prod.ext (zero_mul _) (one_mul _)
      rw [← h,map_mul,z,zero_mul]
    have dec : x = (x.1,(x.1 : ℂ)) + (0,x.2-(x.1 : ℂ)) :=
      Prod.ext (add_zero _).symm (add_sub_cancel _ _).symm
    unfold ev
    conv => lhs; rw [dec,map_add,p.property,gone,add_zero]
  have unique (p : realPoint) : p = p₀ := by
    apply Subtype.ext
    exact RingHom.ext fun x => form p x
  refine ⟨⟨p₀,form p₀,fun p _ => unique p⟩,form,?_,?_,?_⟩
  · intro F
    refine ⟨(F p₀,0),?_⟩
    funext p
    rw [unique p]
    rfl
  · intro inj
    have h : ev (0,1) = ev (0,0) := by
      funext p
      rw [form,form]
    exact one_ne_zero (congrArg Prod.snd (inj h))
  · intro x
    exact ⟨fun h => h p₀,fun h p => (form p x).trans h⟩
