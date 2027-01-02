import OMAStatements.S_mo_27114_c2
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

open OMA.S_mo_27114_c2

theorem OMA.solution : type_of% @OMA.S_mo_27114_c2.main := by
  intro I X _ _ φ B orth
  have row (i j : I) (x : X) : mode φ i j x = φ i x • φ j := rfl
  have col (i j : I) (y : X) :
      (fun x => mode φ i j x y) = φ j y • φ i := by
    funext x
    exact mul_comm _ _
  have mult (i j k l : I) :
      conv B (mode φ i j) (mode φ k l) = if j=k then mode φ i l else 0 := by
    funext x y
    rw [conv,row,col,map_smul B,LinearMap.smul_apply,map_smul,orth]
    by_cases h : j=k <;> simp [h,mode]
  have recover (c : I → ℝ) (i : I) : B (φ i) (mix φ c) = c i := by
    simp [mix,map_sum,map_smul,orth,mul_ite]
  refine ⟨mult,?_,recover,?_⟩
  · intro i j h
    rw [mult,mult,if_pos rfl,if_pos rfl]
    intro eq
    have hi : φ i = 0 := by
      funext x
      have hm := congrArg (fun f => B (f x) (φ i)) eq
      simpa [row,map_smul,LinearMap.smul_apply,orth,Ne.symm h] using hm
    have hh := orth i i
    simp [hi] at hh
  · intro D w eig c
    have hD : D (mix φ c) = mix φ (fun i => w i * c i) := by
      simp only [mix,map_sum,map_smul,eig,smul_smul]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_comm (c i)]
    rw [hD]
    refine ⟨?_,recover _⟩
    funext x
    rw [act,diagKernel,map_sum,LinearMap.sum_apply]
    rw [mix]
    rw [Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,LinearMap.smul_apply,recover]
    simp only [Pi.smul_apply,smul_eq_mul]
    exact mul_right_comm _ _ _
