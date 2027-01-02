import OMAStatements.S_arxiv_2611_22801_c2
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Ring

open OMA.S_arxiv_2611_22801_c2

open Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_22801_c2.main := by
  classical
  intro H _ S D supp
  let point : H → H → ℂ := fun g x => if g = x then 1 else 0
  let c : H → ℂ := fun g => D (point g)
  have kernel (f : H → ℂ) : D f = ∑ g ∈ S, c g * f g := by
    have eq : D (f - ∑ g ∈ S, f g • point g) = 0 := by
      apply supp
      intro g hg
      simp [sum_apply,point,hg]
    rw [map_sub,sub_eq_zero,map_sum] at eq
    rw [eq]
    apply sum_congr rfl
    intro g _
    rw [map_smul,smul_eq_mul,mul_comm]
  have conv (f : H → ℂ) : actD D f = ∑ g ∈ S, c g • torusShift g f := by
    funext x
    rw [sum_apply]
    exact kernel (fun g => f (g*x))
  refine ⟨c,kernel,?_,?_⟩
  · intro L h f
    rw [conv,conv,map_sum]
    apply sum_congr rfl
    intro g _
    rw [map_smul,h]
  · intro χ v hv z hz
    funext x
    unfold actD twistChar
    rw [kernel,Pi.smul_apply,smul_eq_mul,sum_mul]
    apply sum_congr rfl
    intro g _
    rw [map_mul,hv,zpow_add₀ hz]
    ring
