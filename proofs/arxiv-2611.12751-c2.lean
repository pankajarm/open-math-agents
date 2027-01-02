import OMAStatements.S_arxiv_2611_12751_c2
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Units.Basic

open OMA.S_arxiv_2611_12751_c2

open Finset

private theorem monomial {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} (ρ : LoopLat n → V →ₗ[K] V) (x : V) (i : LoopLat n) (c : K) :
    actLoop ρ x (Finsupp.single i c) = c • ρ i x :=
  Finsupp.sum_single_index (h := fun j c => c • ρ j x) (zero_smul K _)

private theorem expandLoop {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} (ρ : LoopLat n → V →ₗ[K] V) (x : V) (p : LaurentData K n) :
    actLoop ρ x p = ∑ i ∈ p.support, p i • ρ i x := rfl

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_12751_c2.main := by
  intro n F _
  refine ⟨?_,?_,?_⟩
  · intro y
    refine ⟨fun i => i.elim 1 y, ?_⟩
    funext i
    simp [chart]
  · intro x y
    constructor
    · intro e
      refine ⟨x none / y none, ?_⟩
      rintro (_|i)
      · exact (div_mul_cancel _ _).symm
      have h := congrFun e i
      unfold chart at h
      rw [div_eq_div_iff_mul_eq_mul] at h
      rw [div_mul_eq_mul_div,mul_comm (x none),← h,mul_div_cancel_right]
    · rintro ⟨c,h⟩
      funext i
      rw [chart,chart,h,h,div_eq_div_iff_mul_eq_mul]; ac_rfl
  intro A B _ _ _ _ ρ σ unit mul
  refine ⟨fun x => by rw [monomial,one_smul,unit],?_,?_,?_⟩
  · intro p q x
    rw [convolution,map_sum,expandLoop ρ (actLoop ρ x q)]
    apply sum_congr rfl
    intro i _
    rw [map_sum,expandLoop,map_sum]
    let S : A →+ A := {toFun := fun z => p i • z, map_zero' := smul_zero _, map_add' := smul_add _}
    have scale (x : A) : S x = p i • x := rfl
    rw [← scale]
    rw [map_sum]
    apply sum_congr rfl
    intro j _
    rw [scale]
    rw [monomial,mul,map_smul,mul_smul]
  · intro x a h
    apply AddMonoidHom.ext
    intro p
    calc
      _ = a (p.sum Finsupp.single) := by rw [Finsupp.sum_single]
      _ = _ := by rw [Finsupp.sum,map_sum,expandLoop]; exact sum_congr rfl (fun i _ => h i _)
  · intro L
    constructor
    · intro h p x
      rw [expandLoop,expandLoop,map_sum]
      apply sum_congr rfl
      intro i _
      rw [map_smul,h]
    · intro h i x
      simpa only [monomial,one_smul] using h (Finsupp.single i 1) x
