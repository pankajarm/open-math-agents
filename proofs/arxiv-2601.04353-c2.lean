import OMAStatements.S_arxiv_2601_04353_c2
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

open OMA.S_arxiv_2601_04353_c2

open Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_04353_c2.main := by
  intro R I _ T S _ pull push G H P θ ψ₁ ψ₂ c x y u v pf split mum theta ell Δ
  have kill (i) (hi : i ∈ T) (b : S i) : G*H*push i b = 0 := by
    have nil : pull i (G * H) = 0 := by
      rw [map_mul,(split i hi).1,(split i hi).2]
      calc
        _ = (x i)^2 * y i * v i + (y i)^2 * x i * u i := by ring
        _ = 0 := by rw [(mum i hi).1,(mum i hi).2]; ring
    rw [← pf i hi (G*H),nil,zero_mul,map_zero]
  let B := ∑ i ∈ T, push i 1
  have killB : G * H * B = 0 := by
    unfold B
    rw [mul_sum]
    exact sum_eq_zero (fun i hi => kill i hi 1)
  have d : G * Δ = 0 := by
    change 2*θ = ψ₁+ψ₂-B at theta
    dsimp only [Δ]
    linear_combination ell - c*G*H*theta + c*killB
  refine ⟨kill,d,fun test => ?_⟩
  calc
    _ = G * Δ * test := by ring
    _ = 0 := by rw [d,zero_mul]
