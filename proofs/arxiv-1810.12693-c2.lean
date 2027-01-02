import OMAStatements.S_arxiv_1810_12693_c2
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

open OMA.S_arxiv_1810_12693_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1810_12693_c2.main := by
  intro S T I J X K gs gt fs fi fj k ch dec η ρ σ A B inj transfer x i
  have orth (χ : S →* K) :
      (∑ s, χ s * ρ i s⁻¹) = if χ = ρ i then (Fintype.card S : K) else 0 := by
    split
    next he =>
      have t : ∀ s, χ s * ρ i s⁻¹ = 1 := by
        intro s
        rw [he, ← map_mul, mul_inv_cancel, map_one]
      simp only [t, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    next ne =>
      by_contra nz
      apply ne
      ext a
      apply mul_right_cancel₀ nz
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Fintype.sum_equiv (Equiv.mulLeft a)
      intro s
      change χ a * (χ s * ρ i s⁻¹) = ρ i a * (χ (a*s) * ρ i (a*s)⁻¹)
      rw [mul_inv_rev, map_mul, map_mul]
      have one : ρ i a * ρ i a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
      calc
        _ = ρ i a * ρ i a⁻¹ * (χ a * (χ s * ρ i s⁻¹)) := by rw [one, one_mul]
        _ = _ := by ring
  have extract (D : Type) [Fintype D] (ψ : D → S →* K) (v : D → K) :
      (∑ s, (∑ j, ψ j s * v j) * ρ i s⁻¹) =
      (Fintype.card S : K) * ∑ j, if ψ j = ρ i then v j else 0 := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp_rw [mul_right_comm (ψ j _) (v j)]
    rw [← Finset.sum_mul, orth]
    split <;> simp
  have nz : (Fintype.card S : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  apply mul_left_cancel₀ nz
  have l := extract I ρ (fun u => A u x)
  have r := extract J (fun j => (σ j).comp η) (fun j => B j x)
  have single : (∑ j : I, if ρ j = ρ i then A j x else 0) = A i x := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · exact if_pos rfl
    · intro j _ h
      exact if_neg (fun e => h (inj e))
  simp only [transfer, single] at l
  exact l.symm.trans r
