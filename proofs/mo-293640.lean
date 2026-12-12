import OMAStatements.S_mo_293640
import Mathlib

-- Credit: @pankajarm

namespace OMA.S_mo_293640
open scoped MonoidAlgebra

theorem contraction_eq (f : ℚ[G]) (a : G → ℚ) (h : G) :
    contraction f a h = ∑ g : G, f.coeff g * a (g * h) := by
  unfold contraction
  rw [Finsupp.sum_fintype]
  intro i; simp

theorem coeff_mul_eq (f g : ℚ[G]) (x : G) :
    (f * g).coeff x = ∑ m₁ : G, ∑ m₂ : G, if m₁ * m₂ = x then f.coeff m₁ * g.coeff m₂ else 0 := by
  classical
  rw [MonoidAlgebra.coeff_mul, Finsupp.sum_fintype]
  · apply Finset.sum_congr rfl
    intro m₁ _
    rw [Finsupp.sum_fintype]
    intro i; simp
  · intro i; simp

theorem contraction_single (σ : G) (a : G → ℚ) (h : G) :
    contraction (MonoidAlgebra.single σ (1 : ℚ)) a h = a (σ * h) := by
  unfold contraction
  rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index] <;> simp

theorem m293_thm :
    (∀ f g : ℚ[G], ∀ a : G → ℚ,
      contraction (f * g) a = contraction g (contraction f a)) ∧
    ∃ (f g : ℚ[G]) (a : G → ℚ),
      contraction (f * g) a ≠ contraction f (contraction g a) := by
  classical
  refine ⟨?_, ?_⟩
  · intro f g a
    funext h
    simp only [contraction_eq, coeff_mul_eq, Finset.sum_mul, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    conv_lhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m₁ _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m₂ _
    rw [Finset.sum_eq_single (m₁ * m₂)]
    · simp only [if_true]
      rw [mul_assoc m₁ m₂ h]
      ring
    · intro b _ hb
      rw [if_neg (Ne.symm hb), zero_mul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · refine ⟨MonoidAlgebra.single (Equiv.swap 0 1) 1, MonoidAlgebra.single (Equiv.swap 1 2) 1,
      fun x => if x = Equiv.swap 0 1 * Equiv.swap 1 2 then 1 else 0, ?_⟩
    intro hc
    have := congrFun hc 1
    rw [MonoidAlgebra.single_mul_single, one_mul, contraction_single, contraction_single,
      contraction_single] at this
    simp only [mul_one] at this
    have hne : (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 : G) ≠ Equiv.swap 0 1 * Equiv.swap 1 2 := by
      decide
    simp [hne] at this

end OMA.S_mo_293640

theorem OMA.solution : type_of% @OMA.S_mo_293640.main := OMA.S_mo_293640.m293_thm
