import OMAStatements.S_mo_313094
import Mathlib
-- Credit: @pankajarm

namespace OMA.X201w4A

open OMA.S_mo_313094

lemma sum_eq (b₁ b₂pos b₂neg : ℕ) :
    eulerChar b₁ b₂pos b₂neg + signature b₂pos b₂neg = 2 * (1 - (b₁ : ℤ) + b₂pos) := by
  unfold eulerChar signature; ring

lemma dim_eq (N : ℕ) (Q : ℤ) (b₁ b₂pos b₂neg : ℕ) :
    ahsVirtualDim N Q b₁ b₂pos b₂neg =
      4 * (N : ℤ) * Q - ((N : ℤ) ^ 2 - 1) * (1 - (b₁ : ℤ) + b₂pos) := by
  unfold ahsVirtualDim
  rw [sum_eq, Int.mul_ediv_cancel_left _ (by norm_num)]

theorem sol : type_of% @OMA.S_mo_313094.main := by
  refine ⟨fun b₁ b₂pos b₂neg => ⟨sum_eq _ _ _, ?_⟩, dim_eq, ?_, ?_, ?_⟩
  · rw [sum_eq]; exact dvd_mul_right _ _
  · intro N hN
    refine ⟨(N : ℤ) ^ 2 - 1, 4 * N - 1, ?_, ?_⟩
    · have : (2 : ℤ) ≤ N := by exact_mod_cast hN
      nlinarith
    · rw [dim_eq]
      have : (((4 * N - 1 : ℕ)) : ℤ) = 4 * (N : ℤ) - 1 := by
        have : 1 ≤ 4 * N := by omega
        push_cast [this]; ring
      rw [this]; push_cast; ring
  · intro N Q b₁ b₂pos b₂neg
    rw [dim_eq]; constructor <;> intro h <;> linarith
  · intro N Q M hN
    refine ⟨(|M| + |4 * (N : ℤ) * Q|).toNat, ?_⟩
    rw [dim_eq]
    have hN' : (2 : ℤ) ≤ N := by exact_mod_cast hN
    have h3 : (3 : ℤ) ≤ (N : ℤ) ^ 2 - 1 := by nlinarith
    have hb : (((|M| + |4 * (N : ℤ) * Q|).toNat : ℕ) : ℤ) = |M| + |4 * (N : ℤ) * Q| :=
      Int.toNat_of_nonneg (by positivity)
    push_cast
    rw [hb]
    have h1 := le_abs_self (4 * (N : ℤ) * Q)
    have h2 := neg_abs_le M
    have hp : (0 : ℤ) ≤ |M| + |4 * (N : ℤ) * Q| := by positivity
    nlinarith

end OMA.X201w4A

theorem OMA.solution : type_of% @OMA.S_mo_313094.main := OMA.X201w4A.sol
