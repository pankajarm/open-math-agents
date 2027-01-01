import OMAStatements.S_mo_316758_c2
import Mathlib

namespace MO316758C2

open Polynomial OMA.S_mo_316758_c2
open scoped Pointwise

theorem supp (A B : ℝ[X]) (hA : ∀ k, 0 ≤ A.coeff k) (hB : ∀ k, 0 ≤ B.coeff k) :
    (A * B).support = A.support + B.support := by
  ext k
  rw [mem_support_iff, Finset.mem_add, coeff_mul]
  have hnn : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal k, 0 ≤ A.coeff x.1 * B.coeff x.2 :=
    fun x _ => mul_nonneg (hA _) (hB _)
  rw [Ne, Finset.sum_eq_zero_iff_of_nonneg hnn]
  push Not
  constructor
  · rintro ⟨x, hx, hne⟩
    refine ⟨x.1, ?_, x.2, ?_, Finset.HasAntidiagonal.mem_antidiagonal.1 hx⟩
    · rw [mem_support_iff]; intro h; apply hne; rw [h, zero_mul]
    · rw [mem_support_iff]; intro h; apply hne; rw [h, mul_zero]
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨(a, b), Finset.HasAntidiagonal.mem_antidiagonal.2 rfl,
      mul_ne_zero (mem_support_iff.1 ha) (mem_support_iff.1 hb)⟩

theorem adm_monomial {n j : ℕ} (h : j ≤ n) : Adm n (X ^ j : ℝ[X]) := by
  refine ⟨by rw [natDegree_X_pow]; exact h, fun k => ?_⟩
  rw [coeff_X_pow]; split_ifs <;> norm_num

theorem adm_zero (n : ℕ) : Adm n (0 : ℝ[X]) := ⟨by simp, fun k => by simp⟩

theorem det_iff (n i : ℕ) (hi : i ≤ n) (Qa Qb : Finset ℕ) :
    Determines n i Qa Qb ↔ Finset.range (i + 1) ⊆ Qa ∧ Finset.range (i + 1) ⊆ Qb := by
  constructor
  · intro hD
    constructor
    · intro j hj
      rw [Finset.mem_range] at hj
      by_contra hjQ
      have := hD 0 (X ^ j) (X ^ (i - j)) (X ^ (i - j)) (adm_zero n) (adm_monomial (by omega))
        (adm_monomial (by omega)) (adm_monomial (by omega))
        (fun k hk => by
          rw [coeff_X_pow, coeff_zero, if_neg]
          rintro rfl; exact hjQ hk) (fun k _ => rfl)
      rw [zero_mul, coeff_zero, ← pow_add, coeff_X_pow, if_pos (by omega)] at this
      norm_num at this
    · intro j hj
      rw [Finset.mem_range] at hj
      by_contra hjQ
      have := hD (X ^ (i - j)) (X ^ (i - j)) 0 (X ^ j) (adm_monomial (by omega))
        (adm_monomial (by omega)) (adm_zero n) (adm_monomial (by omega)) (fun k _ => rfl)
        (fun k hk => by
          rw [coeff_X_pow, coeff_zero, if_neg]
          rintro rfl; exact hjQ hk)
      rw [mul_zero, coeff_zero, ← pow_add, coeff_X_pow, if_pos (by omega)] at this
      norm_num at this
  · rintro ⟨ha, hb⟩ A A' B B' _ _ _ _ hA hB
    have : (A * B).coeff i = (A' * B').coeff i := by
      rw [coeff_mul, coeff_mul]
      refine Finset.sum_congr rfl (fun x hx => ?_)
      have hx' := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
      rw [hA x.1 (ha (Finset.mem_range.2 (by omega))), hB x.2 (hb (Finset.mem_range.2 (by omega)))]
    rw [this]

end MO316758C2

theorem OMA.solution : type_of% @OMA.S_mo_316758_c2.main :=
  ⟨MO316758C2.supp, fun n i hi Qa Qb => MO316758C2.det_iff n i hi Qa Qb⟩
