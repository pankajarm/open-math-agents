import OMAStatements.S_mo_413518
import Mathlib
-- Credit: @pankajarm

open scoped InnerProductSpace

namespace OMA.X214W6H

open OMA.S_mo_413518

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem r1_apply (u v x : H) : rankOne u v x = ⟪v, x⟫_ℂ • u := rfl

theorem r1_mul (a b c d : H) : rankOne a b * rankOne c d = ⟪b, c⟫_ℂ • rankOne a d := by
  ext x
  simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply, r1_apply,
    inner_smul_right, smul_smul, mul_comm]

theorem proj_norm (e : ℕ → H) (he : Orthonormal ℂ e) (N : ℕ) :
    ‖∑ k ∈ Finset.range N, rankOne (e k) (e k)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul, ContinuousLinearMap.sum_apply]
  simp only [r1_apply]
  have hb := he.sum_inner_products_le x (s := Finset.range N)
  have h2 : ‖∑ k ∈ Finset.range N, ⟪e k, x⟫_ℂ • e k‖ ^ 2 =
      ∑ k ∈ Finset.range N, ‖⟪e k, x⟫_ℂ‖ ^ 2 := by
    rw [← @inner_self_eq_norm_sq ℂ, he.inner_sum]
    simp only [map_sum, RCLike.conj_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    norm_cast
  rw [← h2] at hb
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hb

end OMA.X214W6H

open OMA.X214W6H in
theorem OMA.solution : type_of% @OMA.S_mo_413518.main := by
  intro H _ _ e he τ C hC htr
  have hio := orthonormal_iff_ite.mp he
  set t := τ (OMA.S_mo_413518.rankOne (e 0) (e 0)) with ht
  have hoff : ∀ n m, n ≠ m → τ (OMA.S_mo_413518.rankOne (e n) (e m)) = 0 := by
    intro n m hnm
    have h1 : OMA.S_mo_413518.rankOne (e n) (e m) =
        OMA.S_mo_413518.rankOne (e n) (e n) * OMA.S_mo_413518.rankOne (e n) (e m) := by
      rw [r1_mul, hio, if_pos rfl, one_smul]
    rw [h1, htr, r1_mul, hio, if_neg (Ne.symm hnm), zero_smul, map_zero]
  have hdiag : ∀ n, τ (OMA.S_mo_413518.rankOne (e n) (e n)) = t := by
    intro n
    have h1 : OMA.S_mo_413518.rankOne (e n) (e n) =
        OMA.S_mo_413518.rankOne (e n) (e 0) * OMA.S_mo_413518.rankOne (e 0) (e n) := by
      rw [r1_mul, hio, if_pos rfl, one_smul]
    rw [h1, htr, r1_mul, hio, if_pos rfl, one_smul]
  have ht0 : t = 0 := by
    by_contra htne
    have hpos : 0 < ‖t‖ := norm_pos_iff.mpr htne
    obtain ⟨N, hN⟩ := exists_nat_gt (max C 0 / ‖t‖)
    have hτP : τ (∑ k ∈ Finset.range N, OMA.S_mo_413518.rankOne (e k) (e k)) = N * t := by
      rw [map_sum]
      simp [hdiag]
    have hb := hC (∑ k ∈ Finset.range N, OMA.S_mo_413518.rankOne (e k) (e k))
    have hP := proj_norm e he N
    rw [hτP, norm_mul, Complex.norm_natCast] at hb
    have hb2 : C * ‖∑ k ∈ Finset.range N, OMA.S_mo_413518.rankOne (e k) (e k)‖ ≤ max C 0 := by
      rcases le_total 0 C with hc | hc
      · calc _ ≤ C * 1 := mul_le_mul_of_nonneg_left hP hc
          _ = C := mul_one C
          _ ≤ max C 0 := le_max_left _ _
      · calc _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc (norm_nonneg _)
          _ ≤ max C 0 := le_max_right _ _
    rw [div_lt_iff₀ hpos] at hN
    linarith
  intro n m
  by_cases hnm : n = m
  · subst hnm; rw [hdiag, ht0]
  · exact hoff n m hnm
