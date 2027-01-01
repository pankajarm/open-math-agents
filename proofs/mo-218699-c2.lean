import OMAStatements.S_mo_218699_c2
import Mathlib

namespace KnFPT
open OMA.S_mo_218699_c2 Matrix

lemma Q_one (m : ℕ) (hm : 0 < m) : Q m *ᵥ (fun _ => 1) = (((m : ℝ) - 1) / m) • (fun _ => 1) := by
  ext i
  simp only [mulVec, dotProduct, Q, P, submatrix_apply, mul_one, Pi.smul_apply, smul_eq_mul,
    Fin.castSucc_inj]
  have : ∀ j : Fin m, (if i = j then (0 : ℝ) else 1 / (m : ℝ)) = 1 / (m : ℝ) - if i = j then 1 / (m : ℝ) else 0 := by
    intro j; split_ifs <;> simp
  simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (m : ℝ) ≠ 0 := by positivity
  field_simp

lemma Q_pow (m : ℕ) (hm : 0 < m) (k : ℕ) :
    (Q m ^ k) *ᵥ (fun _ => 1) = (((m : ℝ) - 1) / m) ^ k • (fun _ => 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, Q_one m hm, smul_smul, pow_succ]

end KnFPT

open KnFPT in
theorem OMA.solution : type_of% @OMA.S_mo_218699_c2.main := by
  intro m hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set r : ℝ := ((m : ℝ) - 1) / m with hr
  have r0 : 0 ≤ r := div_nonneg (by linarith) hm'.le
  have r1 : r < 1 := by rw [hr, div_lt_one hm']; linarith
  have hnr : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg r0]
  have h1r : 1 - r = 1 / m := by rw [hr]; field_simp; ring
  refine ⟨Q_pow m hm, fun k => ?_, ?_, ?_, ?_⟩
  · rw [pow_succ]
    have : r ^ k - r ^ k * r = (1 - r) * r ^ k := by ring
    rw [this, h1r]
  · have := (hasSum_geometric_of_lt_one r0 r1).mul_left (1 / (m : ℝ))
    rw [h1r, show 1 / (m : ℝ) * (1 / (m : ℝ))⁻¹ = 1 by field_simp] at this
    exact this
  · have := (hasSum_choose_mul_geometric_of_norm_lt_one 1 hnr).mul_left (1 / (m : ℝ))
    rw [h1r, show 1 / (m : ℝ) * (1 / (1 / m) ^ (1 + 1)) = m by simp only [one_div, inv_pow, inv_inv]; field_simp] at this
    refine (HasSum.congr_fun this fun k => ?_)
    simp only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one]; ring
  · have h2 := hasSum_choose_mul_geometric_of_norm_lt_one 2 hnr
    have h1 := hasSum_choose_mul_geometric_of_norm_lt_one 1 hnr
    have := ((h2.mul_left 2).sub h1).mul_left (1 / (m : ℝ))
    rw [h1r, show 1 / (m : ℝ) * (2 * (1 / (1 / m) ^ (2 + 1)) - 1 / (1 / m) ^ (1 + 1)) =
      2 * (m : ℝ) ^ 2 - m by simp only [one_div, inv_pow, inv_inv]; field_simp; ring] at this
    refine (HasSum.congr_fun this fun k => ?_)
    simp only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one]
    have : ((k + 2).choose 2 : ℝ) = (k + 2) * (k + 1) / 2 := by
      rw [Nat.cast_choose_two]; push_cast; ring
    rw [this]; ring
