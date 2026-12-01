import OMAStatements.S_mo_448538
import Mathlib

open Polynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_448538.main) := by
  rintro ⟨B, hB⟩
  set N := B 2 with hN
  set δ : ℝ := 1 / (2 * 3 ^ N) with hδ
  have hδpos : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 2 := by
    rw [hδ]
    have : (1 : ℝ) ≤ 3 ^ N := one_le_pow₀ (by norm_num)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  set p : ℝ[X] := C (9/8 : ℝ) * X ^ 2 - C (3/4 : ℝ) * X + C (1/8 + δ) with hp
  have hev : ∀ x : ℝ, p.eval x = (3 * x - 1) ^ 2 / 8 + δ := by
    intro x; simp [hp]; ring
  have hdeg : p.natDegree = 2 := by
    rw [hp]; compute_degree!
  obtain ⟨n, hn, b, hb, hpb⟩ := hB p
    (fun x hx => by
      rw [hev]; obtain ⟨h0, h1⟩ := hx
      constructor <;> nlinarith)
    (fun x hx => by
      rw [hev]; obtain ⟨h0, h1⟩ := hx
      constructor <;> nlinarith)
  rw [hdeg] at hn
  have e1 : p.eval (-1) = ∑ k : Fin (n+1), b k * (n.choose k.val : ℝ) * (-1) ^ k.val * 2 ^ (n - k.val) := by
    rw [hpb, eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp; norm_num
  have e2 : (3:ℝ) ^ n * p.eval (1/3) = ∑ k : Fin (n+1), b k * (n.choose k.val : ℝ) * 2 ^ (n - k.val) := by
    rw [hpb, eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp
    have hk : k.val ≤ n := Nat.lt_succ_iff.mp k.isLt
    have : (3:ℝ) ^ n = 3 ^ k.val * 3 ^ (n - k.val) := by
      rw [← pow_add, Nat.add_sub_cancel' hk]
    rw [this]
    have h3 : (1 - 3⁻¹ : ℝ) = 2 / 3 := by norm_num
    rw [h3, div_pow]
    field_simp
  have hle : p.eval (-1) ≤ (3:ℝ) ^ n * p.eval (1/3) := by
    rw [e1, e2]
    refine Finset.sum_le_sum fun k _ => ?_
    have h0 : 0 ≤ b k * (n.choose k.val : ℝ) := mul_nonneg (hb k).1 (by positivity)
    have h2 : (0:ℝ) ≤ 2 ^ (n - k.val) := by positivity
    have : (-1 : ℝ) ^ k.val ≤ 1 := by
      rcases neg_one_pow_eq_or ℝ k.val with h | h <;> rw [h] <;> norm_num
    calc b k * (n.choose k.val : ℝ) * (-1) ^ k.val * 2 ^ (n - k.val)
        = (b k * (n.choose k.val : ℝ)) * ((-1) ^ k.val * 2 ^ (n - k.val)) := by ring
      _ ≤ (b k * (n.choose k.val : ℝ)) * (1 * 2 ^ (n - k.val)) := by
          apply mul_le_mul_of_nonneg_left _ h0
          exact mul_le_mul_of_nonneg_right this h2
      _ = _ := by ring
  rw [hev, hev] at hle
  have h3n : (3:ℝ) ^ n ≤ 3 ^ N := pow_le_pow_right₀ (by norm_num) hn
  have : (3:ℝ) ^ N * δ = 1 / 2 := by
    rw [hδ]; field_simp
  have hpos : (0:ℝ) < 3 ^ n := by positivity
  norm_num at hle
  nlinarith
