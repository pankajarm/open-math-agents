import OMAStatements.S_mo_290501_c2
import Mathlib

namespace W5_290501

open OMA.S_mo_290501_c2 PowerSeries PowerSeries.WithPiTopology

lemma key : pentagonalSeries ℤ * PowerSeries.mk (fun n => (Fintype.card (Nat.Partition n) : ℤ)) = 1 := by
  have h1 := Nat.Partition.hasProd_powerSeriesMk_card_restricted ℤ (fun _ => True)
  have hr : (PowerSeries.mk fun n => ((Nat.Partition.restricted n (fun _ => True)).card : ℤ)) =
      PowerSeries.mk (fun n => (Fintype.card (Nat.Partition n) : ℤ)) := by
    ext n
    simp [Nat.Partition.restricted]
  rw [hr] at h1
  simp only [if_true] at h1
  have h2 := hasProd_one_sub_X_pow ℤ
  have h3 := h2.mul h1
  have hf : (fun i : ℕ => (1 - X ^ (i + 1) : ℤ⟦X⟧) * ∑' j : ℕ, X ^ ((i + 1) * j)) = fun _ => 1 := by
    funext i
    simp_rw [pow_mul]
    rw [mul_comm]
    exact tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)
  rw [hf] at h3
  exact h3.unique hasProd_one

lemma pent_ge (i : ℤ) : (i.natAbs : ℤ) ≤ pentagonal i := by
  have h := two_mul_natCast_pentagonal i
  rcases le_or_gt 0 i with hi | hi
  · rw [Int.natCast_natAbs, abs_of_nonneg hi]
    rcases eq_or_lt_of_le hi with rfl | hi
    · simp
    · nlinarith
  · rw [Int.natCast_natAbs, abs_of_neg hi]
    nlinarith

lemma coeff_sum (k b : ℕ) (hb : b ≤ k) :
    ∑ i ∈ Finset.Icc (-(k : ℤ)) k, (if b = pentagonal i then (-1 : ℤ) ^ i.natAbs else 0) =
      (pentagonalSeries ℤ).coeff b := by
  by_cases h : ∃ i, pentagonal i = b
  · obtain ⟨i, rfl⟩ := h
    rw [coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      rw [if_neg]
      intro hji
      exact hj (pentagonal_injective hji.symm)
    · intro hi
      exfalso
      apply hi
      have := pent_ge i
      rw [Finset.mem_Icc]
      constructor <;> omega
  · rw [coeff_pentagonalSeries_eq_zero ℤ (by simpa using h)]
    apply Finset.sum_eq_zero
    intro i _
    rw [if_neg]
    intro hb
    exact h ⟨i, hb.symm⟩

lemma p_eq (k i : ℤ) (hk : 0 ≤ k) :
    (p (k - g i) : ℤ) = ∑ b ∈ Finset.range (k.toNat + 1),
      if b = pentagonal i then (Fintype.card (Nat.Partition (k.toNat - b)) : ℤ) else 0 := by
  have hg : g i = (pentagonal i : ℤ) := (natCast_pentagonal i).symm
  rw [Finset.sum_ite_eq']
  unfold p
  rw [hg]
  split_ifs with h1 h2 h2
  · exfalso
    simp only [Finset.mem_range] at h2
    omega
  · rfl
  · have : (k - (pentagonal i : ℤ)).toNat = k.toNat - pentagonal i := by omega
    rw [this]
  · exfalso
    simp only [Finset.mem_range, not_lt] at h2 h1
    have : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg hk
    omega

end W5_290501

open W5_290501 OMA.S_mo_290501_c2 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_mo_290501_c2.main := by
  intro k
  have hk := congrArg (fun f : ℤ⟦X⟧ => f.coeff k) key
  simp only [coeff_mul, coeff_one, coeff_mk] at hk
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => (pentagonalSeries ℤ).coeff a * (Fintype.card (Nat.Partition b) : ℤ))] at hk
  rw [← hk]
  have e1 : ∀ i ∈ Finset.Icc (-(k : ℤ)) k, (-1 : ℤ) ^ i.natAbs * (p ((k : ℤ) - g i) : ℤ) =
      ∑ b ∈ Finset.range (k + 1), (if b = pentagonal i then (-1 : ℤ) ^ i.natAbs else 0) *
        (Fintype.card (Nat.Partition (k - b)) : ℤ) := by
    intro i _
    rw [p_eq (k : ℤ) i (by positivity), Int.toNat_natCast, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    split_ifs <;> simp
  rw [Finset.sum_congr rfl e1, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  rw [← Finset.sum_mul, coeff_sum k b (by simp at hb; omega)]
