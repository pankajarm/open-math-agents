import OMAStatements.S_mse_3089560_c2
import Mathlib

namespace V5M3089560
open OMA.S_mse_3089560_c2

private lemma shift_sum (m : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ Finset.range (m + 1), f ((i + 1) % (m + 1)) = ∑ i ∈ Finset.range (m + 1), f i := by
  rw [Finset.sum_range_succ, Nat.mod_self, Finset.sum_range_succ']
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Nat.mod_eq_of_lt (by simp at hi; omega)]

private lemma edge_eq (a b : ℕ) : ((a : ℤ) - b).natAbs + 2 * min a b = a + b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]
    have : ((a : ℤ) - b).natAbs = b - a := by omega
    omega
  · rw [min_eq_right h]
    have : ((a : ℤ) - b).natAbs = a - b := by omega
    omega

private lemma necessary (n : ℕ) (hn : 3 ≤ n) (h : IsGracefulCycle n) : n % 4 = 0 ∨ n % 4 = 3 := by
  obtain ⟨f, hb, hf, he⟩ := h
  set e := edgeLabel n f
  have hmem : ∀ i ∈ Finset.range n, e i ∈ Finset.Icc 1 n := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hs : (i + 1) % n < n := Nat.mod_lt _ (by omega)
    have hne : (i + 1) % n ≠ i := by
      intro hc
      rcases Nat.lt_or_ge (i + 1) n with h1 | h1
      · rw [Nat.mod_eq_of_lt h1] at hc; omega
      · have : i + 1 = n := by omega
        rw [this, Nat.mod_self] at hc; omega
    have h1 := hb _ hs
    have h2 := hb i hi
    have h3 : f ((i + 1) % n) ≠ f i := fun hc => hne (hf _ hs _ hi hc)
    simp only [Finset.mem_Icc, e, edgeLabel]
    omega
  have himg : (Finset.range n).image e = Finset.Icc 1 n := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hmem i hi
    · rw [Finset.card_image_of_injOn, Nat.card_Icc, Finset.card_range]
      · omega
      · intro i hi j hj hij
        exact he i (by simpa using hi) j (by simpa using hj) hij
  have hS : ∑ i ∈ Finset.range n, e i = ∑ j ∈ Finset.Icc 1 n, j := by
    rw [← himg, Finset.sum_image]
    intro i hi j hj hij
    exact he i (by simpa using hi) j (by simpa using hj) hij
  have hG : (∑ j ∈ Finset.Icc 1 n, j) * 2 = n * (n + 1) := by
    have h1 : ∑ j ∈ Finset.range (n + 1), j = ∑ j ∈ Finset.Icc 1 n, j := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
      simp
      rfl
    rw [← h1, Finset.sum_range_id_mul_two]
    simp [mul_comm]
  have hpar : ∑ i ∈ Finset.range n, e i + 2 * ∑ i ∈ Finset.range n, min (f ((i + 1) % n)) (f i) =
      2 * ∑ i ∈ Finset.range n, f i := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    simp only [e, edgeLabel, edge_eq]
    rw [Finset.sum_add_distrib, shift_sum]
    ring
  have h4 : 4 ∣ n * (n + 1) := by
    rw [← hG]
    have : 2 ∣ ∑ j ∈ Finset.Icc 1 n, j := by
      rw [← hS]; omega
    obtain ⟨k, hk⟩ := this
    exact ⟨k, by rw [hk]; ring⟩
  have h7 : n * (n + 1) % 4 = 0 := Nat.mod_eq_zero_of_dvd h4
  have h6 := Nat.mul_mod n (n + 1) 4
  have h8 : (n + 1) % 4 = (n % 4 + 1) % 4 := by omega
  rw [h8, h7] at h6
  have hr : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases h : n % 4 <;> omega

end V5M3089560

open OMA.S_mse_3089560_c2 in
theorem OMA.solution : type_of% @OMA.S_mse_3089560_c2.main := by
  refine ⟨V5M3089560.necessary, ?_, ?_, ?_, ?_, fun h => ?_⟩
  · exact ⟨fun i => [0, 1, 3].getD i 0, by decide, by decide, by unfold edgeLabel; decide⟩
  · exact ⟨fun i => [0, 4, 1, 2].getD i 0, by decide, by decide, by unfold edgeLabel; decide⟩
  · exact ⟨fun i => [0, 3, 4, 2, 6, 1, 7].getD i 0, by decide, by decide, by unfold edgeLabel; decide⟩
  · exact ⟨fun i => [0, 3, 4, 6, 2, 7, 1, 8].getD i 0, by decide, by decide,
      by unfold edgeLabel; decide⟩
  · have := V5M3089560.necessary 5 (by norm_num) h
    omega
