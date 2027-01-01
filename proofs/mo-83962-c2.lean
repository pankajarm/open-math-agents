import OMAStatements.S_mo_83962_c2
import Mathlib

open OMA.S_mo_83962_c2 Finset

namespace P2_mo_83962

lemma ballot_succ (n j : ℕ) : ballot (n + 1) (j + 1) = ballot n (j + 1) + ballot n j := by
  cases j with
  | zero => simp [ballot]
  | succ j =>
    simp only [ballot, Nat.choose_succ_succ (n) (j + 1), Nat.choose_succ_succ n j]
    push_cast; ring

noncomputable def S (q : ℝ) (n k : ℕ) : ℝ := ∑ j ∈ range (k + 1), ballot n j * q ^ j

lemma S_zero (q : ℝ) (n : ℕ) : S q n 0 = 1 := by simp [S, ballot]

lemma S_succ (q : ℝ) (n k : ℕ) : S q (n + 1) (k + 1) = S q n (k + 1) + q * S q n k := by
  unfold S
  rw [sum_range_succ' _ (k + 1), sum_range_succ' (fun j => ballot n j * q ^ j) (k + 1), mul_sum]
  have h0 : ∀ m, ballot m 0 = 1 := fun m => rfl
  have h1 : ∀ i, ballot n i * q ^ (i + 1) = q * (ballot n i * q ^ i) := fun i => by ring
  simp only [ballot_succ, h0, add_mul, sum_add_distrib, pow_zero, mul_one, h1]
  ring

lemma S_diag (q : ℝ) (k : ℕ) : S q (2 * k + 1) (k + 1) = S q (2 * k + 1) k := by
  unfold S
  rw [sum_range_succ _ (k + 1)]
  simp [ballot, Nat.choose_symm_half]

lemma P_succ (q : ℝ) (n k : ℕ) : P (n + 1) k q =
    if 2 * k + 2 ≤ n + 1 then q * (if k = 0 then 0 else P n (k - 1) q) + q⁻¹ * P n k q
    else if 2 * k + 1 = n + 1 then
      q * (if k = 0 then 0 else P n (k - 1) q) + (1 / 2) * (1 + q⁻¹) * P n k q
    else if 2 * k = n + 1 then 2 * (if k = 0 then 0 else P n (k - 1) q)
    else 0 := by
  rw [P]

lemma key (q : ℝ) (hq : q ≠ 0) : ∀ n k : ℕ,
    (2 * k < n → P n k q = (1 + q) / (2 * q ^ (n - k)) * S q n k) ∧
    (2 * k = n → 0 < k → P n k q = (1 + q) / q ^ k * S q (n - 1) (k - 1)) := by
  intro n
  induction n with
  | zero => intro k; exact ⟨fun h => absurd h (by omega), fun h h' => absurd h (by omega)⟩
  | succ n ih =>
    intro k
    constructor
    · intro hk
      rw [P_succ]
      by_cases h1 : 2 * k + 2 ≤ n + 1
      · rw [if_pos h1]
        rcases Nat.eq_zero_or_pos k with hk0 | hk0
        · subst hk0
          rw [if_pos rfl, (ih 0).1 (by omega), S_zero, S_zero]
          simp only [Nat.sub_zero, pow_succ]
          field_simp
          ring
        · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          rw [if_neg (by omega), Nat.add_sub_cancel, (ih k').1 (by omega), (ih (k' + 1)).1 (by omega),
            S_succ]
          have e1 : n + 1 - (k' + 1) = n - k' := by omega
          have e2 : n - k' = (n - (k' + 1)) + 1 := by omega
          rw [e1, e2, pow_succ]
          field_simp
          ring
      · rw [if_neg h1, if_pos (by omega)]
        rcases Nat.eq_zero_or_pos k with hk0 | hk0
        · subst hk0
          have hn : n = 0 := by omega
          subst hn
          rw [if_pos rfl]
          simp only [P, S_zero]
          field_simp
          ring
        · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          have hn : n = 2 * k' + 2 := by omega
          subst hn
          rw [if_neg (by omega), Nat.add_sub_cancel, (ih k').1 (by omega),
            (ih (k' + 1)).2 (by omega) (by omega)]
          have e1 : 2 * k' + 2 + 1 - (k' + 1) = k' + 2 := by omega
          have e2 : 2 * k' + 2 - k' = k' + 2 := by omega
          rw [e1, e2, show 2 * k' + 2 - 1 = 2 * k' + 1 by omega, Nat.add_sub_cancel,
            show 2 * k' + 2 + 1 = (2 * k' + 2) + 1 by rfl, S_succ,
            show 2 * k' + 2 = (2 * k' + 1) + 1 by rfl, S_succ q (2 * k' + 1) (k' + 0), Nat.add_zero,
            S_diag]
          simp only [pow_succ]
          field_simp
          ring
    · intro hk hk0
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hn : n = 2 * k' + 1 := by omega
      subst hn
      rw [P_succ, if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega)]
      simp only [Nat.add_sub_cancel]
      rw [(ih k').1 (by omega), show 2 * k' + 1 - k' = k' + 1 by omega]
      field_simp

end P2_mo_83962

theorem OMA.solution : type_of% @OMA.S_mo_83962_c2.main := by
  intro q hq n k
  obtain ⟨h1, h2⟩ := P2_mo_83962.key q hq n k
  refine ⟨h1, fun h h' => ?_⟩
  rw [h2 h h']
  unfold P2_mo_83962.S
  rw [Nat.sub_add_cancel h']
