import OMAStatements.S_mo_457613_c2
import Mathlib

namespace W5_457613

open Finset OMA.S_mo_457613_c2

lemma le_choose : ∀ n H : ℕ, gamma H n ≤ (2 ^ n).choose H := by
  intro n
  induction n with
  | zero =>
    intro H
    rcases H with _ | _ | H <;> simp [gamma]
  | succ n ih =>
    intro H
    rw [pow_succ, mul_two]
    calc gamma H (n + 1) = ∑ K ∈ range (H / 2 + 1), gamma K n * gamma (H - K) n := by
          simp [gamma]
      _ ≤ ∑ K ∈ range (H / 2 + 1), (2 ^ n).choose K * (2 ^ n).choose (H - K) :=
          sum_le_sum fun K _ => Nat.mul_le_mul (ih K) (ih _)
      _ ≤ ∑ K ∈ range (H + 1), (2 ^ n).choose K * (2 ^ n).choose (H - K) :=
          sum_le_sum_of_subset (range_subset_range.mpr (by omega))
      _ = (2 ^ n + 2 ^ n).choose H := by
          rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    exact le_rfl

lemma sq_le (n : ℕ) : gamma (2 ^ n) (n + 1) ^ 2 ≤ gamma (2 ^ (n + 1)) (n + 2) := by
  have hmem : 2 ^ n ∈ range (2 ^ (n + 1) / 2 + 1) := by
    rw [mem_range, pow_succ, Nat.mul_div_cancel _ (by norm_num)]; omega
  have hsub : 2 ^ (n + 1) - 2 ^ n = 2 ^ n := by rw [pow_succ]; omega
  have := single_le_sum (f := fun K => gamma K (n + 1) * gamma (2 ^ (n + 1) - K) (n + 1))
    (fun _ _ => Nat.zero_le _) hmem
  simp only [hsub] at this
  rw [sq]
  exact this.trans (le_of_eq (by simp [gamma]))

lemma lower (m : ℕ) : 56 ^ (2 ^ m) ≤ gamma (2 ^ (m + 3)) (m + 4) := by
  induction m with
  | zero => decide +kernel
  | succ m ih =>
    calc 56 ^ (2 ^ (m + 1)) = (56 ^ (2 ^ m)) ^ 2 := by rw [pow_succ, pow_mul]
      _ ≤ gamma (2 ^ (m + 3)) (m + 4) ^ 2 := Nat.pow_le_pow_left ih 2
      _ ≤ gamma (2 ^ (m + 4)) (m + 5) := sq_le (m + 3)

end W5_457613

open W5_457613 in
theorem OMA.solution : type_of% @OMA.S_mo_457613_c2.main := by
  refine ⟨fun H n => le_choose n H, ?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simpa using sq_le m
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    refine ⟨by simpa using lower m, ?_⟩
    exact (le_choose _ _).trans (Nat.choose_le_two_pow _ _)
