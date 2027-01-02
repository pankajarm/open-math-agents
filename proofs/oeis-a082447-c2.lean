import OMAStatements.S_oeis_a082447_c2
import Mathlib

namespace OMA.P082447c2

open OMA.S_oeis_a082447_c2

private lemma s_zero (n : ℕ) : s n 0 = n := rfl

private lemma s_succ (n i : ℕ) : s n (i + 1) = s n i - s n i % (i + 2) := rfl

private lemma step_le (n i : ℕ) : s n (i + 1) ≤ s n i := by
  rw [s_succ]
  exact Nat.sub_le _ _

private lemma step_dvd (n i : ℕ) : (i + 2) ∣ s n (i + 1) := by
  rw [s_succ]
  exact Nat.dvd_sub_mod _

private lemma s_le (n : ℕ) : ∀ i, s n i ≤ n
  | 0 => le_of_eq (s_zero n)
  | i + 1 => le_trans (step_le n i) (s_le n i)

private lemma s_self (n : ℕ) : s n n = 0 := by
  match n with
  | 0 => exact s_zero 0
  | m + 1 =>
    have hle : s (m + 1) m ≤ m + 1 := s_le (m + 1) m
    have hmod : s (m + 1) m % (m + 2) = s (m + 1) m :=
      Nat.mod_eq_of_lt (by omega)
    rw [s_succ, hmod, Nat.sub_self]

private lemma mem_set (n : ℕ) : n ∈ {k : ℕ | s n k = 0} := s_self n

private lemma a_le (n : ℕ) : a n ≤ n := Nat.sInf_le (mem_set n)

private lemma s_a (n : ℕ) : s n (a n) = 0 := Nat.sInf_mem ⟨n, mem_set n⟩

private lemma drop (n k : ℕ) : s n k ≤ s n (k + 1) + (k + 1) := by
  have hm : s n k % (k + 2) < k + 2 := Nat.mod_lt _ (by omega)
  have hle : s n k % (k + 2) ≤ s n k := Nat.mod_le _ _
  rw [s_succ]
  omega

private lemma bound : ∀ (n k : ℕ), 2 * n ≤ 2 * s n k + k * (k + 1)
  | n, 0 => by rw [s_zero]; omega
  | n, k + 1 => by
    have ih := bound n k
    have hd := drop n k
    have hring : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
    have h2 : 2 * s n k ≤ 2 * s n (k + 1) + 2 * (k + 1) := by omega
    rw [hring]
    omega

private lemma bound_a (n : ℕ) : 2 * n ≤ a n * (a n + 1) := by
  have h := bound n (a n)
  rw [s_a n] at h
  omega

private lemma bound_sqrt (n : ℕ) : Real.sqrt (2 * n) ≤ (a n : ℝ) + 1 := by
  have h : 2 * n ≤ a n * (a n + 1) := bound_a n
  have hsq : (2 * n : ℝ) ≤ ((a n : ℝ) + 1) ^ 2 := by
    have hcast : ((2 * n : ℕ) : ℝ) ≤ ((a n * (a n + 1) : ℕ) : ℝ) := Nat.cast_le.mpr h
    push_cast at hcast
    nlinarith [Nat.cast_nonneg (α := ℝ) (a n)]
  have hnn : (0 : ℝ) ≤ (a n : ℝ) + 1 := by positivity
  calc Real.sqrt (2 * n) ≤ Real.sqrt (((a n : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = (a n : ℝ) + 1 := Real.sqrt_sq hnn

end OMA.P082447c2

open OMA.P082447c2 OMA.S_oeis_a082447_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a082447_c2.main :=
  ⟨step_le, step_dvd, s_self, a_le, bound, fun n => ⟨bound_a n, bound_sqrt n⟩⟩
