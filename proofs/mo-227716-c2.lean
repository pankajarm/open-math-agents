import OMAStatements.S_mo_227716_c2
import Mathlib

namespace MO227716

open OMA.S_mo_227716_c2

lemma two_pent (n : ℕ) : (2 * (pent n : ℤ)) = n * (3 * n - 1) := by
  unfold pent
  rcases n with _ | m
  · simp
  · have h3 : 3 * (m + 1) - 1 = 3 * m + 2 := by omega
    rw [h3]
    have hev : 2 ∣ (m + 1) * (3 * m + 2) := by
      rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact Dvd.dvd.mul_left ⟨3 * k + 1, by omega⟩ _
      · exact Dvd.dvd.mul_right ⟨k + 1, by omega⟩ _
    have : (2 * ((m + 1) * (3 * m + 2) / 2) : ℕ) = (m + 1) * (3 * m + 2) :=
      Nat.mul_div_cancel' hev
    have hc : ((2 * ((m + 1) * (3 * m + 2) / 2) : ℕ) : ℤ) = (((m + 1) * (3 * m + 2) : ℕ) : ℤ) := by
      rw [this]
    push_cast at hc ⊢
    rw [hc]; ring

/-- `4 · ∑_{j<n} p(N+j)` in closed form. -/
lemma four_sum (N n : ℕ) :
    4 * ((∑ j ∈ Finset.range n, pent (N + j) : ℕ) : ℤ) =
      6 * n * N ^ 2 + 6 * N * n * (n - 1) + (n - 1) * n * (2 * n - 1) - 2 * n * N
        - n * (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast at ih ⊢
    have h := two_pent (N + n)
    push_cast at h
    linear_combination ih + 2 * h

lemma no_three (M N : ℕ) : pent M ≠ ∑ j ∈ Finset.range 3, pent (N + j) := by
  intro h
  have h1 := four_sum N 3
  rw [← h] at h1
  have h2 := two_pent M
  have key2 : (2 : ℤ) * ((M : ℤ) * (3 * M - 1)) = 2 * (9 * N ^ 2 + 15 * N + 12) := by
    push_cast at h1; linear_combination h1 - 2 * h2
  have key : (M : ℤ) * (3 * M - 1) = 9 * N ^ 2 + 15 * N + 12 :=
    mul_left_cancel₀ (by norm_num) key2
  have hz : ((M : ℤ) : ZMod 25) * (3 * (M : ZMod 25) - 1) =
      9 * (N : ZMod 25) ^ 2 + 15 * (N : ZMod 25) + 12 := by
    have := congrArg (fun x : ℤ => (x : ZMod 25)) key
    push_cast at this; simpa using this
  have hall : ∀ a b : ZMod 25, a * (3 * a - 1) ≠ 9 * b ^ 2 + 15 * b + 12 := by decide
  exact hall _ _ (by simpa using hz)

lemma family (m : ℕ) : pent (3 * m ^ 3 + 6 * m ^ 2 + 4 * m + 1) =
    ∑ j ∈ Finset.range (3 * m * (m + 1) + 1), pent (m + 1 + j) := by
  have h1 := four_sum (m + 1) (3 * m * (m + 1) + 1)
  have h2 := two_pent (3 * m ^ 3 + 6 * m ^ 2 + 4 * m + 1)
  have h4 : (4 : ℤ) * (pent (3 * m ^ 3 + 6 * m ^ 2 + 4 * m + 1) : ℤ) =
      4 * ((∑ j ∈ Finset.range (3 * m * (m + 1) + 1), pent (m + 1 + j) : ℕ) : ℤ) := by
    push_cast at h1 h2 ⊢
    linear_combination 2 * h2 - h1
  have : (pent (3 * m ^ 3 + 6 * m ^ 2 + 4 * m + 1) : ℤ) =
      ((∑ j ∈ Finset.range (3 * m * (m + 1) + 1), pent (m + 1 + j) : ℕ) : ℤ) :=
    mul_left_cancel₀ (by norm_num) h4
  exact_mod_cast this

end MO227716

open MO227716 OMA.S_mo_227716_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_227716_c2.main := by
  refine ⟨?_, family, ?_⟩
  · rintro ⟨M, N, -, -, h⟩
    exact no_three M N h
  · refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ => 3 * m * (m + 1) + 1) ?_ ?_
    · intro a b h
      simp only at h
      rcases lt_trichotomy a b with hab | hab | hab
      · have : 3 * a * (a + 1) < 3 * b * (b + 1) := by
          apply Nat.mul_lt_mul'' <;> omega
        omega
      · exact hab
      · have : 3 * b * (b + 1) < 3 * a * (a + 1) := by
          apply Nat.mul_lt_mul'' <;> omega
        omega
    · intro m
      refine ⟨3 * m ^ 3 + 6 * m ^ 2 + 4 * m + 1, m + 1, by omega, by omega, family m⟩
