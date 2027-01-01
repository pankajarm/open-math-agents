import OMAStatements.S_mse_2581541_c2
import Mathlib

namespace Lane2CollatzC2

open OMA.S_mse_2581541_c2

theorem step_odd (y : ℕ) (hy : 1 ≤ y) : collatzStep (2 * y - 1) = 6 * y - 2 := by
  unfold collatzStep
  rw [if_neg (by omega)]
  omega

theorem step_two (y : ℕ) (hy : 1 ≤ y) :
    collatzStep^[2] (2 * y - 1) = 3 * y - 1 := by
  show collatzStep (collatzStep (2 * y - 1)) = 3 * y - 1
  rw [step_odd y hy]
  unfold collatzStep
  rw [if_pos (by omega)]
  omega

theorem climb (k : ℕ) : ∀ j, j ≤ k →
    collatzStep^[2 * j] (2 ^ k - 1) = 3 ^ j * 2 ^ (k - j) - 1 := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have h := ih (by omega)
    obtain ⟨m, hm⟩ : ∃ m, k - j = m + 1 := ⟨k - j - 1, by omega⟩
    have hy : 1 ≤ 3 ^ j * 2 ^ m := Nat.one_le_iff_ne_zero.2 (by positivity)
    rw [show 2 * (j + 1) = 2 + 2 * j by ring, Function.iterate_add_apply, h, hm,
      show 3 ^ j * 2 ^ (m + 1) = 2 * (3 ^ j * 2 ^ m) by ring, step_two _ hy,
      show k - (j + 1) = m by omega]
    ring_nf

theorem halving : ∀ s m : ℕ, collatzStep^[s] m = 1 → m ≤ 2 ^ s := by
  intro s
  induction s with
  | zero => intro m h; simp at h; omega
  | succ s ih =>
    intro m h
    rw [Function.iterate_succ_apply] at h
    have h1 := ih _ h
    have h2 : m ≤ 2 * collatzStep m := by
      unfold collatzStep
      split_ifs <;> omega
    rw [pow_succ]
    omega

theorem big (k j : ℕ) (hk : 2 ≤ k) (hj : j < k) : 2 ≤ 3 ^ j * 2 ^ (k - j - 1) := by
  rcases Nat.eq_zero_or_pos j with h | h
  · subst h
    have : 2 ^ 1 ≤ 2 ^ (k - 0 - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa using this
  · have h3 : 3 ≤ 3 ^ j := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ j := Nat.pow_le_pow_right (by norm_num) h
    have : 1 ≤ 2 ^ (k - j - 1) := Nat.one_le_two_pow
    nlinarith

theorem edition_thm : ∀ k t : ℕ, 2 ≤ k → collatzStep^[t] (2 ^ k - 1) = 1 →
    2 * k ≤ t ∧ 3 ^ k ≤ 2 ^ (t - 2 * k) + 1 := by
  intro k t hk ht
  have hle : 2 * k ≤ t := by
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨j, hj⟩ : ∃ j, t = 2 * j ∨ t = 2 * j + 1 := ⟨t / 2, by omega⟩
    have hjk : j < k := by omega
    have hv := climb k j hjk.le
    have hb := big k j hk hjk
    have e : 3 ^ j * 2 ^ (k - j) = 2 * (3 ^ j * 2 ^ (k - j - 1)) := by
      obtain ⟨m, hm⟩ : ∃ m, k - j = m + 1 := ⟨k - j - 1, by omega⟩
      rw [hm, show m + 1 - 1 = m by omega, pow_succ]; ring
    rw [e] at hv
    rcases hj with rfl | rfl
    · rw [hv] at ht; omega
    · rw [Function.iterate_succ_apply', hv, step_odd _ (by omega)] at ht
      omega
  refine ⟨hle, ?_⟩
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 2 * k := ⟨t - 2 * k, by omega⟩
  rw [Function.iterate_add_apply, climb k k le_rfl] at ht
  have := halving s _ ht
  simp only [Nat.sub_self, pow_zero, mul_one] at this
  rw [show s + 2 * k - 2 * k = s by omega]
  have : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by norm_num)
  omega

end Lane2CollatzC2

theorem OMA.solution : type_of% @OMA.S_mse_2581541_c2.main := Lane2CollatzC2.edition_thm
