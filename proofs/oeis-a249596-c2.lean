import OMAStatements.S_oeis_a249596_c2
import Mathlib

/-!
Proof outline. Write n = k + 1 and N = 2k + 1 = 2n - 1. For m > 0 with 2^L ≤ m < 2^(L+1) the
rotation of m is 2m - 2^(L+1) + 1, so m = n * rotate m says N m + n = n 2^(L+1) (`rot_iff`).
As N and n are coprime, N then divides 2^(L+1) - 1, so L + 1 is at least the order d of 2 modulo
N, and m = n (2^(L+1) - 1)/N ≥ n (2^d - 1)/N (`lower`). Conversely M = n (2^d - 1)/N lies in
[2^(d-1), 2^d), so its L + 1 is d and it satisfies the equation. Hence the least solution is
n * A165781(n - 1).
-/

namespace OMA.P_oeis_a249596_c2
open OMA.S_oeis_a249596_c2

lemma cop (k : ℕ) : Nat.Coprime (2 * k + 1) (k + 1) := by
  rw [← Nat.isCoprime_iff_coprime]
  exact ⟨-1, 2, by push_cast; ring⟩

lemma cop2 (k : ℕ) : Nat.Coprime 2 (2 * k + 1) := by
  rw [← Nat.isCoprime_iff_coprime]
  exact ⟨-(k : ℤ), 1, by push_cast; ring⟩

lemma per_ne (k : ℕ) : {d : ℕ | 0 < d ∧ 2 * k + 1 ∣ 2 ^ d - 1}.Nonempty := by
  have h := Nat.ModEq.pow_totient (cop2 k)
  exact ⟨Nat.totient (2 * k + 1), Nat.totient_pos.2 (by omega),
    (Nat.modEq_iff_dvd' Nat.one_le_two_pow).1 h.symm⟩

lemma per_spec (k : ℕ) : 0 < period k ∧ 2 * k + 1 ∣ 2 ^ period k - 1 :=
  Nat.sInf_mem (per_ne k)

lemma per_min (k d : ℕ) (hd : 0 < d) (h : 2 * k + 1 ∣ 2 ^ d - 1) : period k ≤ d :=
  Nat.sInf_le ⟨hd, h⟩

/-- The equation m = n * rotate m in terms of the number of binary digits of m. -/
lemma rot_iff (k m : ℕ) (hm : 0 < m) :
    m = (k + 1) * rotate m ↔ (2 * k + 1) * m + (k + 1) = (k + 1) * 2 ^ (Nat.log 2 m + 1) := by
  unfold rotate
  have h1 : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 (by omega)
  rw [pow_succ]
  generalize 2 ^ Nat.log 2 m = P at *
  obtain ⟨e, rfl⟩ : ∃ e, m = P + e := ⟨m - P, by omega⟩
  rw [Nat.add_sub_cancel_left]
  constructor <;> intro h <;> nlinarith

/-- Every solution is at least n * K, where N * K = 2^d - 1 and d is the order of 2 modulo N. -/
lemma lower (k K c : ℕ) (hc : period k = c + 1) (hK : 2 ^ (c + 1) = (2 * k + 1) * K + 1)
    (m : ℕ) (hm : 0 < m) (h : m = (k + 1) * rotate m) : (k + 1) * K ≤ m := by
  have e := (rot_iff k m hm).1 h
  obtain ⟨T, hT⟩ : ∃ T, 2 ^ (Nat.log 2 m + 1) = T + 1 :=
    ⟨2 ^ (Nat.log 2 m + 1) - 1, by have := @Nat.one_le_two_pow (Nat.log 2 m + 1); omega⟩
  rw [hT] at e
  have hdiv : 2 * k + 1 ∣ (k + 1) * T := ⟨m, by linarith⟩
  have hdT : 2 * k + 1 ∣ 2 ^ (Nat.log 2 m + 1) - 1 := by
    rw [hT, Nat.add_sub_cancel]
    exact (cop k).dvd_of_dvd_mul_left hdiv
  have hle : c + 1 ≤ Nat.log 2 m + 1 := by
    rw [← hc]
    exact per_min k _ (by omega) hdT
  have hp : 2 ^ (c + 1) ≤ T + 1 := by
    rw [← hT]
    exact Nat.pow_le_pow_right (by norm_num) hle
  rw [hK] at hp
  have h5 : (2 * k + 1) * ((k + 1) * K) ≤ (2 * k + 1) * m := by nlinarith
  exact Nat.le_of_mul_le_mul_left h5 (by omega)

theorem main' : ∀ n : ℕ, 1 ≤ n → a249596 n = n * a165781 (n - 1) := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  obtain ⟨hd0, K, hK⟩ := per_spec k
  obtain ⟨c, hc⟩ : ∃ c, period k = c + 1 := ⟨period k - 1, by omega⟩
  rw [hc] at hK
  have hpow : 1 ≤ 2 ^ (c + 1) := Nat.one_le_two_pow
  have hK' : 2 ^ (c + 1) = (2 * k + 1) * K + 1 := by omega
  have h2 : 2 ≤ 2 ^ (c + 1) := by
    rw [pow_succ]
    have := @Nat.one_le_two_pow c
    omega
  have hKpos : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · rw [h] at hK'
      omega
    · exact h
  have ha : a165781 k = K := by
    unfold a165781
    rw [hc, hK]
    exact Nat.mul_div_cancel_left K (by omega)
  rw [ha]
  have hM0 : 0 < (k + 1) * K := Nat.mul_pos (by omega) hKpos
  have hK2 : 2 ^ c * 2 = (2 * k + 1) * K + 1 := by rw [← pow_succ]; exact hK'
  have hlog : Nat.log 2 ((k + 1) * K) = c := by
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · nlinarith
    · rw [pow_succ]
      nlinarith
  have hmem : (k + 1) * K ∈ {m : ℕ | 0 < m ∧ m = (k + 1) * rotate m} := by
    refine ⟨hM0, (rot_iff k _ hM0).2 ?_⟩
    rw [hlog, hK']
    ring
  have hlow := Nat.sInf_mem (⟨_, hmem⟩ : {m : ℕ | 0 < m ∧ m = (k + 1) * rotate m}.Nonempty)
  exact le_antisymm (Nat.sInf_le hmem) (lower k K c hc hK' _ hlow.1 hlow.2)

end OMA.P_oeis_a249596_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a249596_c2.main :=
  OMA.P_oeis_a249596_c2.main'
