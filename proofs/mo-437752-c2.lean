import OMAStatements.S_mo_437752_c2
import Mathlib

/-!
If neither prime factor is `3`, then `2pq` is `1` or `2` modulo `3`, so `3` divides `2pq - 1` or `2pq + 1`, which exceed `3`.
-/

namespace SemiprimeProof

open OMA.S_mo_437752_c2

lemma mod3 (p : ℕ) (hp : p.Prime) (h3 : p ≠ 3) : p % 3 = 1 ∨ p % 3 = 2 := by
  have : p % 3 ≠ 0 := by
    intro h
    have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
    rcases hp.eq_one_or_self_of_dvd 3 hd with h' | h' <;> omega
  omega

lemma three (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h : TwinCentre (p * q)) : p = 3 ∨ q = 3 := by
  by_contra hc
  push Not at hc
  have h2p := hp.two_le
  have h2q := hq.two_le
  set m := 2 * (p * q) with hm
  have hm8 : 8 ≤ m := by
    have : 4 ≤ p * q := Nat.mul_le_mul h2p h2q
    omega
  have hmod : m % 3 = 1 ∨ m % 3 = 2 := by
    rcases mod3 p hp hc.1 with h1 | h1 <;> rcases mod3 q hq hc.2 with h2 | h2 <;>
      simp [hm, Nat.mul_mod, h1, h2]
  obtain ⟨h1, h2⟩ := h
  rw [← hm] at h1 h2
  rcases hmod with h0 | h0
  · have hd : 3 ∣ m - 1 := Nat.dvd_of_mod_eq_zero (by omega)
    rcases h1.eq_one_or_self_of_dvd 3 hd with h' | h' <;> omega
  · have hd : 3 ∣ m + 1 := Nat.dvd_of_mod_eq_zero (by omega)
    rcases h2.eq_one_or_self_of_dvd 3 hd with h' | h' <;> omega

lemma equiv (n : ℕ) (hn : IsSemiprime n) :
    TwinCentre n ↔ ∃ r : ℕ, r.Prime ∧ n = 3 * r ∧ (6 * r - 1).Prime ∧ (6 * r + 1).Prime := by
  obtain ⟨p, q, hp, hq, rfl⟩ := hn
  constructor
  · intro h
    rcases three p q hp hq h with h3 | h3
    · subst h3
      refine ⟨q, hq, rfl, ?_, ?_⟩
      · have := h.1; rwa [show 2 * (3 * q) - 1 = 6 * q - 1 by ring_nf] at this
      · have := h.2; rwa [show 2 * (3 * q) + 1 = 6 * q + 1 by ring] at this
    · subst h3
      refine ⟨p, hp, mul_comm _ _, ?_, ?_⟩
      · have := h.1; rwa [show 2 * (p * 3) - 1 = 6 * p - 1 by ring_nf] at this
      · have := h.2; rwa [show 2 * (p * 3) + 1 = 6 * p + 1 by ring] at this
  · rintro ⟨r, _, hr, h1, h2⟩
    rw [hr]
    refine ⟨?_, ?_⟩
    · rwa [show 2 * (3 * r) - 1 = 6 * r - 1 by ring_nf]
    · rwa [show 2 * (3 * r) + 1 = 6 * r + 1 by ring]

end SemiprimeProof

open OMA.S_mo_437752_c2 SemiprimeProof in
theorem OMA.solution : type_of% @OMA.S_mo_437752_c2.main := by
  classical
  refine ⟨equiv, fun x => ?_⟩
  symm
  refine Finset.card_nbij' (fun r => 3 * r) (fun n => n / 3) ?_ ?_ ?_ ?_
  · intro r hr
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hr ⊢
    obtain ⟨hrx, hr, h1, h2⟩ := hr
    have hsemi : IsSemiprime (3 * r) := ⟨3, r, Nat.prime_three, hr, rfl⟩
    refine ⟨by omega, hsemi, (equiv _ hsemi).mpr ⟨r, hr, rfl, h1, h2⟩⟩
  · intro n hn
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hn ⊢
    obtain ⟨hnx, hs, ht⟩ := hn
    obtain ⟨r, hr, rfl, h1, h2⟩ := (equiv n hs).mp ht
    rw [Nat.mul_div_cancel_left r (by norm_num)]
    refine ⟨by omega, hr, h1, h2⟩
  · intro r _
    simp
  · intro n hn
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hn
    obtain ⟨_, hs, ht⟩ := hn
    obtain ⟨r, _, rfl, _, _⟩ := (equiv _ hs).mp ht
    simp
