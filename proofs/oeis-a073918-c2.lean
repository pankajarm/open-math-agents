import OMAStatements.S_oeis_a073918_c2
import Mathlib.Data.Nat.Prime.Defs

open OMA.S_oeis_a073918_c2

private theorem allFactors (m x : Nat) (hm : 0 < m) (hs : sf m)
    (h : ∀ p ≤ m, Nat.Prime p → p ∣ x) : m ∣ x := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hm1 : m = 1
    · rw [hm1]
      exact Nat.one_dvd x
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hm1
    have hpdiv := h p (Nat.le_of_dvd hm hd) hp
    obtain ⟨t,rfl⟩ := hd
    have ht : 0 < t := by
      cases t with
      | zero => simp at hm
      | succ t => omega
    have hlt : t < p*t := by
      simpa using (Nat.mul_lt_mul_of_pos_right hp.one_lt ht)
    have hdt : t ∣ p*t := Nat.dvd_mul_left t p
    have hst : sf t := fun q hq hdq => hs q hq (Nat.dvd_trans hdq hdt)
    have htt := ih t hlt ht hst (fun q hq => h q (Nat.le_trans hq hlt.le))
    obtain ⟨z,hz⟩ := htt
    rw [hz] at hpdiv ⊢
    rcases hp.dvd_mul.mp hpdiv with hpt | hpz
    · obtain ⟨u,hu⟩ := hpt
      exfalso
      apply hs p hp
      exact ⟨u, by rw [hu, Nat.mul_assoc]⟩
    · obtain ⟨u,hu⟩ := hpz
      exact ⟨u, by rw [hu, ← Nat.mul_assoc, Nat.mul_comm t p]⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a073918_c2.main := by
  intro a ha
  constructor
  · intro k
    exact (ha k).1.2.1 2 Nat.prime_two
  · intro hc m hm
    constructor
    · rintro ⟨K,hK⟩ p hp hd
      exact (ha (K+1)).1.2.1 p hp (Nat.dvd_trans hd (hK (K+1) (by omega)))
    · intro hs
      obtain ⟨K,hK⟩ := hc m
      exact ⟨K,fun k hk => allFactors m (a k - 1) hm hs (hK k hk)⟩
