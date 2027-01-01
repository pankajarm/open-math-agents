import OMAStatements.S_mo_219550_c2
import Mathlib

open OMA.S_mo_219550_c2

private lemma step (S : Finset ℕ) (q d : ℕ) (hq : q.Prime) (hS : ∀ p ∈ S, q < p)
    (hc : CoversMod S q) (hd : CommonShift S d) : q ∣ d := by
  by_contra hnd
  have hdq : 0 < d % q := Nat.pos_of_ne_zero (fun h => hnd (Nat.dvd_of_mod_eq_zero h))
  have hlt : d % q < q := Nat.mod_lt _ hq.pos
  obtain ⟨p, hp, hpr⟩ := hc (q - d % q) (by omega) (by omega)
  have hpq := hS p hp
  have hdiv : q ∣ p + d := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, hpr, Nat.sub_add_cancel hlt.le, Nat.mod_self]
  have := (Nat.prime_dvd_prime_iff_eq hq (hd p hp)).mp hdiv
  omega

theorem OMA.solution : type_of% @OMA.S_mo_219550_c2.main := by
  refine ⟨step, ?_, ?_⟩
  · intro S Q d hS hc hd hpos
    have hdvd : primorial Q ∣ d := by
      unfold primorial
      apply Finset.prod_primes_dvd
      · intro a ha
        exact (Finset.mem_filter.mp ha).2.prime
      · intro a ha
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp ha
        have haQ : a ≤ Q := Nat.lt_succ_iff.mp (Finset.mem_range.mp h1)
        exact step S a d h2 (fun p hp => lt_of_le_of_lt haQ (hS p hp)) (hc a h2 haQ) hd
    exact ⟨hdvd, Nat.le_of_dvd hpos hdvd⟩
  · refine ⟨?_, ?_⟩
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> norm_num
    · intro d hd h
      by_contra hlt
      have h5 := h 5 (by simp)
      have h7 := h 7 (by simp)
      interval_cases d <;> revert h5 h7 <;> norm_num
