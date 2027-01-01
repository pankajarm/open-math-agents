import OMAStatements.S_mo_316151_c2
import Mathlib

namespace W4_316151

open OMA.S_mo_316151_c2

lemma mem_facts {k p : ℕ} (hk : 0 < k) (h : p ∈ ordSet k) :
    p ∈ (2 ^ k - 1).primeFactors ∧ k + 1 ≤ p := by
  obtain ⟨hp, ho⟩ := h
  have : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    rw [h0, orderOf_eq_zero_iff'.mpr] at ho
    · omega
    · intro n hn h
      rw [zero_pow (by omega)] at h
      exact zero_ne_one h
  have hpow : (2 : ZMod p) ^ k = 1 := by rw [← ho]; exact pow_orderOf_eq_one _
  have hdvd : p ∣ 2 ^ k - 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    push_cast [this]
    rw [hpow, sub_self]
  have hne : 2 ^ k - 1 ≠ 0 := by
    have : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega
  refine ⟨Nat.mem_primeFactors.mpr ⟨hp, hdvd, hne⟩, ?_⟩
  have hk1 : k ∣ p - 1 := by rw [← ho]; exact ZMod.orderOf_dvd_card_sub_one h2
  have hp2 := hp.two_le
  have := Nat.le_of_dvd (by omega) hk1
  omega

lemma set_eq (k : ℕ) (hk : 0 < k) :
    ordSet k = ↑((2 ^ k - 1).primeFactors.filter (fun p => orderOf (2 : ZMod p) = k)) := by
  ext p
  simp only [Finset.coe_filter, Set.mem_ofPred_eq]
  constructor
  · intro h
    exact ⟨(mem_facts hk h).1, h.2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨Nat.prime_of_mem_primeFactors h1, h2⟩

end W4_316151

open OMA.S_mo_316151_c2 W4_316151 in
theorem OMA.solution : type_of% @OMA.S_mo_316151_c2.main := by
  intro k hk
  set S := (2 ^ k - 1).primeFactors.filter (fun p => orderOf (2 : ZMod p) = k) with hS
  have heq := set_eq k hk
  have hn : (ordSet k).ncard = S.card := by rw [heq, Set.ncard_coe_finset]
  have hsub : S ⊆ (2 ^ k - 1).primeFactors := Finset.filter_subset _ _
  have hbig : (k + 1) ^ S.card < 2 ^ k := by
    have h1 : (k + 1) ^ S.card ≤ ∏ p ∈ S, p := by
      apply Finset.pow_card_le_prod
      intro p hp
      have : p ∈ ordSet k := by rw [heq]; exact hp
      exact (mem_facts hk this).2
    have h2 : ∏ p ∈ S, p ∣ 2 ^ k - 1 :=
      (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd _)
    have hpos : 0 < 2 ^ k - 1 := by
      have : 2 ≤ 2 ^ k := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      omega
    have h3 := Nat.le_of_dvd hpos h2
    have : 0 < 2 ^ k := by positivity
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [heq]; exact S.finite_toSet
  · rw [heq]; exact_mod_cast hsub
  · rw [hn]; exact hbig
  · rw [hn]
    by_contra hc
    push Not at hc
    have : 2 ^ k ≤ (k + 1) ^ S.card :=
      (Nat.pow_le_pow_right (by norm_num) hc).trans (Nat.pow_le_pow_left (by omega) _)
    omega
  · rw [hn]; exact Finset.card_le_card hsub
