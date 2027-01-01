import OMAStatements.S_oeis_a289997_c2
import Mathlib

/-!
The defect sigma(k) + phi(k) - 2k equals the sum of d - phi(d) over the proper divisors d of k:
split both the divisor sum and Nat.sum_totient at d = k. Every term is nonnegative, and a proper
divisor d >= 2 makes one term positive, which gives the inequality and the equality case. A prime has
divisors 1 and p only, so its defect is zero and it is fixed; a composite with an even step therefore
gains at least one, and an orbit of such steps grows past every bound.
-/

namespace OMAproof289997

open Finset OMA.S_oeis_a289997_c2

private lemma sum_id (k : ℕ) : k.divisors.sum id = ∑ x ∈ k.divisors, x := rfl

private lemma sigma_split {k : ℕ} (hk : 1 ≤ k) :
    k.divisors.sum id = k + ∑ d ∈ k.divisors.erase k, d := by
  have hmem : k ∈ k.divisors := Nat.mem_divisors_self k (by omega)
  have := Finset.sum_erase_add k.divisors (f := id) hmem
  simp only [id] at this ⊢
  omega

private lemma totient_split {k : ℕ} (hk : 1 ≤ k) :
    Nat.totient k + ∑ d ∈ k.divisors.erase k, Nat.totient d = k := by
  have hmem : k ∈ k.divisors := Nat.mem_divisors_self k (by omega)
  have h1 := Finset.sum_erase_add k.divisors (f := Nat.totient) hmem
  have h2 : ∑ m ∈ k.divisors, Nat.totient m = k := by simpa using Nat.sum_totient k
  omega

private lemma totient_sum_le (k : ℕ) :
    ∑ d ∈ k.divisors.erase k, Nat.totient d ≤ ∑ d ∈ k.divisors.erase k, d :=
  Finset.sum_le_sum fun d _ => Nat.totient_le d

private lemma two_mul_le {k : ℕ} (hk : 1 ≤ k) :
    2 * k ≤ k.divisors.sum id + Nat.totient k := by
  have h1 := sigma_split hk
  have h2 := totient_split hk
  have h3 := totient_sum_le k
  omega

private lemma eq_iff {k : ℕ} (hk : 1 ≤ k) :
    k.divisors.sum id + Nat.totient k = 2 * k ↔ (k = 1 ∨ k.Prime) := by
  constructor
  · intro heq
    by_contra hcon
    push_neg at hcon
    obtain ⟨hne, hnp⟩ := hcon
    have hk2 : 2 ≤ k := by omega
    obtain ⟨d, hdvd, hd2, hdlt⟩ := Nat.exists_dvd_of_not_prime2 hk2 hnp
    have hdmem : d ∈ k.divisors.erase k :=
      Finset.mem_erase.mpr ⟨by omega, Nat.mem_divisors.mpr ⟨hdvd, by omega⟩⟩
    have hstrict : ∑ x ∈ k.divisors.erase k, Nat.totient x
        < ∑ x ∈ k.divisors.erase k, x :=
      Finset.sum_lt_sum (fun i _ => Nat.totient_le i) ⟨d, hdmem, Nat.totient_lt d hd2⟩
    have h1 := sigma_split hk
    have h2 := totient_split hk
    omega
  · intro h
    rcases h with h | h
    · subst h; simp
    · have hd : k.divisors = {1, k} := h.divisors
      have h1 : k.divisors.sum id = 1 + k := by
        rw [hd]; simp [h.one_lt.ne]
      have h2 : Nat.totient k = k - 1 := Nat.totient_prime h
      have := h.two_le
      omega

private lemma prime_fixed {p : ℕ} (hp : p.Prime) : g p = p := by
  have hd : p.divisors = {1, p} := hp.divisors
  have h1 : p.divisors.sum id = 1 + p := by rw [hd]; simp [hp.one_lt.ne]
  have h2 : Nat.totient p = p - 1 := Nat.totient_prime hp
  have h3 := hp.two_le
  have h4 : (∑ x ∈ p.divisors, x) + Nat.totient p = 2 * p := by
    rw [sum_id] at h1; omega
  simp only [g, sum_id, h4]
  omega

private lemma step_gt {k : ℕ} (hk : 2 ≤ k) (hnp : ¬ k.Prime)
    (hev : Even (k.divisors.sum id + Nat.totient k)) : k < g k := by
  have hle := two_mul_le (k := k) (by omega)
  have hne : k.divisors.sum id + Nat.totient k ≠ 2 * k := by
    intro h
    rcases (eq_iff (k := k) (by omega)).mp h with h1 | h1
    · omega
    · exact hnp h1
  obtain ⟨m, hm⟩ := hev
  have : 2 * k + 2 ≤ k.divisors.sum id + Nat.totient k := by omega
  have hg : k + 1 ≤ g k := by
    simp only [g]
    rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
    omega
  omega

end OMAproof289997

open OMAproof289997 OMA.S_oeis_a289997_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a289997_c2.main := by
  refine ⟨fun p hp => prime_fixed hp, fun k hk => two_mul_le hk,
    fun k hk => eq_iff hk, fun k hk hnp hev => step_gt hk hnp hev, ?_⟩
  intro k hk hev hnp B
  have key : ∀ j : ℕ, k + j ≤ Nat.iterate g j k := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hm2 : 2 ≤ Nat.iterate g j k := by omega
      have := step_gt hm2 (hnp j) (hev j)
      rw [Function.iterate_succ_apply']
      omega
  exact ⟨B, by have := key B; omega⟩
