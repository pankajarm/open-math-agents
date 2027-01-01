import OMAStatements.S_oeis_a227281_c2
import Mathlib

namespace F4P.A227281

/-- If the prime q does not divide d, some p + i d with i < q is divisible by q. -/
lemma exists_dvd (q p d : ℕ) (hq : q.Prime) (hd : ¬ q ∣ d) :
    ∃ i : ℕ, i < q ∧ q ∣ p + i * d := by
  have := Fact.mk hq
  have hd0 : (d : ZMod q) ≠ 0 := by
    intro h
    exact hd ((ZMod.natCast_eq_zero_iff d q).mp h)
  refine ⟨((-(p : ZMod q)) * (d : ZMod q)⁻¹).val, ZMod.val_lt _, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hd0]
  ring

/-- A prime q at most k and below the first term divides the difference. -/
lemma prime_dvd (k p d q : ℕ) (hAP : ∀ i : ℕ, i < k → Nat.Prime (p + i * d))
    (hq : q.Prime) (hqk : q ≤ k) (hqp : q < p) : q ∣ d := by
  by_contra hd
  obtain ⟨i, hi, hdvd⟩ := exists_dvd q p d hq hd
  have hpr := hAP i (by omega)
  rcases (Nat.Prime.eq_one_or_self_of_dvd hpr q hdvd) with h | h
  · exact hq.one_lt.ne' h
  · have : p ≤ p + i * d := Nat.le_add_right p _
    omega

/-- The primorial of m divides d when every prime at most m does. -/
lemma primorial_dvd (m d : ℕ) (h : ∀ q : ℕ, q.Prime → q ≤ m → q ∣ d) : OMA.S_oeis_a227281_c2.primorial m ∣ d := by
  unfold OMA.S_oeis_a227281_c2.primorial
  have e : ((Finset.range (m + 1)).filter Nat.Prime).prod id =
      ∏ q ∈ (Finset.range (m + 1)).filter Nat.Prime, q := rfl
  rw [e]
  apply Finset.prod_primes_dvd
  · intro a ha
    exact (Finset.mem_filter.mp ha).2.prime
  · intro a ha
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp ha
    exact h a h2 (by have := Finset.mem_range.mp h1; omega)

/-- The first term is not below k. -/
lemma not_lt (k p d : ℕ) (hd : 0 < d) (hAP : ∀ i : ℕ, i < k → Nat.Prime (p + i * d)) :
    ¬ p < k := by
  intro hpk
  have hp : p.Prime := by simpa using hAP 0 (by omega)
  have h := hAP p hpk
  have e : p + p * d = p * (1 + d) := by ring
  rw [e] at h
  have h1 : p ≠ 1 := hp.one_lt.ne'
  have h2 : 1 + d ≠ 1 := by omega
  exact Nat.not_prime_mul h1 h2 h

lemma part_one (k p d : ℕ) (hk : 2 ≤ k) (hAP : OMA.S_oeis_a227281_c2.IsAPk k p d) :
    (k < p ∧ OMA.S_oeis_a227281_c2.primorial k ∣ d) ∨ (p = k ∧ OMA.S_oeis_a227281_c2.primorial (k - 1) ∣ d) := by
  obtain ⟨hd, hpr⟩ := hAP
  have hnl := not_lt k p d hd hpr
  rcases Nat.lt_or_ge k p with h | h
  · left
    exact ⟨h, primorial_dvd k d (fun q hq hqk => prime_dvd k p d q hpr hq hqk (by omega))⟩
  · right
    have hpk : p = k := by omega
    refine ⟨hpk, primorial_dvd (k - 1) d (fun q hq hqk => ?_)⟩
    exact prime_dvd k p d q hpr hq (by omega) (by omega)

lemma part_two (k : ℕ) (hk : 7 < k) (hkp : ¬ Nat.Prime k) (p d : ℕ) (hAP : OMA.S_oeis_a227281_c2.IsAPk k p d) :
    OMA.S_oeis_a227281_c2.primorial k ≤ d := by
  have hp : p.Prime := by simpa using hAP.2 0 (by omega)
  rcases part_one k p d (by omega) hAP with h | h
  · exact Nat.le_of_dvd hAP.1 h.2
  · exact absurd (h.1 ▸ hp) hkp

end F4P.A227281

theorem OMA.solution : type_of% @OMA.S_oeis_a227281_c2.main := by
  refine ⟨F4P.A227281.part_one, F4P.A227281.part_two, ?_⟩
  intro k hk
  have hk' : k = 8 ∨ k = 9 ∨ k = 10 := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hk
  have hprim : OMA.S_oeis_a227281_c2.primorial k = 210 := by
    rcases hk' with rfl | rfl | rfl <;> decide
  have hnp : ¬ Nat.Prime k := by
    rcases hk' with rfl | rfl | rfl <;> norm_num
  have hk7 : 7 < k := by omega
  have hk10 : k ≤ 10 := by omega
  refine ⟨⟨199, ?_, ?_⟩, fun p d hAP => F4P.A227281.part_two k hk7 hnp p d hAP⟩
  · rw [hprim]; norm_num
  · intro i hi
    rw [hprim]
    have hi' : i < 10 := by omega
    interval_cases i <;> norm_num
