import OMAStatements.S_oeis_a260408
import Mathlib

namespace OMA.W262

theorem sum_le_prod (s : Finset ℕ) (h : ∀ a ∈ s, 2 ≤ a) :
    (∑ a ∈ s, a) ≤ ∏ a ∈ s, a ∧ 1 ≤ ∏ a ∈ s, a ∧ (s.Nonempty → 2 ≤ ∑ a ∈ s, a) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have hx2 : 2 ≤ x := h x (Finset.mem_insert_self x s)
    obtain ⟨h1, h2, h3⟩ := ih (fun a ha => h a (Finset.mem_insert_of_mem ha))
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    refine ⟨?_, by nlinarith, fun _ => by omega⟩
    rcases s.eq_empty_or_nonempty with he | hne
    · subst he; simp
    · have := h3 hne
      nlinarith

theorem key (n : ℕ) (hn : 2 ≤ n) (hp : ¬ n.Prime) :
    (∑ p ∈ n.primeFactors, p) ≤ ∑ p ∈ n.primeFactors, n / p := by
  set q := n.minFac with hq
  have hqp : q.Prime := Nat.minFac_prime (by omega)
  have hqd : q ∣ n := Nat.minFac_dvd n
  obtain ⟨m, hm⟩ := hqd
  have hmem : q ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨hqp, ⟨m, hm⟩, by omega⟩
  have hm2 : 2 ≤ m := by
    rcases Nat.lt_or_ge m 2 with h | h
    · interval_cases m
      · omega
      · rw [mul_one] at hm; rw [hm] at hp; exact absurd hqp hp
    · exact h
  have hq2 := hqp.two_le
  have hnq : n / q = m := by rw [hm]; exact Nat.mul_div_cancel_left m (by omega)
  rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem, hnq]
  rcases (n.primeFactors.erase q).eq_empty_or_nonempty with he | hne
  · rw [he]
    simp only [Finset.sum_empty, add_zero]
    obtain ⟨r, hr, hrm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
    have hrn : r ∈ n.primeFactors :=
      Nat.mem_primeFactors.2 ⟨hr, hm ▸ Dvd.dvd.mul_left hrm q, by omega⟩
    have : r = q := by
      by_contra hne
      have : r ∈ n.primeFactors.erase q := Finset.mem_erase.2 ⟨hne, hrn⟩
      rw [he] at this; simp at this
    subst this
    exact Nat.le_of_dvd (by omega) hrm
  · have hall : ∀ p ∈ n.primeFactors.erase q, p.Prime ∧ p ∣ m ∧ p ≠ q := by
      intro p hp
      obtain ⟨hpq, hpn⟩ := Finset.mem_erase.1 hp
      have hpp := Nat.prime_of_mem_primeFactors hpn
      have hpd := Nat.dvd_of_mem_primeFactors hpn
      refine ⟨hpp, ?_, hpq⟩
      rw [hm] at hpd
      rcases (Nat.Prime.dvd_mul hpp).1 hpd with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hpp hqp).1 h) hpq
      · exact h
    have hprod : (∏ p ∈ n.primeFactors.erase q, p) ∣ m :=
      Finset.prod_primes_dvd m (fun a ha => (hall a ha).1.prime) (fun a ha => (hall a ha).2.1)
    have h1 := (sum_le_prod (n.primeFactors.erase q) (fun a ha => (hall a ha).1.two_le)).1
    have h2 := Nat.le_of_dvd (by omega) hprod
    obtain ⟨p0, hp0⟩ := hne
    have hp0' := hall p0 hp0
    have h3 : q ≤ n / p0 := by
      have hpd : p0 ∣ m := hp0'.2.1
      obtain ⟨k, hk⟩ := hpd
      have : n / p0 = q * k := by
        rw [hm, hk, show q * (p0 * k) = p0 * (q * k) by ring]
        exact Nat.mul_div_cancel_left _ hp0'.1.pos
      rw [this]
      have : k ≠ 0 := by rintro rfl; simp at hk; omega
      exact Nat.le_mul_of_pos_right q (Nat.pos_of_ne_zero this)
    have h4 : n / p0 ≤ ∑ p ∈ n.primeFactors.erase q, n / p :=
      Finset.single_le_sum (f := fun p => n / p) (fun _ _ => Nat.zero_le _) hp0
    omega

end OMA.W262

theorem OMA.solution : type_of% @OMA.S_oeis_a260408.main := by
  intro x y ⟨hx1, hxy, hsum, hne⟩
  unfold OMA.S_oeis_a260408.primeSum OMA.S_oeis_a260408.inverseSum at hsum hne
  by_cases hx : x.Prime <;> by_cases hy : y.Prime
  · exfalso
    rw [hx.primeFactors, hy.primeFactors] at hsum
    simp only [Finset.sum_singleton, Nat.div_self hx.pos, Nat.div_self hy.pos] at hsum
    omega
  · simp [hx, hy]
  · simp [hx, hy]
  · exfalso
    have h1 := OMA.W262.key x (by omega) hx
    have h2 := OMA.W262.key y (by omega) hy
    omega
