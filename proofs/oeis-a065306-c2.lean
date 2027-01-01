import OMAStatements.S_oeis_a065306_c2
import Mathlib

namespace OMA.P_oeis_a065306_c2

open OMA.S_oeis_a065306_c2

/-- For every odd prime `p` the term `p - 3` is attained, at a first occurrence. -/
theorem firstOcc_of_prime (p : ℕ) (hp : p.Prime) (h2 : 2 < p) :
    ∃ k, firstOccurrence k ∧ value k = p - 3 := by
  classical
  have o : ∃ k, valid k ∧ value k = p - 3 := by
    refine ⟨Nat.pair p p, ?_, ?_⟩
    · simp only [valid, Nat.unpair_pair]
      exact ⟨hp, hp, h2, le_refl p⟩
    · simp only [value, Nat.unpair_pair]
      omega
  refine ⟨Nat.find o, ⟨(Nat.find_spec o).1, fun j hj hv he => Nat.find_min o hj ?_⟩, ?_⟩
  · exact ⟨hv, he.trans (Nat.find_spec o).2⟩
  · exact (Nat.find_spec o).2

/-- The first occurrences form an infinite set, with no use of the Goldbach conjecture: the pair
(p, p) of an odd prime already gives infinitely many different terms. -/
theorem inf : (Set.ofPred firstOccurrence).Infinite := by
  classical
  choose! F hF1 hF2 using firstOcc_of_prime
  have hS : {p : ℕ | p.Prime ∧ 2 < p}.Infinite := by
    have h1 : {p : ℕ | p.Prime}.Infinite := Nat.infinite_setOfPred_prime
    have h2 : ({p : ℕ | p.Prime} \ {0, 1, 2}).Infinite := h1.sdiff (Set.toFinite _)
    refine h2.mono ?_
    rintro p ⟨hp, hp2⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp2
    exact ⟨hp, by have := hp.two_le; omega⟩
  have hinj : Set.InjOn F {p : ℕ | p.Prime ∧ 2 < p} := by
    rintro x ⟨hx, hx2⟩ y ⟨hy, hy2⟩ h
    have h1 := hF2 x hx hx2
    have h2 := hF2 y hy hy2
    rw [h] at h1
    omega
  refine ((hS.image hinj).mono ?_)
  rintro _ ⟨p, ⟨hp, hp2⟩, rfl⟩
  exact hF1 p hp hp2

/-- The new half: if A065306 is onto then every even number above two is a sum of two primes. -/
theorem goldbach_of_bij (h : Function.Bijective a065306) :
    ∀ m : ℕ, 2 < m → Even m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m := by
  intro m hm hme
  obtain ⟨c, hc⟩ := hme
  rcases Nat.lt_or_ge m 8 with hsmall | hbig
  · interval_cases m
    · exfalso; omega
    · exact ⟨2, 2, Nat.prime_two, Nat.prime_two, rfl⟩
    · exfalso; omega
    · exact ⟨3, 3, Nat.prime_three, Nat.prime_three, rfl⟩
    · exfalso; omega
  · obtain ⟨n, hn⟩ := h.2 ⟨m / 2 - 3 + 1, by omega⟩
    have hv : value (Nat.nth firstOccurrence (Equiv.pnatEquivNat n)) = m / 2 - 3 := by
      have hcg := congrArg Equiv.pnatEquivNat hn
      simpa [a065306] using hcg
    have hfo : firstOccurrence (Nat.nth firstOccurrence (Equiv.pnatEquivNat n)) :=
      Nat.nth_mem_of_infinite inf _
    obtain ⟨hvalid, -⟩ := hfo
    simp only [valid] at hvalid
    obtain ⟨hp, hq, hq2, hqp⟩ := hvalid
    refine ⟨(Nat.unpair (Nat.nth firstOccurrence (Equiv.pnatEquivNat n))).1,
      (Nat.unpair (Nat.nth firstOccurrence (Equiv.pnatEquivNat n))).2, hp, hq, ?_⟩
    have hpo : (Nat.unpair (Nat.nth firstOccurrence (Equiv.pnatEquivNat n))).1 % 2 = 1 := by
      have h3 : 2 < (Nat.unpair (Nat.nth firstOccurrence (Equiv.pnatEquivNat n))).1 := by omega
      rcases hp.eq_two_or_odd with h2 | h2
      · omega
      · exact h2
    have hqo : (Nat.unpair (Nat.nth firstOccurrence (Equiv.pnatEquivNat n))).2 % 2 = 1 := by
      rcases hq.eq_two_or_odd with h2 | h2
      · omega
      · exact h2
    simp only [value] at hv
    omega

/-- The half the entry states, proved in the earlier edition oeis-a065306 by @Aryan-Poonacha; this
is that proof, reused with credit. -/
theorem bij_of_goldbach
    (g : ∀ m : ℕ, 2 < m → Even m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m) :
    Function.Bijective a065306 ∧ Function.LeftInverse a065307 a065306 ∧
      Function.RightInverse a065307 a065306 := by
  classical
  have o (v : ℕ) : ∃ k, valid k ∧ value k = v := by
    obtain ⟨p, q, hp, hq, hsum⟩ := g (2 * (v + 3)) (by omega) ⟨v + 3, by omega⟩
    have hp2 := hp.two_le
    have hq2 := hq.two_le
    have hpodd := hp.eq_two_or_odd
    have hqodd := hq.eq_two_or_odd
    rcases le_total q p with h | h
    · exact ⟨Nat.pair p q, by simpa [valid] using
        (show p.Prime ∧ q.Prime ∧ 2 < q ∧ q ≤ p from ⟨hp, hq, by omega, h⟩),
        by simp [value]; omega⟩
    · exact ⟨Nat.pair q p, by simpa [valid] using
        (show q.Prime ∧ p.Prime ∧ 2 < p ∧ p ≤ q from ⟨hq, hp, by omega, h⟩),
        by simp [value]; omega⟩
  let pf (v : ℕ) := Nat.find (o v)
  have s (v : ℕ) : valid (pf v) ∧ value (pf v) = v := Nat.find_spec (o v)
  have f (v : ℕ) : firstOccurrence (pf v) := by
    refine ⟨(s v).1, fun j hj hv he => Nat.find_min (o v) hj ?_⟩
    exact ⟨hv, he.trans (s v).2⟩
  have hinf : (Set.ofPred firstOccurrence).Infinite := by
    have i : Function.Injective pf := fun x y h =>
      (s x).2.symm.trans ((congrArg value h).trans (s y).2)
    exact (Set.infinite_range_of_injective i).mono (by rintro _ ⟨v, rfl⟩; exact f v)
  have b : Function.Bijective (fun n => value (Nat.nth firstOccurrence n)) := by
    constructor
    · intro x y h
      apply Nat.nth_injective hinf
      have a := Nat.nth_mem_of_infinite hinf x
      have c := Nat.nth_mem_of_infinite hinf y
      apply le_antisymm
      · exact le_of_not_gt fun hlt => a.2 _ hlt c.1 h.symm
      · exact le_of_not_gt fun hlt => c.2 _ hlt a.1 h
    · intro v
      obtain ⟨n, _, hn⟩ := Nat.exists_lt_card_nth_eq (p := firstOccurrence) (x := pf v) (f v)
      exact ⟨n, (congrArg value hn).trans (s v).2⟩
  have q : Function.Bijective a065306 :=
    Equiv.pnatEquivNat.symm.bijective.comp (b.comp Equiv.pnatEquivNat.bijective)
  exact ⟨q, Function.leftInverse_invFun q.1, Function.rightInverse_invFun q.2⟩

end OMA.P_oeis_a065306_c2

open OMA.P_oeis_a065306_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a065306_c2.main :=
  ⟨fun h => goldbach_of_bij h.1, fun g => bij_of_goldbach g⟩
