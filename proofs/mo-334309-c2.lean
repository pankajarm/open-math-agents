import OMAStatements.S_mo_334309_c2
import Mathlib

namespace ThreeSum
open OMA.S_mo_334309_c2

private lemma mem_iff {n p q r : ℕ} : (p, q, r) ∈ threeSums n ↔
    p.Prime ∧ q.Prime ∧ r.Prime ∧ Odd p ∧ Odd q ∧ Odd r ∧ p ≤ q ∧ q ≤ r ∧ p + q + r = n := by
  simp only [threeSums, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨⟨by omega, by omega, by omega⟩, h⟩

/-- Sort three odd primes. -/
private lemma sorted {n p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (op : Odd p) (oq : Odd q)
    (or' : Odd r) (h : p + q + r = n) :
    ∃ t ∈ threeSums n, p = t.1 ∨ p = t.2.1 ∨ p = t.2.2 := by
  have key : ∀ {q r : ℕ}, q.Prime → r.Prime → Odd q → Odd r → p + q + r = n → q ≤ r →
      ∃ t ∈ threeSums n, p = t.1 ∨ p = t.2.1 ∨ p = t.2.2 := by
    intro q r hq hr oq or' h hle
    by_cases h1 : p ≤ q
    · exact ⟨(p, q, r), mem_iff.2 ⟨hp, hq, hr, op, oq, or', h1, hle, h⟩, Or.inl rfl⟩
    · by_cases h2 : p ≤ r
      · exact ⟨(q, p, r), mem_iff.2 ⟨hq, hp, hr, oq, op, or', by omega, h2, by omega⟩, Or.inr (Or.inl rfl)⟩
      · exact ⟨(q, r, p), mem_iff.2 ⟨hq, hr, hp, oq, or', op, hle, by omega, by omega⟩, Or.inr (Or.inr rfl)⟩
  rcases le_total q r with h' | h'
  · exact key hq hr oq or' h h'
  · exact key hr hq or' oq (by omega) h'

private lemma with_prime {n p : ℕ} (hp : p.Prime) (op : Odd p) (hpn : p ≤ n) (h : TwoSum (n - p)) :
    ∃ t ∈ threeSums n, p = t.1 ∨ p = t.2.1 ∨ p = t.2.2 := by
  obtain ⟨q, r, hq, hr, oq, or', hs⟩ := h
  exact sorted hp hq hr op oq or' (by omega)

private lemma two_15 : ¬ (threeSums 15).card ≤ 1 := by
  intro h
  have h1 : (3, 5, 7) ∈ threeSums 15 := mem_iff.2 (by norm_num)
  have h2 : (5, 5, 5) ∈ threeSums 15 := mem_iff.2 (by norm_num)
  have := Finset.card_le_one.1 h _ h1 _ h2
  simp at this

/-- From 13 on, splitting off 3, 5 and 7 cannot give the same 3-sum each time. -/
private lemma not_unique {n : ℕ} (hn : 13 ≤ n) (h3 : TwoSum (n - 3)) (h5 : TwoSum (n - 5)) (h7 : TwoSum (n - 7)) :
    ¬ (threeSums n).card ≤ 1 := by
  intro h
  obtain ⟨t, ht, a⟩ := with_prime (n := n) (by norm_num : Nat.Prime 3) (by decide) (by omega) h3
  obtain ⟨t', ht', b⟩ := with_prime (n := n) (by norm_num : Nat.Prime 5) (by decide) (by omega) h5
  obtain ⟨t'', ht'', c⟩ := with_prime (n := n) (by norm_num : Nat.Prime 7) (by decide) (by omega) h7
  obtain rfl := Finset.card_le_one.1 h _ ht _ ht'
  obtain rfl := Finset.card_le_one.1 h _ ht _ ht''
  obtain ⟨p, q, r⟩ := t
  have hs := (mem_iff.1 ht).2.2.2.2.2.2.2.2
  simp only at a b c
  have : n = 15 := by omega
  subst this
  exact two_15 h

private lemma unique_small : (threeSums 9).card = 1 ∧ (threeSums 11).card = 1 := by
  constructor <;> decide +kernel

private lemma q1 {n : ℕ} (ho : Odd n) (hn : 7 < n) (h : ∀ m, Even m → 6 ≤ m → m ≤ n → TwoSum m) :
    (threeSums n).card = 1 ↔ n = 9 ∨ n = 11 := by
  obtain ⟨k, hk⟩ := ho
  constructor
  · intro hc
    by_contra hne
    have h13 : 13 ≤ n := by omega
    exact not_unique h13 (h _ ⟨k - 1, by omega⟩ (by omega) (by omega)) (h _ ⟨k - 2, by omega⟩ (by omega) (by omega))
      (h _ ⟨k - 3, by omega⟩ (by omega) (by omega)) hc.le
  · rintro (rfl | rfl)
    exacts [unique_small.1, unique_small.2]

/-- Trial division, enough below 1024. -/
private def isP (p : ℕ) : Bool := decide (2 ≤ p) && (List.range 32).all fun m => decide (m < 2) || decide (p < m * m) || decide (p % m ≠ 0)

private lemma isP_prime {p : ℕ} (hp : p < 1024) (h : isP p = true) : p.Prime := by
  simp only [isP, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true] at h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h.1, fun m hm hms hd => ?_⟩
  have h1 : m * m ≤ p := Nat.le_sqrt.1 hms
  have h2 : m < 32 := by nlinarith
  rcases h.2 m h2 with (h3 | h3) | h3
  · omega
  · omega
  · exact h3 (Nat.mod_eq_zero_of_dvd hd)

private lemma table : ∀ k < 502, 3 ≤ k → ∃ p < 100, isP p = true ∧ isP (2 * k - p) = true ∧ p % 2 = 1 ∧ p < 2 * k := by
  decide +kernel

private lemma goldbach_small (m : ℕ) (he : Even m) (h6 : 6 ≤ m) (hm : m ≤ 1001) : TwoSum m := by
  obtain ⟨k, rfl⟩ := he
  obtain ⟨p, hp, h1, h2, h3, h4⟩ := table k (by omega) (by omega)
  exact ⟨p, 2 * k - p, isP_prime (by omega) h1, isP_prime (by omega) h2, Nat.odd_iff.2 h3,
    Nat.odd_iff.2 (by omega), by omega⟩

private lemma mod3 {p : ℕ} (hp : p.Prime) (h : 3 < p) : p % 3 = 1 ∨ p % 3 = 2 := by
  have : ¬ 3 ∣ p := fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 hd
    omega
  omega

private lemma residues (n p q r : ℕ) (h : (p, q, r) ∈ threeSums n) (h3 : 3 < p) :
    (3 ∣ n → p % 3 = q % 3 ∧ q % 3 = r % 3) ∧
      (¬ 3 ∣ n → [p, q, r].countP (fun x => x % 3 = n % 3) = 2) := by
  obtain ⟨hp, hq, hr, -, -, -, h1, h2, hs⟩ := mem_iff.1 h
  have a := mod3 hp h3
  have b := mod3 hq (by omega)
  have c := mod3 hr (by omega)
  refine ⟨fun hd => by omega, fun hd => ?_⟩
  have hn : n % 3 = (p % 3 + q % 3 + r % 3) % 3 := by omega
  have hn0 : n % 3 ≠ 0 := by omega
  rw [hn] at hn0
  simp only [List.countP_cons, List.countP_nil, hn]
  rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;> simp [a, b, c] at hn0 ⊢

private lemma count (l : ℕ) [Fact l.Prime] (a : ZMod l) :
    (Finset.univ.filter fun t : ZMod l × ZMod l × ZMod l =>
        t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧ t.2.2 ≠ 0 ∧ t.1 + t.2.1 + t.2.2 = a).card =
      if a = 0 then (l - 1) * (l - 2) else (l - 1) + (l - 2) ^ 2 := by
  have hl : 2 ≤ l := (Fact.out : l.Prime).two_le
  have e1 : (Finset.univ.filter fun t : ZMod l × ZMod l × ZMod l =>
        t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧ t.2.2 ≠ 0 ∧ t.1 + t.2.1 + t.2.2 = a).card =
      ((Finset.univ.erase (0 : ZMod l)).sigma fun x => Finset.univ \ {0, a - x}).card := by
    refine Finset.card_bij' (fun t _ => ⟨t.1, t.2.1⟩) (fun s _ => (s.1, s.2, a - s.1 - s.2)) ?_ ?_ ?_ ?_
    · rintro ⟨x, y, z⟩ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
      simp only [Finset.mem_sigma, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_sdiff, true_and,
        Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨h.1, h.2.1, fun hy => h.2.2.1 ?_⟩
      have := h.2.2.2
      rw [hy] at this
      linear_combination this
    · rintro ⟨x, y⟩ h
      simp only [Finset.mem_sigma, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_sdiff, true_and,
        Finset.mem_insert, Finset.mem_singleton, not_or] at h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨h.1, h.2.1, fun hz => h.2.2 (by linear_combination -hz), by ring⟩
    · rintro ⟨x, y, z⟩ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
      simp only [Prod.mk.injEq, true_and]
      linear_combination -h.2.2.2
    · rintro ⟨x, y⟩ _
      rfl
  have e2 : ∀ x : ZMod l, (Finset.univ \ {0, a - x} : Finset (ZMod l)).card = if x = a then l - 1 else l - 2 := by
    intro x
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card]
    split_ifs with h
    · simp [h]
    · rw [Finset.card_pair (fun h0 => h (sub_eq_zero.1 h0.symm).symm)]
  have e3 : (Finset.univ.erase (0 : ZMod l)).card = l - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  rw [e1, Finset.card_sigma, Finset.sum_congr rfl fun x _ => e2 x]
  split_ifs with ha
  · rw [Finset.sum_congr rfl (g := fun _ => l - 2), Finset.sum_const, e3, smul_eq_mul]
    intro x hx
    rw [if_neg]
    rw [ha]
    exact Finset.ne_of_mem_erase hx
  · have hm : a ∈ Finset.univ.erase (0 : ZMod l) := Finset.mem_erase.2 ⟨ha, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hm, if_pos rfl, Finset.sum_congr rfl (g := fun _ => l - 2), Finset.sum_const,
      Finset.card_erase_of_mem hm, e3, smul_eq_mul, sq]
    · rfl
    · intro x hx
      rw [if_neg (Finset.ne_of_mem_erase hx)]

end ThreeSum

open ThreeSum in
theorem OMA.solution : type_of% @OMA.S_mo_334309_c2.main :=
  ⟨fun _ ho hn hle => q1 ho hn fun m he h6 hm => goldbach_small m he h6 (hm.trans hle),
    fun H _ ho hn => q1 ho hn fun m he h6 _ => H m he h6, residues, fun l _ a => count l a⟩
