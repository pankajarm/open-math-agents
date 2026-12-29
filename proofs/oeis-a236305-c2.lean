import OMAStatements.S_oeis_a236305_c2
import Mathlib

/-!
Proof outline. A triple (x, y, z) has Nim-sum 0 exactly when z = x xor y, so a(m) is the number
of pairs x, y ≤ m with x xor y ≤ m (a_pairs). Write m + 1 = 2^b + c with 0 ≤ c < 2^b and split
both x and y into the numbers below 2^b and the numbers 2^b + u with u < c (cnt_pairs):
* x, y < 2^b: x xor y < 2^b always, 2^b * 2^b pairs;
* x < 2^b, y = 2^b + v: x xor y = 2^b + (x xor v), which is below 2^b + c exactly when
  x xor v < c; for each v exactly c values of x do this, since x -> x xor v is a bijection of
  the numbers below 2^b (cnt_row), so c * c pairs;
* x = 2^b + u, y < 2^b: the same, c * c pairs;
* x = 2^b + u, y = 2^b + v: x xor y = u xor v < 2^b always, c * c pairs.
The bit identities are add_eq_xor, xor_lo_hi, xor_hi_lo and xor_hi_hi. For n ≥ 1 and
b = Nat.log 2 n one has n = 2^b + c with c = n mod 2^b < 2^b, which gives the statement.
-/

namespace OMA.P_oeis_a236305_c2
open OMA.S_oeis_a236305_c2

/-- For v < 2^b, adding 2^b is the same as flipping bit b. -/
lemma add_eq_xor (b v : ℕ) (hv : v < 2 ^ b) : 2 ^ b + v = 2 ^ b ^^^ v := by
  have h1 := Nat.two_pow_add_eq_or_of_lt hv 1
  rw [Nat.mul_one] at h1
  rw [h1]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases h : b = i
  · subst h
    simp [Nat.testBit_eq_false_of_lt hv]
  · simp [h]

lemma xor_lo_hi (b x v : ℕ) (hx : x < 2 ^ b) (hv : v < 2 ^ b) :
    x ^^^ (2 ^ b + v) = 2 ^ b + (x ^^^ v) := by
  rw [add_eq_xor b v hv, add_eq_xor b _ (Nat.xor_lt_two_pow hx hv), ← Nat.xor_assoc,
    Nat.xor_comm x (2 ^ b), Nat.xor_assoc]

lemma xor_hi_lo (b u y : ℕ) (hu : u < 2 ^ b) (hy : y < 2 ^ b) :
    (2 ^ b + u) ^^^ y = 2 ^ b + (u ^^^ y) := by
  rw [Nat.xor_comm, xor_lo_hi b y u hy hu, Nat.xor_comm]

lemma xor_hi_hi (b u v : ℕ) (hu : u < 2 ^ b) (hv : v < 2 ^ b) :
    (2 ^ b + u) ^^^ (2 ^ b + v) = u ^^^ v := by
  rw [add_eq_xor b u hu, add_eq_xor b v hv, Nat.xor_assoc, ← Nat.xor_assoc u,
    Nat.xor_comm u (2 ^ b), Nat.xor_assoc (2 ^ b) u v, ← Nat.xor_assoc (2 ^ b) (2 ^ b),
    Nat.xor_self, Nat.zero_xor]

/-- For fixed v < 2^b and c ≤ 2^b, exactly c numbers x < 2^b have x xor v < c. -/
lemma cnt_row (b v c : ℕ) (hv : v < 2 ^ b) (hc : c ≤ 2 ^ b) :
    ∑ x ∈ Finset.range (2 ^ b), (if x ^^^ v < c then 1 else 0) = c := by
  rw [← Finset.card_filter]
  have h : ((Finset.range (2 ^ b)).filter (fun x => x ^^^ v < c)).card =
      (Finset.range c).card := by
    refine Finset.card_nbij' (fun x => x ^^^ v) (fun t => t ^^^ v) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_filter] at hx
      rw [Finset.mem_coe, Finset.mem_range]
      exact hx.2
    · intro t ht
      have ht' : t < c := by rwa [Finset.mem_coe, Finset.mem_range] at ht
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.xor_lt_two_pow (by omega) hv, ?_⟩
      rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      exact ht'
    · intro x _
      show (x ^^^ v) ^^^ v = x
      rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    · intro t _
      show (t ^^^ v) ^^^ v = t
      rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  rw [h, Finset.card_range]

/-- The number of pairs x, y < 2^b + c with x xor y < 2^b + c, for c ≤ 2^b. -/
lemma cnt_pairs (b c : ℕ) (hc : c ≤ 2 ^ b) :
    ∑ x ∈ Finset.range (2 ^ b + c), ∑ y ∈ Finset.range (2 ^ b + c),
      (if x ^^^ y < 2 ^ b + c then 1 else 0) = 2 ^ b * 2 ^ b + 3 * (c * c) := by
  have t1 : ∑ x ∈ Finset.range (2 ^ b), ∑ y ∈ Finset.range (2 ^ b),
      (if x ^^^ y < 2 ^ b + c then 1 else 0) = 2 ^ b * 2 ^ b := by
    have : ∀ x ∈ Finset.range (2 ^ b), ∑ y ∈ Finset.range (2 ^ b),
        (if x ^^^ y < 2 ^ b + c then 1 else 0) = 2 ^ b := by
      intro x hx
      have hx' : x < 2 ^ b := Finset.mem_range.1 hx
      have : ∀ y ∈ Finset.range (2 ^ b), (if x ^^^ y < 2 ^ b + c then 1 else 0) = 1 := by
        intro y hy
        have := Nat.xor_lt_two_pow hx' (Finset.mem_range.1 hy)
        rw [if_pos (by omega)]
      rw [Finset.sum_congr rfl this]
      simp
    rw [Finset.sum_congr rfl this]
    simp
  have t2 : ∑ x ∈ Finset.range (2 ^ b), ∑ v ∈ Finset.range c,
      (if x ^^^ (2 ^ b + v) < 2 ^ b + c then 1 else 0) = c * c := by
    rw [Finset.sum_comm]
    have : ∀ v ∈ Finset.range c, ∑ x ∈ Finset.range (2 ^ b),
        (if x ^^^ (2 ^ b + v) < 2 ^ b + c then 1 else 0) = c := by
      intro v hv
      have hv' : v < 2 ^ b := by have := Finset.mem_range.1 hv; omega
      refine Eq.trans (Finset.sum_congr rfl fun x hx => ?_) (cnt_row b v c hv' hc)
      rw [xor_lo_hi b x v (Finset.mem_range.1 hx) hv']
      simp
    rw [Finset.sum_congr rfl this]
    simp
  have t3 : ∑ u ∈ Finset.range c, ∑ y ∈ Finset.range (2 ^ b),
      (if (2 ^ b + u) ^^^ y < 2 ^ b + c then 1 else 0) = c * c := by
    have : ∀ u ∈ Finset.range c, ∑ y ∈ Finset.range (2 ^ b),
        (if (2 ^ b + u) ^^^ y < 2 ^ b + c then 1 else 0) = c := by
      intro u hu
      have hu' : u < 2 ^ b := by have := Finset.mem_range.1 hu; omega
      refine Eq.trans (Finset.sum_congr rfl fun y hy => ?_) (cnt_row b u c hu' hc)
      rw [xor_hi_lo b u y hu' (Finset.mem_range.1 hy), Nat.xor_comm u y]
      simp
    rw [Finset.sum_congr rfl this]
    simp
  have t4 : ∑ u ∈ Finset.range c, ∑ v ∈ Finset.range c,
      (if (2 ^ b + u) ^^^ (2 ^ b + v) < 2 ^ b + c then 1 else 0) = c * c := by
    have : ∀ u ∈ Finset.range c, ∑ v ∈ Finset.range c,
        (if (2 ^ b + u) ^^^ (2 ^ b + v) < 2 ^ b + c then 1 else 0) = c := by
      intro u hu
      have hu' : u < 2 ^ b := by have := Finset.mem_range.1 hu; omega
      have : ∀ v ∈ Finset.range c,
          (if (2 ^ b + u) ^^^ (2 ^ b + v) < 2 ^ b + c then 1 else 0) = 1 := by
        intro v hv
        have hv' : v < 2 ^ b := by have := Finset.mem_range.1 hv; omega
        have := Nat.xor_lt_two_pow hu' hv'
        rw [xor_hi_hi b u v hu' hv', if_pos (by omega)]
      rw [Finset.sum_congr rfl this]
      simp
    rw [Finset.sum_congr rfl this]
    simp
  rw [Finset.sum_range_add]
  simp only [Finset.sum_range_add, Finset.sum_add_distrib]
  rw [t1, t2, t3, t4]
  ring

/-- a(m) as a count of pairs: the third pile is determined by the first two. -/
lemma a_pairs (m : ℕ) : a m = ∑ x ∈ Finset.range (m + 1), ∑ y ∈ Finset.range (m + 1),
    (if x ^^^ y < m + 1 then 1 else 0) := by
  unfold a
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun y _ => ?_
  have : ∀ z : ℕ, (if x ^^^ y ^^^ z = 0 then 1 else 0) = (if x ^^^ y = z then 1 else 0) := by
    intro z
    by_cases h : x ^^^ y = z
    · rw [if_pos (by rw [h, Nat.xor_self]), if_pos h]
    · have h0 : ¬ x ^^^ y ^^^ z = 0 := by
        intro h'
        apply h
        have e : (x ^^^ y ^^^ z) ^^^ z = x ^^^ y := by
          rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
        rw [← e, h', Nat.zero_xor]
      rw [if_neg h0, if_neg h]
  simp only [this]
  rw [Finset.sum_ite_eq]
  simp

theorem main' : ∀ n : ℕ, 1 ≤ n →
    a (n - 1) = 4 ^ Nat.log 2 n + 3 * (n % 2 ^ Nat.log 2 n) ^ 2 := by
  intro n hn
  have h1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have h2 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  rw [pow_succ] at h2
  obtain ⟨c, hc⟩ : ∃ c, n = 2 ^ Nat.log 2 n + c := ⟨n - 2 ^ Nat.log 2 n, by omega⟩
  generalize Nat.log 2 n = b at h1 h2 hc ⊢
  subst hc
  have hcb : c < 2 ^ b := by omega
  rw [a_pairs, show 2 ^ b + c - 1 + 1 = 2 ^ b + c by omega, cnt_pairs b c hcb.le,
    Nat.add_mod_left, Nat.mod_eq_of_lt hcb, show (4 : ℕ) = 2 * 2 from rfl, mul_pow]
  ring

end OMA.P_oeis_a236305_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a236305_c2.main :=
  OMA.P_oeis_a236305_c2.main'
