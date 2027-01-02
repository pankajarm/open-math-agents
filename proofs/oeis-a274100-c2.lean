import OMAStatements.S_oeis_a274100_c2
import Mathlib

/-! Proof of `OMA.S_oeis_a274100_c2.main`.
Conjunct (i) is proved by the merged proof of oeis-a274100 now on upstream main (first proof by
@ivillar, PR #24213; shorter form by @matteson, PR #153147), copied below with its namespace
renamed to `PA274100c2`; its final theorem is `parent_main`, and its closed form `closed` also
gives the first values used in (iv). Conjunct (ii) is `PartCountQ3.nested_eq_Q` (partitions into
at most k parts, by removing one from each part); (iii) and (iv) follow from (i) and (ii). -/

/-!
# A274100: Barker's recurrence

P3(N) = Σ_{c ≤ N/3} (floor((N - c)/2) + 1 - c) counts the partitions of N into at most three parts
and satisfies P3(N + 6) = P3(N) + N + 6, hence 12 P3(N) = (N + 3)^2 + 3 for N ≡ 0 (mod 6) and
12 P3(N) + 1 = (N + 3)^2 for N ≡ 2, 4 (mod 6). Removing the smallest part d from each of the four
parts gives P4(N) = Σ_{d ≤ N/4} P3(N - 4d), so P4(N + 12) = P4(N) + P3(N + 4) + P3(N + 8) + P3(N + 12).
Induction on q gives 144 P4(N) = N^3 + 15 N^2 + 72 N + 128 for N = 12q + 4 and
144 P4(N) = N^3 + 15 N^2 + 72 N + 112 for N = 12q + 8. For n ≥ 2, 2^n ≡ 4 (mod 12) for even n and
≡ 8 for odd n, so 144 a(n) = 8^n + 15*4^n + 72*2^n + 120 + 8*(-1)^n, and Barker's recurrence
follows since 8, 4, 2, 1, -1 are the roots of its characteristic polynomial.
-/

namespace PA274100c2

theorem icc_range' (k X : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ Finset.Icc k X, f i = ∑ j ∈ Finset.range (X + 1 - k), f (k + j) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]

/-- Partitions of `N` into at most three parts. -/
def P3 (N : ℕ) : ℕ := ∑ c ∈ Finset.range (N / 3 + 1), ((N - c) / 2 + 1 - c)

/-- Partitions of `N` into at most four parts, sorted by their smallest part `d`. -/
def P4 (N : ℕ) : ℕ := ∑ d ∈ Finset.range (N / 4 + 1), P3 (N - 4 * d)

theorem count_eq (N : ℕ) :
    ∑ d ∈ Finset.range (N / 4 + 1), ∑ c ∈ Finset.Icc d ((N - d) / 3),
      ∑ _b ∈ Finset.Icc c ((N - c - d) / 2), 1 = P4 N := by
  unfold P4
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.mem_range] at hd
  unfold P3
  rw [icc_range', show (N - d) / 3 + 1 - d = (N - 4 * d) / 3 + 1 by omega]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.mem_range] at hs
  rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]
  omega

theorem P3_six (N : ℕ) : P3 (N + 6) = P3 N + N + 6 := by
  unfold P3
  rw [show (N + 6) / 3 + 1 = N / 3 + 1 + 1 + 1 by omega, Finset.sum_range_succ,
    Finset.sum_range_succ]
  have h : ∑ c ∈ Finset.range (N / 3 + 1), ((N + 6 - c) / 2 + 1 - c) =
      ∑ c ∈ Finset.range (N / 3 + 1), (((N - c) / 2 + 1 - c) + 3) :=
    Finset.sum_congr rfl fun c hc => by
      rw [Finset.mem_range] at hc
      omega
  rw [h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
  omega

theorem P3_even (q : ℕ) : 12 * P3 (6 * q) = (6 * q + 3) ^ 2 + 3 ∧
    12 * P3 (6 * q + 2) + 1 = (6 * q + 5) ^ 2 ∧ 12 * P3 (6 * q + 4) + 1 = (6 * q + 7) ^ 2 := by
  induction q with
  | zero => exact ⟨by decide, by decide, by decide⟩
  | succ q ih =>
    rw [show 6 * (q + 1) = 6 * q + 6 by ring, show 6 * q + 6 + 2 = 6 * q + 2 + 6 by ring,
      show 6 * q + 6 + 4 = 6 * q + 4 + 6 by ring, P3_six, P3_six, P3_six]
    exact ⟨by nlinarith [ih.1], by nlinarith [ih.2.1], by nlinarith [ih.2.2]⟩

theorem P4_twelve (N : ℕ) : P4 (N + 12) = P4 N + P3 (N + 4) + P3 (N + 8) + P3 (N + 12) := by
  unfold P4
  conv_lhs => rw [show (N + 12) / 4 + 1 = N / 4 + 1 + 1 + 1 + 1 by omega, Finset.sum_range_succ',
    Finset.sum_range_succ', Finset.sum_range_succ']
  have h : ∑ d ∈ Finset.range (N / 4 + 1), P3 (N + 12 - 4 * (d + 1 + 1 + 1)) =
      ∑ d ∈ Finset.range (N / 4 + 1), P3 (N - 4 * d) :=
    Finset.sum_congr rfl fun d _ => by rw [show N + 12 - 4 * (d + 1 + 1 + 1) = N - 4 * d by omega]
  rw [h, show N + 12 - 4 * (0 + 1 + 1) = N + 4 by omega, show N + 12 - 4 * (0 + 1) = N + 8 by omega,
    show N + 12 - 4 * 0 = N + 12 by omega]

theorem P4_closed48 (q : ℕ) :
    144 * P4 (12 * q + 4) = (12 * q + 4) ^ 3 + 15 * (12 * q + 4) ^ 2 + 72 * (12 * q + 4) + 128 ∧
    144 * P4 (12 * q + 8) = (12 * q + 8) ^ 3 + 15 * (12 * q + 8) ^ 2 + 72 * (12 * q + 8) + 112 := by
  induction q with
  | zero => exact ⟨by decide, by decide⟩
  | succ q ih =>
    have a1 := (P3_even (2 * q + 1)).2.1
    have a2 := (P3_even (2 * q + 2)).1
    have a3 := (P3_even (2 * q + 2)).2.2
    have b1 := (P3_even (2 * q + 2)).1
    have b2 := (P3_even (2 * q + 2)).2.2
    have b3 := (P3_even (2 * q + 3)).2.1
    rw [show 6 * (2 * q + 1) + 2 = 12 * q + 4 + 4 by ring] at a1
    rw [show 6 * (2 * q + 2) = 12 * q + 4 + 8 by ring] at a2
    rw [show 6 * (2 * q + 2) + 4 = 12 * q + 4 + 12 by ring] at a3
    rw [show 6 * (2 * q + 2) = 12 * q + 8 + 4 by ring] at b1
    rw [show 6 * (2 * q + 2) + 4 = 12 * q + 8 + 8 by ring] at b2
    rw [show 6 * (2 * q + 3) + 2 = 12 * q + 8 + 12 by ring] at b3
    rw [show 12 * (q + 1) + 4 = 12 * q + 4 + 12 by ring, show 12 * (q + 1) + 8 = 12 * q + 8 + 12 by ring,
      P4_twelve, P4_twelve]
    constructor
    · nlinarith [ih.1, a1, a2, a3]
    · nlinarith [ih.2, b1, b2, b3]

theorem pow_mod (n : ℕ) (hn : 2 ≤ n) :
    (2 ^ n % 12 = 4 ∧ (-1 : ℤ) ^ n = 1) ∨ (2 ^ n % 12 = 8 ∧ (-1 : ℤ) ^ n = -1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_ge n 2 with h | h
    · obtain rfl : n = 1 := by omega
      left
      norm_num
    · rw [pow_succ, pow_succ]
      rcases ih h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right
        exact ⟨by omega, by rw [h2]; norm_num⟩
      · left
        exact ⟨by omega, by rw [h2]; norm_num⟩

theorem closed (n : ℕ) (hn : 2 ≤ n) :
    144 * (P4 (2 ^ n) : ℤ) = ((2 : ℤ) ^ n) ^ 3 + 15 * ((2 : ℤ) ^ n) ^ 2 + 72 * (2 : ℤ) ^ n + 120 +
      8 * (-1) ^ n := by
  rcases pow_mod n hn with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hq := (P4_closed48 (2 ^ n / 12)).1
    rw [show 12 * (2 ^ n / 12) + 4 = 2 ^ n by omega] at hq
    norm_num [h2]
    exact_mod_cast hq
  · have hq := (P4_closed48 (2 ^ n / 12)).2
    rw [show 12 * (2 ^ n / 12) + 8 = 2 ^ n by omega] at hq
    rw [h2]
    ring_nf at hq ⊢
    exact_mod_cast hq

end PA274100c2

theorem PA274100c2.parent_main : ∀ n : ℕ, 6 < n →
    (OMA.S_oeis_a274100_c2.a n : ℤ) = 14 * OMA.S_oeis_a274100_c2.a (n - 1) -
      55 * OMA.S_oeis_a274100_c2.a (n - 2) + 50 * OMA.S_oeis_a274100_c2.a (n - 3) +
      56 * OMA.S_oeis_a274100_c2.a (n - 4) - 64 * OMA.S_oeis_a274100_c2.a (n - 5) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
  simp only [show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega,
    show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega,
    OMA.S_oeis_a274100_c2.a, PA274100c2.count_eq]
  have h7 := PA274100c2.closed (m + 7) (by omega)
  have h6 := PA274100c2.closed (m + 6) (by omega)
  have h5 := PA274100c2.closed (m + 5) (by omega)
  have h4 := PA274100c2.closed (m + 4) (by omega)
  have h3 := PA274100c2.closed (m + 3) (by omega)
  have h2 := PA274100c2.closed (m + 2) (by omega)
  have key : (144 : ℤ) * ((PA274100c2.P4 (2 ^ (m + 7)) : ℤ) - 14 * PA274100c2.P4 (2 ^ (m + 6)) +
      55 * PA274100c2.P4 (2 ^ (m + 5)) - 50 * PA274100c2.P4 (2 ^ (m + 4)) -
      56 * PA274100c2.P4 (2 ^ (m + 3)) + 64 * PA274100c2.P4 (2 ^ (m + 2))) = 0 := by
    linear_combination h7 - 14 * h6 + 55 * h5 - 50 * h4 - 56 * h3 + 64 * h2
  linarith

namespace PartCountQ3

open Multiset

/-- Partitions of `N` into at most `k` parts. -/
def Q (k N : ℕ) : ℕ := Fintype.card {p : N.Partition // p.parts.card ≤ k}

theorem sum_map_sub_one (s : Multiset ℕ) (h : ∀ x ∈ s, 1 ≤ x) :
    (s.map (· - 1)).sum + card s = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := h a (mem_cons_self a s)
    have hs : ∀ x ∈ s, 1 ≤ x := fun x hx => h x (mem_cons_of_mem hx)
    simp only [map_cons, sum_cons, card_cons]
    have := ih hs
    omega

theorem sum_map_add_one (s : Multiset ℕ) : (s.map (· + 1)).sum = s.sum + card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp only [map_cons, sum_cons, card_cons, ih]; ring

/-- Removing one from each of the `k` parts. -/
def shiftEquiv (k N : ℕ) :
    {p : (N + k).Partition // p.parts.card = k} ≃ {q : N.Partition // q.parts.card ≤ k} where
  toFun p := ⟨Nat.Partition.ofSums N (p.1.parts.map (· - 1)) (by
      have := sum_map_sub_one p.1.parts (fun x hx => p.1.parts_pos hx)
      rw [p.1.parts_sum, p.2] at this
      omega), by
      simp only [Nat.Partition.ofSums_parts]
      calc card (filter (· ≠ 0) (map (· - 1) p.1.parts)) ≤ card (map (· - 1) p.1.parts) :=
            card_le_card (filter_le _ _)
        _ = k := by rw [card_map, p.2]⟩
  invFun q := ⟨⟨(q.1.parts + replicate (k - card q.1.parts) 0).map (· + 1),
      fun hi => by
        obtain ⟨a, -, rfl⟩ := mem_map.1 hi
        omega, by
      rw [sum_map_add_one, card_add, card_replicate, sum_add, sum_replicate, q.1.parts_sum]
      have := q.2
      simp only [smul_eq_mul, mul_zero]
      omega⟩, by
      simp only [card_map, card_add, card_replicate]
      have := q.2
      omega⟩
  left_inv p := by
    apply Subtype.ext
    apply Nat.Partition.ext
    simp only [Nat.Partition.ofSums_parts]
    set m := map (· - 1) p.1.parts with hm
    have hcm : card m = k := by rw [hm, card_map, p.2]
    have hsplit := filter_add_not (· ≠ 0) m
    have hz : filter (fun x => ¬ x ≠ 0) m = replicate (k - card (filter (· ≠ 0) m)) 0 := by
      rw [eq_replicate]
      constructor
      · have := congrArg card hsplit
        rw [card_add] at this
        omega
      · intro b hb
        have := of_mem_filter hb
        simpa using this
    rw [← hz, hsplit, hm, map_map]
    conv_rhs => rw [← map_id p.1.parts]
    apply map_congr rfl
    intro x hx
    have := p.1.parts_pos hx
    simp only [Function.comp, id]
    omega
  right_inv q := by
    apply Subtype.ext
    apply Nat.Partition.ext
    simp only [Nat.Partition.ofSums_parts, map_map]
    have e : map ((· - 1) ∘ (· + 1)) (q.1.parts + replicate (k - card q.1.parts) 0) =
        q.1.parts + replicate (k - card q.1.parts) 0 := by
      conv_rhs => rw [← map_id (q.1.parts + _)]
      apply map_congr rfl
      intro x _
      simp
    rw [e, filter_add, filter_eq_self.2 (fun a ha => (q.1.parts_pos ha).ne'),
      filter_eq_nil.2 (fun a ha => by simp [eq_of_mem_replicate ha]), add_zero]

theorem card_exact_eq_zero (k N : ℕ) (h : N < k) :
    Fintype.card {p : N.Partition // p.parts.card = k} = 0 := by
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun p => ?_⟩
  have h1 := sum_map_sub_one p.1.parts (fun x hx => p.1.parts_pos hx)
  rw [p.1.parts_sum, p.2] at h1
  omega

theorem Q_split (k N : ℕ) :
    Q (k + 1) N = Q k N + Fintype.card {p : N.Partition // p.parts.card = k + 1} := by
  unfold Q
  rw [Fintype.card_subtype, Fintype.card_subtype, Fintype.card_subtype, ← Finset.card_union_of_disjoint]
  · congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    omega
  · rw [Finset.disjoint_filter]
    intro p _ h1 h2
    omega

theorem Q_rec (k N : ℕ) :
    Q (k + 1) (N + (k + 1)) = Q k (N + (k + 1)) + Q (k + 1) N := by
  rw [Q_split, Fintype.card_congr (shiftEquiv (k + 1) N)]
  rfl

theorem Q_small (k N : ℕ) (h : N < k + 1) : Q (k + 1) N = Q k N := by
  rw [Q_split, card_exact_eq_zero _ _ h, add_zero]

theorem Q_sum (k N : ℕ) :
    Q (k + 1) N = ∑ j ∈ Finset.range (N / (k + 1) + 1), Q k (N - (k + 1) * j) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    by_cases h : N < k + 1
    · rw [Q_small k N h, show N / (k + 1) = 0 from Nat.div_eq_of_lt h]
      simp
    · obtain ⟨M, rfl⟩ : ∃ M, N = M + (k + 1) := ⟨N - (k + 1), by omega⟩
      rw [Q_rec, ih M (by omega), show (M + (k + 1)) / (k + 1) = M / (k + 1) + 1 by
        rw [Nat.add_div_right _ (by omega)], Finset.sum_range_succ' _ (M / (k + 1) + 1)]
      simp only [mul_zero, Nat.sub_zero]
      rw [add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      congr 1
      rw [Finset.mem_range] at hj
      have : (k + 1) * j ≤ M := by
        have := Nat.div_mul_le_self M (k + 1)
        nlinarith [Nat.lt_succ_iff.1 hj]
      rw [mul_add, mul_one]
      omega

theorem Q_zero (N : ℕ) : Q 0 N = if N = 0 then 1 else 0 := by
  unfold Q
  split_ifs with h
  · subst h
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨default, by simp⟩, fun p => ?_⟩
    apply Subtype.ext
    exact Subsingleton.elim _ _
  · rw [Fintype.card_eq_zero_iff]
    refine ⟨fun p => ?_⟩
    have := p.2
    have h0 : p.1.parts = 0 := card_eq_zero.1 (by omega)
    have := p.1.parts_sum
    rw [h0, sum_zero] at this
    exact h this.symm

theorem Q_one (N : ℕ) : Q 1 N = 1 := by
  rw [Q_sum 0 N]
  simp only [Q_zero, zero_add, one_mul, Nat.div_one]
  rw [Finset.sum_eq_single N]
  · simp
  · intro j hj hne
    rw [Finset.mem_range] at hj
    rw [if_neg (by omega)]
  · intro h
    simp at h

theorem Q_two (N : ℕ) : Q 2 N = N / 2 + 1 := by
  rw [Q_sum 1 N]
  simp [Q_one]

/-- The nested count of the parent statements: triples `d ≤ c ≤ b` with `b ≤ a = N - b - c - d`. -/
theorem nested_eq_Q (N : ℕ) :
    ∑ d ∈ Finset.range (N / 4 + 1), ∑ c ∈ Finset.Icc d ((N - d) / 3),
      ∑ _b ∈ Finset.Icc c ((N - c - d) / 2), 1 = Q 4 N := by
  rw [Q_sum 3 N]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.mem_range] at hd
  rw [Q_sum 2]
  have hd4 : 4 * d ≤ N := by
    have := Nat.div_mul_le_self N 4
    nlinarith [Nat.lt_succ_iff.1 hd]
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
    show (N - d) / 3 + 1 - d = (N - 4 * d) / 3 + 1 by omega]
  apply Finset.sum_congr rfl
  intro c hc
  rw [Finset.mem_range] at hc
  have hc3 : 3 * c ≤ N - 4 * d := by
    have := Nat.div_mul_le_self (N - 4 * d) 3
    nlinarith [Nat.lt_succ_iff.1 hc]
  rw [Q_two, Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]
  omega

end PartCountQ3

namespace OMA.P_oeis_a274100_c2

open PowerSeries OMA.S_oeis_a274100_c2

theorem count_eq (n : ℕ) : partCount (2 ^ n) = a n := by
  unfold a
  rw [PartCountQ3.nested_eq_Q]
  rfl

theorem small_values : a 0 = 1 ∧ a 1 = 2 ∧ a 2 = 5 ∧ a 3 = 15 ∧ a 4 = 64 ∧ a 5 = 351 ∧
    a 6 = 2280 := by
  have h : ∀ n, 2 ≤ n → 144 * (a n : ℤ) = ((2 : ℤ) ^ n) ^ 3 + 15 * ((2 : ℤ) ^ n) ^ 2 +
      72 * (2 : ℤ) ^ n + 120 + 8 * (-1) ^ n := fun n hn => by
    have := PA274100c2.closed n hn
    rwa [a, PA274100c2.count_eq]
  have h2 := h 2 (by norm_num)
  have h3 := h 3 (by norm_num)
  have h4 := h 4 (by norm_num)
  have h5 := h 5 (by norm_num)
  have h6 := h 6 (by norm_num)
  norm_num at h2 h3 h4 h5 h6
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem coeff_mul_CX (A : ℚ⟦X⟧) (c : ℚ) (i n : ℕ) :
    coeff n (A * (C c * X ^ i)) = if i ≤ n then c * coeff (n - i) A else 0 := by
  rw [← mul_assoc, mul_comm A, mul_assoc, coeff_C_mul, coeff_mul_X_pow']
  split_ifs <;> simp

theorem gf : PowerSeries.mk (fun n => (partCount (2 ^ n) : ℚ)) =
      (1 - 12 * X + 32 * X ^ 2 + 5 * X ^ 3 - 27 * X ^ 4 - 18 * X ^ 5 - 16 * X ^ 6) *
        ((1 - X) * (1 + X) * (1 - 2 * X) * (1 - 4 * X) * (1 - 8 * X))⁻¹ := by
  rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
  have hD : ((1 - X) * (1 + X) * (1 - 2 * X) * (1 - 4 * X) * (1 - 8 * X) : ℚ⟦X⟧) =
      C 1 * X ^ 0 - C 14 * X ^ 1 + C 55 * X ^ 2 - C 50 * X ^ 3 - C 56 * X ^ 4 + C 64 * X ^ 5 := by
    simp only [map_one, map_ofNat, pow_zero, pow_one, mul_one]
    ring
  have hP : (1 - 12 * X + 32 * X ^ 2 + 5 * X ^ 3 - 27 * X ^ 4 - 18 * X ^ 5 - 16 * X ^ 6 : ℚ⟦X⟧) =
      C 1 * X ^ 0 - C 12 * X ^ 1 + C 32 * X ^ 2 + C 5 * X ^ 3 - C 27 * X ^ 4 - C 18 * X ^ 5 -
        C 16 * X ^ 6 := by
    simp only [map_one, map_ofNat, pow_zero, pow_one, mul_one]
  rw [hD, hP]
  ext n
  simp only [mul_add, mul_sub, map_add, map_sub, coeff_mul_CX, coeff_C_mul_X_pow, coeff_mk,
    count_eq]
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := small_values
  rcases Nat.lt_or_ge n 7 with hn | hn
  · interval_cases n <;> norm_num [h0, h1, h2, h3, h4, h5, h6]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
    have hr := PA274100c2.parent_main (m + 7) (by omega)
    simp only [show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega,
      show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega,
      show m + 7 - 5 = m + 2 by omega] at hr
    have hq : ((a (m + 7) : ℤ) : ℚ) = ((14 * a (m + 6) - 55 * a (m + 5) + 50 * a (m + 4) +
        56 * a (m + 3) - 64 * a (m + 2) : ℤ) : ℚ) := by rw [hr]
    push_cast at hq
    simp only [show ¬ (m + 7 = 0) by omega, show ¬ (m + 7 = 1) by omega,
      show ¬ (m + 7 = 2) by omega, show ¬ (m + 7 = 3) by omega, show ¬ (m + 7 = 4) by omega,
      show ¬ (m + 7 = 5) by omega, show ¬ (m + 7 = 6) by omega, if_false,
      show 0 ≤ m + 7 by omega, show 1 ≤ m + 7 by omega, show 2 ≤ m + 7 by omega,
      show 3 ≤ m + 7 by omega, show 4 ≤ m + 7 by omega, show 5 ≤ m + 7 by omega, if_true,
      show m + 7 - 0 = m + 7 by omega, show m + 7 - 1 = m + 6 by omega,
      show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega,
      show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega]
    linear_combination hq

end OMA.P_oeis_a274100_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a274100_c2.main := by
  refine ⟨PA274100c2.parent_main, OMA.P_oeis_a274100_c2.count_eq, ?_, OMA.P_oeis_a274100_c2.gf⟩
  intro n hn
  simp only [OMA.P_oeis_a274100_c2.count_eq]
  exact PA274100c2.parent_main n hn
