import OMAStatements.S_oeis_a274271_c2
import Mathlib

/-! Proof of `OMA.S_oeis_a274271_c2.main`.
Conjunct (i) is proved by the merged proof of oeis-a274271 now on upstream main, by @sn31122
(PR #304811; first merged proof by @Genbox, PR #40386), copied below with its namespace renamed
to `PA274271c2`; its final theorem is `parent_main`, and its closed form `cf` also gives the
first values used in (iv). Conjunct (ii) is `PartCountQ3.nested_eq_Q` (partitions into at most
k parts, by removing one from each part); (iii) and (iv) follow from (i) and (ii). -/

namespace PA274271c2

open OMA.S_oeis_a274271_c2

def S (N : ℕ) : ℕ := ∑ d ∈ Finset.range (N / 4 + 1), ∑ c ∈ Finset.Icc d ((N - d) / 3),
    ∑ _b ∈ Finset.Icc c ((N - c - d) / 2), 1

def T (d N : ℕ) : ℕ := ∑ c ∈ Finset.Icc d ((N - d) / 3), ((N - c - d) / 2 + 1 - c)

lemma S_eq (N : ℕ) : S N = ∑ d ∈ Finset.range (N / 4 + 1), T d N := by
  unfold S T
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro c _
  simp

def G (N : ℕ) : ℕ := T 0 N

lemma T_shift (d N : ℕ) (h : 4 * d + 4 ≤ N) : T (d + 1) N = T d (N - 4) := by
  unfold T
  have e1 : (N - (d + 1)) / 3 = (N - 4 - d) / 3 + 1 := by omega
  rw [e1, show Finset.Icc (d + 1) ((N - 4 - d) / 3 + 1) = (Finset.Icc d ((N - 4 - d) / 3)).map (addRightEmbedding 1) from (Finset.map_add_right_Icc d _ 1).symm, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro c hc
  simp only [Finset.mem_Icc] at hc
  simp only [addRightEmbedding_apply]
  omega

lemma S_rec (N : ℕ) (h : 4 ≤ N) : S N = G N + S (N - 4) := by
  rw [S_eq, S_eq, show N / 4 + 1 = (N - 4) / 4 + 1 + 1 by omega, Finset.sum_range_succ' ]
  rw [add_comm]
  unfold G
  congr 1
  apply Finset.sum_congr rfl
  intro d hd
  simp only [Finset.mem_range] at hd
  exact T_shift d N (by omega)

lemma S_small (N : ℕ) (h : N < 4) : S N = G N := by
  rw [S_eq]
  rw [show N / 4 + 1 = 0 + 1 by omega]
  simp [G]

lemma G_rec (N : ℕ) (h : 3 ≤ N) : G N = G (N - 3) + (N / 2 + 1) := by
  unfold G T
  have e : ∀ M : ℕ, Finset.Icc 0 M = Finset.range (M + 1) := by
    intro M; ext x; simp
  simp only [Nat.sub_zero]
  rw [e, e, show N / 3 + 1 = (N - 3) / 3 + 1 + 1 by omega, Finset.sum_range_succ']
  congr 1
  · apply Finset.sum_congr rfl
    intro c hc
    simp only [Finset.mem_range] at hc
    omega

lemma G_small (N : ℕ) (h : N < 3) : G N = N / 2 + 1 := by
  unfold G T
  have : N / 3 = 0 := by omega
  simp [this]

def K (r : ℕ) : ℕ := [12, 5, 8, 9, 8, 5].getD r 0
def L (r : ℕ) : ℕ := [144, 65, 76, 81, 128, 49, 108, 65, 112, 81, 92, 49].getD r 0
def Fc (N : ℕ) : ℕ := N ^ 3 + 15 * N ^ 2 + (if N % 2 = 0 then 72 else 63) * N + L (N % 12)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma G_closed (N : ℕ) : 12 * G N = N ^ 2 + 6 * N + K (N % 6) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    by_cases h : N < 3
    · rw [G_small N h]
      interval_cases N <;> simp [K]
    · have hge : 3 ≤ N := by omega
      obtain ⟨M, rfl⟩ : ∃ M, N = M + 3 := ⟨N - 3, by omega⟩
      rw [G_rec (M + 3) hge, show M + 3 - 3 = M by omega]
      have ihM := ih M (by omega)
      have hd : (M + 3) / 2 * 2 + (M + 3) % 2 = M + 3 := by omega
      have hp : (M + 3) % 2 < 2 := Nat.mod_lt _ (by norm_num)
      rcases (by omega : M % 6 = 0 ∨ M % 6 = 1 ∨ M % 6 = 2 ∨ M % 6 = 3 ∨ M % 6 = 4 ∨ M % 6 = 5) with h0 | h0 | h0 | h0 | h0 | h0
      all_goals
        have h1 : (M + 3) % 6 = (M % 6 + 3) % 6 := by omega
        have h2 : (M + 3) % 2 = (M % 6 + 3) % 2 := by omega
        simp only [K, h0, h1, h2] at *
        norm_num [List.getD] at *
        nlinarith

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma F_closed (N : ℕ) : 144 * S N = Fc N := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    by_cases h : N < 4
    · rw [S_small N h]
      have hc := G_closed N
      interval_cases N <;> simp [Fc, L, K] at hc ⊢ <;> omega
    · obtain ⟨M, rfl⟩ : ∃ M, N = M + 4 := ⟨N - 4, by omega⟩
      have ihM := ih M (by omega)
      rw [S_rec (M + 4) (by omega), show M + 4 - 4 = M by omega]
      have hG := G_closed (M + 4)
      have e : 144 * (G (M + 4) + S M) = 12 * (12 * G (M + 4)) + 144 * S M := by ring
      rw [e, hG, ihM]
      rcases (by omega : M % 12 = 0 ∨ M % 12 = 1 ∨ M % 12 = 2 ∨ M % 12 = 3 ∨ M % 12 = 4 ∨ M % 12 = 5 ∨ M % 12 = 6 ∨ M % 12 = 7 ∨ M % 12 = 8 ∨ M % 12 = 9 ∨ M % 12 = 10 ∨ M % 12 = 11) with h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0
      all_goals
        have h1 : (M + 4) % 12 = (M % 12 + 4) % 12 := by omega
        have h2 : (M + 4) % 6 = (M % 12 + 4) % 6 := by omega
        have h3 : (M + 4) % 2 = (M % 12 + 4) % 2 := by omega
        have h4 : M % 2 = (M % 12) % 2 := by omega
        simp only [Fc, L, K, h0, h1, h2, h3, h4] at *
        norm_num [List.getD] at *
        nlinarith

lemma pow3_mod (n : ℕ) : 3 ^ (n + 1) % 12 = 3 ∨ 3 ^ (n + 1) % 12 = 9 := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [pow_succ]; omega

lemma cf (n : ℕ) (hn : 1 ≤ n) : 144 * a n = (3 + 3 ^ n) ^ 2 * (9 + 3 ^ n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 : a (m + 1) = S (3 ^ (m + 1)) := rfl
  rw [h1, F_closed]
  have hodd : 3 ^ (m + 1) % 2 = 1 := by
    have : Odd (3 ^ (m + 1)) := Odd.pow (by decide)
    exact Nat.odd_iff.mp this
  unfold Fc
  rw [if_neg (by omega)]
  rcases pow3_mod m with h | h <;> rw [h] <;> simp [L] <;> ring

end PA274271c2

theorem PA274271c2.parent_main :
    (∀ n : ℕ, 1 < n → 144 * OMA.S_oeis_a274271_c2.a n = (3 + 3 ^ n) ^ 2 * (9 + 3 ^ n)) ∧
    (∀ n : ℕ, 4 < n →
      (OMA.S_oeis_a274271_c2.a n : ℤ) = 40 * OMA.S_oeis_a274271_c2.a (n - 1) -
        390 * OMA.S_oeis_a274271_c2.a (n - 2) + 1080 * OMA.S_oeis_a274271_c2.a (n - 3) -
        729 * OMA.S_oeis_a274271_c2.a (n - 4)) := by
  refine ⟨fun n hn => PA274271c2.cf n (by omega), ?_⟩
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  have c0 := PA274271c2.cf (m + 5) (by omega)
  have c1 := PA274271c2.cf (m + 4) (by omega)
  have c2 := PA274271c2.cf (m + 3) (by omega)
  have c3 := PA274271c2.cf (m + 2) (by omega)
  have c4 := PA274271c2.cf (m + 1) (by omega)
  simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega,
    show m + 5 - 4 = m + 1 by omega]
  have z0 : (144 : ℤ) * (OMA.S_oeis_a274271_c2.a (m + 5) : ℤ) = (3 + 3 ^ (m + 5)) ^ 2 * (9 + 3 ^ (m + 5)) := by exact_mod_cast c0
  have z1 : (144 : ℤ) * (OMA.S_oeis_a274271_c2.a (m + 4) : ℤ) = (3 + 3 ^ (m + 4)) ^ 2 * (9 + 3 ^ (m + 4)) := by exact_mod_cast c1
  have z2 : (144 : ℤ) * (OMA.S_oeis_a274271_c2.a (m + 3) : ℤ) = (3 + 3 ^ (m + 3)) ^ 2 * (9 + 3 ^ (m + 3)) := by exact_mod_cast c2
  have z3 : (144 : ℤ) * (OMA.S_oeis_a274271_c2.a (m + 2) : ℤ) = (3 + 3 ^ (m + 2)) ^ 2 * (9 + 3 ^ (m + 2)) := by exact_mod_cast c3
  have z4 : (144 : ℤ) * (OMA.S_oeis_a274271_c2.a (m + 1) : ℤ) = (3 + 3 ^ (m + 1)) ^ 2 * (9 + 3 ^ (m + 1)) := by exact_mod_cast c4
  apply Int.eq_of_mul_eq_mul_left (by norm_num : (144 : ℤ) ≠ 0)
  simp only [pow_succ] at z0 z1 z2 z3 z4
  linear_combination z0 - 40 * z1 + 390 * z2 - 1080 * z3 + 729 * z4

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

namespace OMA.P_oeis_a274271_c2

open PowerSeries OMA.S_oeis_a274271_c2

theorem count_eq (n : ℕ) : partCount (3 ^ n) = a n := by
  unfold a
  rw [PartCountQ3.nested_eq_Q]
  rfl

theorem small_values : a 0 = 1 ∧ a 1 = 3 ∧ a 2 = 18 ∧ a 3 = 225 ∧ a 4 = 4410 := by
  have h1 := PA274271c2.cf 1 (by norm_num)
  have h2 := PA274271c2.cf 2 (by norm_num)
  have h3 := PA274271c2.cf 3 (by norm_num)
  have h4 := PA274271c2.cf 4 (by norm_num)
  norm_num at h1 h2 h3 h4
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩ <;> omega

theorem coeff_mul_CX (A : ℚ⟦X⟧) (c : ℚ) (i n : ℕ) :
    coeff n (A * (C c * X ^ i)) = if i ≤ n then c * coeff (n - i) A else 0 := by
  rw [← mul_assoc, mul_comm A, mul_assoc, coeff_C_mul, coeff_mul_X_pow']
  split_ifs <;> simp

theorem gf : PowerSeries.mk (fun n => (partCount (3 ^ n) : ℚ)) =
      (1 - 37 * X + 288 * X ^ 2 - 405 * X ^ 3 - 81 * X ^ 4) *
        ((1 - X) * (1 - 3 * X) * (1 - 9 * X) * (1 - 27 * X))⁻¹ := by
  rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
  have hD : ((1 - X) * (1 - 3 * X) * (1 - 9 * X) * (1 - 27 * X) : ℚ⟦X⟧) =
      C 1 * X ^ 0 - C 40 * X ^ 1 + C 390 * X ^ 2 - C 1080 * X ^ 3 + C 729 * X ^ 4 := by
    simp only [map_one, map_ofNat, pow_zero, pow_one, mul_one]
    ring
  have hP : (1 - 37 * X + 288 * X ^ 2 - 405 * X ^ 3 - 81 * X ^ 4 : ℚ⟦X⟧) =
      C 1 * X ^ 0 - C 37 * X ^ 1 + C 288 * X ^ 2 - C 405 * X ^ 3 - C 81 * X ^ 4 := by
    simp only [map_one, map_ofNat, pow_zero, pow_one, mul_one]
  rw [hD, hP]
  ext n
  simp only [mul_add, mul_sub, map_add, map_sub, coeff_mul_CX, coeff_C_mul_X_pow, coeff_mk,
    count_eq]
  obtain ⟨h0, h1, h2, h3, h4⟩ := small_values
  rcases Nat.lt_or_ge n 5 with hn | hn
  · interval_cases n <;> norm_num [h0, h1, h2, h3, h4]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    have hr := PA274271c2.parent_main.2 (m + 5) (by omega)
    simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega,
      show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega] at hr
    have hq : ((a (m + 5) : ℤ) : ℚ) = ((40 * a (m + 4) - 390 * a (m + 3) + 1080 * a (m + 2) -
        729 * a (m + 1) : ℤ) : ℚ) := by rw [hr]
    push_cast at hq
    simp only [show ¬ (m + 5 = 0) by omega, show ¬ (m + 5 = 1) by omega,
      show ¬ (m + 5 = 2) by omega, show ¬ (m + 5 = 3) by omega, show ¬ (m + 5 = 4) by omega,
      if_false, show 0 ≤ m + 5 by omega, show 1 ≤ m + 5 by omega, show 2 ≤ m + 5 by omega,
      show 3 ≤ m + 5 by omega, show 4 ≤ m + 5 by omega, if_true,
      show m + 5 - 0 = m + 5 by omega, show m + 5 - 1 = m + 4 by omega,
      show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega,
      show m + 5 - 4 = m + 1 by omega]
    linear_combination hq

end OMA.P_oeis_a274271_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a274271_c2.main := by
  refine ⟨PA274271c2.parent_main, OMA.P_oeis_a274271_c2.count_eq, ⟨?_, ?_⟩,
    OMA.P_oeis_a274271_c2.gf⟩
  · intro n hn
    rw [OMA.P_oeis_a274271_c2.count_eq]
    exact PA274271c2.parent_main.1 n hn
  · intro n hn
    simp only [OMA.P_oeis_a274271_c2.count_eq]
    exact PA274271c2.parent_main.2 n hn
