import OMAStatements.S_oeis_a240542_c2
import Mathlib

/-!
Proof of oeis-a240542-c2.

Part (i) is the accepted proof on upstream main (proofs/oeis-a240542.lean, by @SulkBash), copied
with the statement namespace renamed and its eight intermediate results moved out of the OMA
namespace into the namespace of this file; the file carries no licence or attribution header of its
own. Grepped for the objects of parts (ii) and (iii): the copied block rewrites md j as the number
of divisors d of j with j <= 2*(d*d) and d*d < 2*j (a240542_md), which part (ii) starts from, and it
has no occurrence of IsSquare, ncard, Partition, Finset.range, m * m, 2 * m or any parity predicate
on j, and sqrt only in that rewriting; so it gives part (i) and the arithmetic form of md, and
nothing of the parity of md or of the partition count.

Part (ii): the map d -> j/d sends the middle divisors with d*d > j bijectively onto those with
d*d < j < 2*(d*d), so the middle divisors with j < 2*(d*d) pair off; what is left is d*d = j,
which happens for one d when j is a square, and j = 2*(d*d), which happens for one d when j is
twice a square. A square is never twice a square, by the exponent of 2 in its factorisation, so
md j is odd exactly for j a square or twice a square.

Part (iii): the pairs (j, k) of part (iii) with a fixed k are the j >= 1 with
k*j + k*(k-1)/2 <= n, so there are T n k of them when k*(k+1)/2 <= n and none otherwise. Summing
over k with the sign of the parity of k gives the alternating sum a n.
-/

namespace A240542C2

open OMA.S_oeis_a240542_c2


theorem a240542_tri (k n : ℕ) : k * (k + 1) / 2 ≤ n ↔ k * (k + 1) ≤ 2 * n := by
  obtain ⟨t, ht⟩ := Nat.even_mul_succ_self k
  rw [ht]
  omega

theorem a240542_hd (i c : ℕ) (hi : 1 ≤ i) : i * (i + 1) ≤ 2 * (i * c) ↔ i * i < 2 * (i * c) := by
  constructor
  · intro h
    nlinarith
  · intro h
    have h1 : i < 2 * c := Nat.lt_of_mul_lt_mul_left (a := i) (by linarith)
    have h2 := Nat.mul_le_mul_left i (show i + 1 ≤ 2 * c from h1)
    linarith

/-- For `k (k+1)/2 ≤ n`: `k ∣ n - k (k+1)/2` iff `k ∣ n` (`k` odd) or `k ∣ n - k/2` (`k` even). -/
theorem a240542_dv (k n : ℕ) (h : k * (k + 1) / 2 ≤ n) :
    k ∣ n - k * (k + 1) / 2 ↔ if k % 2 = 1 then k ∣ n else k ∣ n - k / 2 := by
  obtain ⟨r, rfl | rfl⟩ := Nat.even_or_odd' k
  · have e : 2 * r * (2 * r + 1) / 2 = 2 * r * r + r := by
      rw [show 2 * r * (2 * r + 1) = 2 * (2 * r * r + r) from by ring]
      omega
    rw [e] at h ⊢
    rw [if_neg (by omega), show 2 * r / 2 = r from by omega,
      show n - (2 * r * r + r) = n - r - 2 * r * r from by omega]
    exact Nat.dvd_sub_iff_left (by omega) (dvd_mul_right _ _)
  · have e : (2 * r + 1) * (2 * r + 1 + 1) / 2 = (2 * r + 1) * (r + 1) := by
      rw [show (2 * r + 1) * (2 * r + 1 + 1) = 2 * ((2 * r + 1) * (r + 1)) from by ring]
      omega
    rw [e] at h ⊢
    rw [if_pos (by omega)]
    exact Nat.dvd_sub_iff_left h (dvd_mul_right _ _)

theorem a240542_diff (m : ℕ) : a (m + 1) - a m =
    ∑ k ∈ (Finset.Icc 1 (m + 1)).filter (fun k => k * (k + 1) / 2 ≤ m + 1),
      (-1 : ℤ) ^ (k + 1) * (if k ∣ m + 1 - k * (k + 1) / 2 then 1 else 0) := by
  have hs : (Finset.Icc 1 m).filter (fun k => k * (k + 1) / 2 ≤ m) =
      ((Finset.Icc 1 (m + 1)).filter (fun k => k * (k + 1) / 2 ≤ m + 1)).filter
        (fun k => k * (k + 1) / 2 ≤ m) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨⟨h1, by omega⟩, by omega⟩, h3⟩
    · rintro ⟨⟨⟨h1, _⟩, _⟩, h3⟩
      have := (a240542_tri k m).mp h3
      exact ⟨⟨h1, by nlinarith⟩, h3⟩
  unfold a
  rw [hs, Finset.sum_filter (fun k => k * (k + 1) / 2 ≤ m), ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_filter] at hk
  unfold T
  by_cases c : k * (k + 1) / 2 ≤ m
  · rw [if_pos c, ← mul_sub, show m + 1 - k * (k + 1) / 2 = m - k * (k + 1) / 2 + 1 from by omega,
      Nat.succ_div]
    split_ifs <;> push_cast <;> ring
  · rw [if_neg c, sub_zero, show m + 1 - k * (k + 1) / 2 = 0 from by omega]
    simp

theorem a240542_P (n : ℕ) (hn : 1 ≤ n) :
    ((Finset.Icc 1 n).filter (fun k => k * (k + 1) / 2 ≤ n)).filter (fun i => i % 2 = 1 ∧ i ∣ n) =
      n.divisors.filter (fun e => e % 2 = 1 ∧ e * e < 2 * n) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, a240542_tri]
  constructor
  · rintro ⟨⟨⟨h1, _⟩, h2⟩, h3, ⟨c, rfl⟩⟩
    exact ⟨⟨Dvd.intro c rfl, by omega⟩, h3, (a240542_hd i c h1).mp h2⟩
  · rintro ⟨⟨⟨c, rfl⟩, h0⟩, h3, h4⟩
    have h1 : 1 ≤ i := by omega
    have hc : 1 ≤ c := by
      rcases Nat.eq_zero_or_pos c with h | h
      · subst h
        omega
      · exact h
    exact ⟨⟨⟨h1, Nat.le_mul_of_pos_right i hc⟩, (a240542_hd i c h1).mpr h4⟩, h3, Dvd.intro c rfl⟩

theorem a240542_N (j : ℕ) (hj : 1 ≤ j) :
    (((Finset.Icc 1 j).filter (fun k => k * (k + 1) / 2 ≤ j)).filter
      (fun i => i % 2 = 0 ∧ i ∣ (j - i / 2))).card =
      (j.divisors.filter (fun h => ¬ (2 * h ∣ j) ∧ 2 * h * h < j)).card := by
  apply Finset.card_nbij' (fun i => i / 2) (fun h => 2 * h)
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, a240542_tri] at hi ⊢
    obtain ⟨⟨⟨h1, _⟩, h2⟩, h3, h4⟩ := hi
    obtain ⟨h, rfl⟩ : ∃ h, i = 2 * h := ⟨i / 2, by omega⟩
    have hh : 1 ≤ h := by omega
    rw [show 2 * h / 2 = h by omega] at h4 ⊢
    have hle : h ≤ j := by nlinarith
    obtain ⟨t, ht⟩ := h4
    have hj' : j = h * (2 * t + 1) := by
      have : j = (j - h) + h := by omega
      rw [this, ht]
      ring
    refine ⟨⟨Dvd.intro _ hj'.symm, by omega⟩, ?_, by nlinarith⟩
    rintro ⟨s, hs⟩
    have : h * (2 * t + 1) = h * (2 * s) := by rw [← hj', hs]; ring
    have := Nat.eq_of_mul_eq_mul_left hh this
    omega
  · intro h hh
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, a240542_tri] at hh ⊢
    obtain ⟨⟨⟨c, rfl⟩, h0⟩, h3, h4⟩ := hh
    have hh1 : 1 ≤ h := by
      rcases Nat.eq_zero_or_pos h with h' | h'
      · subst h'; simp at h0
      · exact h'
    have hc : 2 * h < c := by
      have : h * (2 * h) < h * c := by linarith
      exact Nat.lt_of_mul_lt_mul_left this
    obtain ⟨t, ht | ht⟩ := Nat.even_or_odd' c
    · exfalso
      apply h3
      exact ⟨t, by rw [ht]; ring⟩
    · refine ⟨⟨⟨by omega, by nlinarith⟩, by nlinarith⟩, by omega, ?_⟩
      rw [show 2 * h / 2 = h by omega]
      refine ⟨t, ?_⟩
      rw [ht]
      have : h * (2 * t + 1) = 2 * h * t + h := by ring
      omega
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter] at hi
    show 2 * (i / 2) = i
    omega
  · intro h _
    show 2 * h / 2 = h
    omega

theorem a240542_E (j : ℕ) :
    (j.divisors.filter (fun h => 2 * h ∣ j ∧ 2 * h * h < j)).card =
      (j.divisors.filter (fun e => e % 2 = 0 ∧ e * e < 2 * j)).card := by
  apply Finset.card_nbij' (fun h => 2 * h) (fun e => e / 2)
  · intro h hh
    simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hh ⊢
    obtain ⟨⟨_, h0⟩, h3, h4⟩ := hh
    exact ⟨⟨h3, h0⟩, by omega, by nlinarith⟩
  · intro e he
    simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at he ⊢
    obtain ⟨⟨h1, h0⟩, h3, h4⟩ := he
    obtain ⟨h, rfl⟩ : ∃ h, e = 2 * h := ⟨e / 2, by omega⟩
    rw [show 2 * h / 2 = h by omega]
    exact ⟨⟨dvd_trans (Dvd.intro_left 2 rfl) h1, h0⟩, h1, by nlinarith⟩
  · intro h _
    show 2 * h / 2 = h
    omega
  · intro e he
    simp only [Finset.mem_coe, Finset.mem_filter] at he
    show 2 * (e / 2) = e
    omega

theorem a240542_md (j : ℕ) :
    md j = (j.divisors.filter (fun d => j ≤ 2 * (d * d) ∧ d * d < 2 * j)).card := by
  unfold md
  congr 1
  apply Finset.filter_congr
  intro d _
  rw [Real.sqrt_le_left (by positivity), Real.lt_sqrt (by positivity), div_le_iff₀ (by norm_num)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by exact_mod_cast (by linarith : (j : ℝ) ≤ 2 * ((d : ℝ) * d)), by exact_mod_cast (by linarith : (d : ℝ) * d < 2 * j)⟩
  · rintro ⟨h1, h2⟩
    have h1' : (j : ℝ) ≤ 2 * ((d : ℝ) * d) := by exact_mod_cast h1
    have h2' : (d : ℝ) * d < 2 * j := by exact_mod_cast h2
    exact ⟨by linarith, by linarith⟩

theorem part_one : ∀ n : ℕ, 1 ≤ n → a n - a (n - 1) = (md n : ℤ) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  generalize hj : m + 1 = j at hn
  have hd : a j - a (j - 1) = ∑ k ∈ (Finset.Icc 1 j).filter (fun k => k * (k + 1) / 2 ≤ j),
      (-1 : ℤ) ^ (k + 1) * (if k ∣ j - k * (k + 1) / 2 then 1 else 0) := by
    subst hj
    exact a240542_diff m
  have ht : ∀ k ∈ (Finset.Icc 1 j).filter (fun k => k * (k + 1) / 2 ≤ j),
      (-1 : ℤ) ^ (k + 1) * (if k ∣ j - k * (k + 1) / 2 then 1 else 0) =
        (if k % 2 = 1 ∧ k ∣ j then (1 : ℤ) else 0) - (if k % 2 = 0 ∧ k ∣ j - k / 2 then 1 else 0) := by
    intro k hk
    rw [Finset.mem_filter] at hk
    have hv := a240542_dv k j hk.2
    by_cases h1 : k % 2 = 1
    · have c0 : ¬ (k % 2 = 0 ∧ k ∣ j - k / 2) := fun h => by omega
      rw [if_pos h1] at hv
      rw [if_congr hv rfl rfl, Even.neg_one_pow (by rw [Nat.even_add_one, Nat.not_even_iff]; exact h1),
        if_neg c0, sub_zero, one_mul]
      by_cases hd : k ∣ j
      · have c1 : k % 2 = 1 ∧ k ∣ j := ⟨h1, hd⟩
        rw [if_pos hd, if_pos c1]
      · have c1 : ¬ (k % 2 = 1 ∧ k ∣ j) := fun h => hd h.2
        rw [if_neg hd, if_neg c1]
    · have h0 : k % 2 = 0 := by omega
      have c1 : ¬ (k % 2 = 1 ∧ k ∣ j) := fun h => h1 h.1
      rw [if_neg h1] at hv
      rw [if_congr hv rfl rfl, Odd.neg_one_pow (by rw [Nat.odd_add_one, Nat.not_odd_iff]; exact h0),
        if_neg c1, zero_sub]
      by_cases hd : k ∣ j - k / 2
      · have c0 : k % 2 = 0 ∧ k ∣ j - k / 2 := ⟨h0, hd⟩
        rw [if_pos hd, if_pos c0]
        norm_num
      · have c0 : ¬ (k % 2 = 0 ∧ k ∣ j - k / 2) := fun h => hd h.2
        rw [if_neg hd, if_neg c0]
        norm_num
  rw [hd, Finset.sum_congr rfl ht, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole,
    a240542_P j hn, a240542_N j hn, a240542_md]
  have hS := Finset.card_filter_add_card_filter_not (s := j.divisors.filter (fun e => e * e < 2 * j))
    (fun e => 2 * e * e < j)
  have hS2 := Finset.card_filter_add_card_filter_not (s := j.divisors.filter (fun e => e * e < 2 * j))
    (fun e => e % 2 = 0)
  have hT := Finset.card_filter_add_card_filter_not (s := j.divisors.filter (fun e => 2 * e * e < j))
    (fun e => 2 * e ∣ j)
  rw [Finset.filter_filter, Finset.filter_filter] at hS hS2 hT
  have e1 : j.divisors.filter (fun e => e * e < 2 * j ∧ 2 * e * e < j) =
      j.divisors.filter (fun e => 2 * e * e < j) :=
    Finset.filter_congr (fun e _ => ⟨fun h => h.2, fun h => ⟨by nlinarith, h⟩⟩)
  have e2 : j.divisors.filter (fun e => e * e < 2 * j ∧ ¬ (2 * e * e < j)) =
      j.divisors.filter (fun d => j ≤ 2 * (d * d) ∧ d * d < 2 * j) :=
    Finset.filter_congr (fun e _ => ⟨fun h => ⟨by nlinarith [h.2], h.1⟩, fun h => ⟨h.2, by nlinarith [h.1]⟩⟩)
  have e3 : j.divisors.filter (fun e => e * e < 2 * j ∧ e % 2 = 0) =
      j.divisors.filter (fun e => e % 2 = 0 ∧ e * e < 2 * j) :=
    Finset.filter_congr (fun e _ => and_comm)
  have e4 : j.divisors.filter (fun e => e * e < 2 * j ∧ ¬ (e % 2 = 0)) =
      j.divisors.filter (fun e => e % 2 = 1 ∧ e * e < 2 * j) :=
    Finset.filter_congr (fun e _ => ⟨fun h => ⟨by omega, h.1⟩, fun h => ⟨h.2, by omega⟩⟩)
  have e5 : j.divisors.filter (fun e => 2 * e * e < j ∧ 2 * e ∣ j) =
      j.divisors.filter (fun h => 2 * h ∣ j ∧ 2 * h * h < j) :=
    Finset.filter_congr (fun e _ => and_comm)
  have e6 : j.divisors.filter (fun e => 2 * e * e < j ∧ ¬ (2 * e ∣ j)) =
      j.divisors.filter (fun h => ¬ (2 * h ∣ j) ∧ 2 * h * h < j) :=
    Finset.filter_congr (fun e _ => and_comm)
  rw [e1, e2] at hS
  rw [e3, e4] at hS2
  rw [e5, e6] at hT
  have hE := a240542_E j
  push_cast
  omega

private lemma not_sq_two_sq {b c : ℕ} (hc : 1 ≤ c) : b * b ≠ 2 * (c * c) := by
  intro h
  have hc0 : c ≠ 0 := by omega
  have hcc : c * c ≠ 0 := by positivity
  have hb : b ≠ 0 := by
    rintro rfl
    simp only [Nat.zero_mul] at h
    omega
  have h2 := congrArg (fun x : ℕ => x.factorization 2) h
  simp only [Nat.factorization_mul hb hb, Nat.factorization_mul (two_ne_zero) hcc,
    Nat.factorization_mul hc0 hc0, Finsupp.add_apply] at h2
  have h3 : (2 : ℕ).factorization 2 = 1 := by
    rw [Nat.Prime.factorization Nat.prime_two]
    simp
  omega

private lemma md_odd_iff (j : ℕ) (hj : 1 ≤ j) :
    Odd (md j) ↔ ∃ m : ℕ, j = m * m ∨ j = 2 * (m * m) := by
  classical
  have hj0 : j ≠ 0 := by omega
  set A := j.divisors.filter (fun d => j < d * d ∧ d * d < 2 * j) with hA
  set B := j.divisors.filter (fun d => d * d < j ∧ j < 2 * (d * d)) with hB
  set C := j.divisors.filter (fun d => d * d = j) with hC
  set Ex := j.divisors.filter (fun d => j = 2 * (d * d)) with hEx
  set Dset := j.divisors.filter (fun d => j ≤ 2 * (d * d) ∧ d * d < 2 * j) with hDset
  set D2 := Dset.filter (fun d => ¬ j < d * d) with hD2
  set D3 := D2.filter (fun d => ¬ d * d = j) with hD3
  -- the middle divisors split into the four parts
  have f1 : Dset.filter (fun d => j < d * d) = A := by
    rw [hDset, Finset.filter_filter, hA]
    exact Finset.filter_congr (fun d _ => by
      obtain ⟨X, hX⟩ : ∃ X, d * d = X := ⟨_, rfl⟩
      rw [hX]; omega)
  have f2 : D2.filter (fun d => d * d = j) = C := by
    rw [hD2, hDset, Finset.filter_filter, Finset.filter_filter, hC]
    exact Finset.filter_congr (fun d _ => by
      obtain ⟨X, hX⟩ : ∃ X, d * d = X := ⟨_, rfl⟩
      rw [hX]; omega)
  have f3 : D3.filter (fun d => j = 2 * (d * d)) = Ex := by
    rw [hD3, hD2, hDset, Finset.filter_filter, Finset.filter_filter, Finset.filter_filter, hEx]
    exact Finset.filter_congr (fun d _ => by
      obtain ⟨X, hX⟩ : ∃ X, d * d = X := ⟨_, rfl⟩
      rw [hX]; omega)
  have f4 : D3.filter (fun d => ¬ j = 2 * (d * d)) = B := by
    rw [hD3, hD2, hDset, Finset.filter_filter, Finset.filter_filter, Finset.filter_filter, hB]
    exact Finset.filter_congr (fun d _ => by
      obtain ⟨X, hX⟩ : ∃ X, d * d = X := ⟨_, rfl⟩
      rw [hX]; omega)
  have k1 : Dset.card
      = (Dset.filter (fun d => j < d * d)).card + D2.card :=
    (Finset.card_filter_add_card_filter_not (s := Dset) (fun d => j < d * d)).symm
  have k2 : D2.card = (D2.filter (fun d => d * d = j)).card + D3.card :=
    (Finset.card_filter_add_card_filter_not (s := D2) (fun d => d * d = j)).symm
  have k3 : D3.card = (D3.filter (fun d => j = 2 * (d * d))).card
      + (D3.filter (fun d => ¬ j = 2 * (d * d))).card :=
    (Finset.card_filter_add_card_filter_not (s := D3) (fun d => j = 2 * (d * d))).symm
  rw [f1] at k1
  rw [f2] at k2
  rw [f3, f4] at k3
  -- the two strict parts have the same size
  have hAB : A.card = B.card := by
    apply Finset.card_nbij' (fun d => j / d) (fun e => j / e)
    · intro d hd
      rw [hA, Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd
      rw [hB, Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors]
      obtain ⟨⟨⟨c, rfl⟩, -⟩, h1, h2⟩ := hd
      have hd1 : 1 ≤ d := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.zero_mul] at hj; omega)
      have hc1 : 1 ≤ c := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.mul_zero] at hj; omega)
      simp only [Nat.mul_div_cancel_left c (show 0 < d by omega)]
      exact ⟨⟨Dvd.intro_left d rfl, hj0⟩, by nlinarith, by nlinarith⟩
    · intro e he
      rw [hB, Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at he
      rw [hA, Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors]
      obtain ⟨⟨⟨c, rfl⟩, -⟩, h1, h2⟩ := he
      have he1 : 1 ≤ e := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.zero_mul] at hj; omega)
      have hc1 : 1 ≤ c := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.mul_zero] at hj; omega)
      simp only [Nat.mul_div_cancel_left c (show 0 < e by omega)]
      exact ⟨⟨Dvd.intro_left e rfl, hj0⟩, by nlinarith, by nlinarith⟩
    · intro d hd
      rw [hA, Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd
      obtain ⟨⟨⟨c, rfl⟩, -⟩, h1, h2⟩ := hd
      have hd1 : 1 ≤ d := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.zero_mul] at hj; omega)
      have hc1 : 1 ≤ c := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.mul_zero] at hj; omega)
      show d * c / (d * c / d) = d
      rw [Nat.mul_div_cancel_left c (show 0 < d by omega),
        Nat.mul_div_cancel _ (show 0 < c by omega)]
    · intro e he
      rw [hB, Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at he
      obtain ⟨⟨⟨c, rfl⟩, -⟩, h1, h2⟩ := he
      have he1 : 1 ≤ e := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.zero_mul] at hj; omega)
      have hc1 : 1 ≤ c := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.mul_zero] at hj; omega)
      show e * c / (e * c / e) = e
      rw [Nat.mul_div_cancel_left c (show 0 < e by omega),
        Nat.mul_div_cancel _ (show 0 < c by omega)]
  have hmd : md j = 2 * B.card + C.card + Ex.card := by
    rw [a240542_md j, ← hDset]
    omega
  -- the two leftover parts
  have hCm : ∀ m : ℕ, j = m * m → C = {m} := by
    intro m hm
    rw [hC]
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
    constructor
    · rintro ⟨-, h⟩
      exact Nat.mul_self_inj.1 (by rw [h, hm])
    · rintro rfl
      exact ⟨⟨⟨d, hm⟩, hj0⟩, hm.symm⟩
  have hExm : ∀ m : ℕ, j = 2 * (m * m) → Ex = {m} := by
    intro m hm
    rw [hEx]
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
    constructor
    · rintro ⟨-, h⟩
      refine Nat.mul_self_inj.1 ?_
      omega
    · rintro rfl
      exact ⟨⟨⟨2 * d, by rw [hm]; ring⟩, hj0⟩, hm⟩
  constructor
  · intro hodd
    by_contra hcon
    push Not at hcon
    have hC0 : C = ∅ := by
      rw [hC, Finset.filter_eq_empty_iff]
      intro d hd
      exact fun h => (hcon d).1 h.symm
    have hEx0 : Ex = ∅ := by
      rw [hEx, Finset.filter_eq_empty_iff]
      intro d hd
      exact fun h => (hcon d).2 h
    rw [hmd, hC0, hEx0, Nat.odd_iff] at hodd
    simp only [Finset.card_empty] at hodd
    omega
  · rintro ⟨m, hm | hm⟩
    · have hm1 : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with h | h
        · subst h; simp at hm; omega
        · exact h
      have hEx0 : Ex = ∅ := by
        rw [hEx, Finset.filter_eq_empty_iff]
        intro d hd
        rw [Nat.mem_divisors] at hd
        have hd1 : 1 ≤ d := Nat.pos_of_ne_zero (fun h => by
          rw [h] at hd
          exact hd.2 (Nat.eq_zero_of_zero_dvd hd.1))
        intro hcon
        exact not_sq_two_sq (b := m) (c := d) hd1 (by omega)
      rw [hmd, hCm m hm, hEx0, Nat.odd_iff]
      simp only [Finset.card_singleton, Finset.card_empty]
      omega
    · have hm1 : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with h | h
        · subst h; simp at hm; omega
        · exact h
      have hC0 : C = ∅ := by
        rw [hC, Finset.filter_eq_empty_iff]
        intro d hd hcon
        exact not_sq_two_sq (b := d) (c := m) hm1 (by omega)
      rw [hmd, hC0, hExm m hm, Nat.odd_iff]
      simp only [Finset.card_singleton, Finset.card_empty]
      omega

theorem part_two : ∀ n : ℕ, 1 ≤ n →
    (Odd (a n - a (n - 1)) ↔ ∃ m : ℕ, n = m * m ∨ n = 2 * (m * m)) := by
  intro n hn
  rw [part_one n hn, Int.odd_coe_nat]
  exact md_odd_iff n hn

private lemma sum_consecutive (j k : ℕ) :
    (∑ i ∈ Finset.range k, (j + i)) = k * j + k * (k - 1) / 2 := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have h := Finset.sum_range_id_mul_two k
  omega

private lemma tri_step (k : ℕ) (hk : 1 ≤ k) : k * (k + 1) / 2 = k * (k - 1) / 2 + k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨s, hs⟩ := Nat.even_mul_succ_self (m + 1)
  obtain ⟨t, ht⟩ := Nat.even_mul_succ_self m
  have h1 : (m + 1) * (m + 1 + 1) = (m + 1) * m + 2 * (m + 1) := by ring
  have h2 : m * (m + 1) = (m + 1) * m := by ring
  rw [show m + 1 - 1 = m from rfl]
  omega

private lemma pair_bound {j k n : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k)
    (h : (∑ i ∈ Finset.range k, (j + i)) ≤ n) : j ≤ n ∧ k ≤ n := by
  rw [sum_consecutive] at h
  constructor
  · calc j ≤ k * j := Nat.le_mul_of_pos_left j (by omega)
      _ ≤ n := by omega
  · calc k ≤ k * j := Nat.le_mul_of_pos_right k (by omega)
      _ ≤ n := by omega

private lemma j_card (n k : ℕ) (hk1 : 1 ≤ k) :
    ((Finset.Icc 1 n).filter (fun j => (∑ i ∈ Finset.range k, (j + i)) ≤ n)).card
      = if k * (k + 1) / 2 ≤ n then T n k else 0 := by
  have hfilter : (Finset.Icc 1 n).filter (fun j => (∑ i ∈ Finset.range k, (j + i)) ≤ n)
      = Finset.Icc 1 ((n - k * (k - 1) / 2) / k) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc, sum_consecutive]
    have hcomm : k * j = j * k := Nat.mul_comm k j
    constructor
    · rintro ⟨⟨h1, -⟩, h3⟩
      exact ⟨h1, (Nat.le_div_iff_mul_le (show 0 < k by omega)).2 (by omega)⟩
    · rintro ⟨h1, h2⟩
      have h3 := (Nat.le_div_iff_mul_le (show 0 < k by omega)).1 h2
      have h4 : k * (k - 1) / 2 ≤ n := by
        by_contra hcon
        have : (n - k * (k - 1) / 2) / k = 0 := by
          rw [show n - k * (k - 1) / 2 = 0 from by omega]
          simp
        omega
      refine ⟨⟨h1, ?_⟩, by omega⟩
      calc j ≤ k * j := Nat.le_mul_of_pos_left j (by omega)
        _ ≤ n := by omega
  rw [hfilter, Nat.card_Icc]
  by_cases htri : k * (k + 1) / 2 ≤ n
  · rw [if_pos htri, T]
    have hstep := tri_step k hk1
    have hsplit : n - k * (k - 1) / 2 = (n - k * (k + 1) / 2) + k := by omega
    rw [hsplit, Nat.add_div_right _ (show 0 < k by omega), Nat.add_sub_cancel]
  · rw [if_neg htri]
    have hstep := tri_step k hk1
    have : n - k * (k - 1) / 2 < k := by omega
    rw [Nat.div_eq_of_lt this]

private lemma pair_card (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)).filter
        (fun p => (1 ≤ p.2 ∧ P p.2) ∧ (∑ i ∈ Finset.range p.2, (p.1 + i)) ≤ n)).card
      = ∑ k ∈ (Finset.Icc 1 n).filter (fun k => P k ∧ k * (k + 1) / 2 ≤ n), T n k := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p => p.2) (t := Finset.Icc 1 n)
    (fun p hp => by
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
      exact Finset.mem_coe.2 hp.1.2)]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_Icc] at hk
  have hk1 : 1 ≤ k := hk.1
  have hbij : (((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)).filter
      (fun p => (1 ≤ p.2 ∧ P p.2) ∧ (∑ i ∈ Finset.range p.2, (p.1 + i)) ≤ n)).filter
      (fun p => p.2 = k) =
      if P k then ((Finset.Icc 1 n).filter
        (fun j => (∑ i ∈ Finset.range k, (j + i)) ≤ n)).image (fun j => (j, k)) else ∅ := by
    ext ⟨x, y⟩
    by_cases hP : P k
    · simp only [if_pos hP, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨hxx, -⟩, -, h4⟩, rfl⟩
        exact ⟨x, ⟨hxx, h4⟩, rfl, rfl⟩
      · rintro ⟨b, ⟨hxx, h4⟩, rfl, rfl⟩
        exact ⟨⟨⟨hxx, hk1, hk.2⟩, ⟨hk1, hP⟩, h4⟩, rfl⟩
    · simp only [if_neg hP, Finset.mem_filter, Finset.mem_product, Finset.notMem_empty,
        iff_false, not_and]
      intro h hy
      rw [hy] at h
      exact hP h.2.1.2
  rw [hbij]
  by_cases hP : P k
  · rw [if_pos hP, Finset.card_image_of_injective _ (fun x y h => by simpa using h), j_card n k hk1]
    by_cases htri : k * (k + 1) / 2 ≤ n
    · rw [if_pos htri, if_pos ⟨hP, htri⟩]
    · rw [if_neg htri, if_neg (fun h => htri h.2)]
  · rw [if_neg hP, if_neg (fun h => hP h.1), Finset.card_empty]

private lemma ncard_eq (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    Set.ncard {p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ P p.2 ∧
        (∑ i ∈ Finset.range p.2, (p.1 + i)) ≤ n}
      = ∑ k ∈ (Finset.Icc 1 n).filter (fun k => P k ∧ k * (k + 1) / 2 ≤ n), T n k := by
  classical
  rw [← pair_card n P]
  have hset : {p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ P p.2 ∧
      (∑ i ∈ Finset.range p.2, (p.1 + i)) ≤ n}
      = ↑(((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)).filter
        (fun p => (1 ≤ p.2 ∧ P p.2) ∧ (∑ i ∈ Finset.range p.2, (p.1 + i)) ≤ n)) := by
    ext p
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_product, Finset.mem_Icc]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      obtain ⟨hb1, hb2⟩ := pair_bound h1 h2 h4
      exact ⟨⟨⟨h1, hb1⟩, h2, hb2⟩, ⟨h2, h3⟩, h4⟩
    · rintro ⟨⟨⟨h1, -⟩, -⟩, ⟨h2, h3⟩, h4⟩
      exact ⟨h1, h2, h3, h4⟩
  rw [hset, Set.ncard_coe_finset]

theorem part_three : ∀ n : ℕ, a n =
    (Set.ncard {p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ Odd p.2 ∧
        (∑ i ∈ Finset.range p.2, (p.1 + i)) ≤ n} : ℤ) -
    (Set.ncard {p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ Even p.2 ∧
        (∑ i ∈ Finset.range p.2, (p.1 + i)) ≤ n} : ℤ) := by
  classical
  intro n
  rw [ncard_eq n Odd, ncard_eq n Even]
  have hodd : (Finset.Icc 1 n).filter (fun k => Odd k ∧ k * (k + 1) / 2 ≤ n)
      = ((Finset.Icc 1 n).filter (fun k => k * (k + 1) / 2 ≤ n)).filter (fun k => Odd k) := by
    rw [Finset.filter_filter]
    exact Finset.filter_congr (fun k _ => by tauto)
  have heven : (Finset.Icc 1 n).filter (fun k => Even k ∧ k * (k + 1) / 2 ≤ n)
      = ((Finset.Icc 1 n).filter (fun k => k * (k + 1) / 2 ≤ n)).filter (fun k => Even k) := by
    rw [Finset.filter_filter]
    exact Finset.filter_congr (fun k _ => by tauto)
  have hcast1 : ((∑ k ∈ ((Finset.Icc 1 n).filter (fun k => k * (k + 1) / 2 ≤ n)).filter
        (fun k => Odd k), T n k : ℕ) : ℤ)
      = ∑ k ∈ (Finset.Icc 1 n).filter (fun k => k * (k + 1) / 2 ≤ n),
          (if Odd k then (T n k : ℤ) else 0) := by
    push_cast
    exact Finset.sum_filter _ _
  have hcast2 : ((∑ k ∈ ((Finset.Icc 1 n).filter (fun k => k * (k + 1) / 2 ≤ n)).filter
        (fun k => Even k), T n k : ℕ) : ℤ)
      = ∑ k ∈ (Finset.Icc 1 n).filter (fun k => k * (k + 1) / 2 ≤ n),
          (if Even k then (T n k : ℤ) else 0) := by
    push_cast
    exact Finset.sum_filter _ _
  rw [hodd, heven, hcast1, hcast2, ← Finset.sum_sub_distrib, a]
  refine Finset.sum_congr rfl fun k hk => ?_
  rcases Nat.even_or_odd k with hpar | hpar
  · rw [if_neg (by simpa [Nat.not_odd_iff_even] using hpar), if_pos hpar,
      Odd.neg_one_pow (by simpa using hpar.add_one)]
    ring
  · rw [if_pos hpar, if_neg (by simpa [Nat.not_even_iff_odd] using hpar),
      Even.neg_one_pow (by simpa using hpar.add_one)]
    ring

end A240542C2

theorem OMA.solution : type_of% @OMA.S_oeis_a240542_c2.main := by
  exact ⟨A240542C2.part_one, A240542C2.part_two, A240542C2.part_three⟩
