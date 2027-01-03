import OMAStatements.S_oeis_a337484_c2

/-!
Proof of `OMA.S_oeis_a337484_c2.main`.

Credits: @pankajarm; extending @agchua (parent statement `statements/oeis-a337484.lean`,
PR 16790, and first proof, PR 18887), @jeanibarz (shorter proof, PR 58431), and
@algiadev8 (current shortest proof on `main`, `proofs/oeis-a337484.lean`).

Proof overview:
1. Reuse the parent proof's bijection decomposition `a m + 2 * inc m = comp m`,
   `comp (p + 2) = comp (p + 1) + p`, and `inc (p + 3) = inc p + (p - 1) / 2` to prove
   Barker's order-6 recurrence for `n > 6`.
2. Evaluate `a(0..6) = 0, 0, 0, 1, 3, 6, 8` directly by `decide`.
3. Deduce Barker's rational generating function identity in `PowerSeries ℤ` coefficient by
   coefficient from `a(0..6)` and the recurrence for `n > 6`.
-/

namespace OMA.S_oeis_a337484_c2_Proof

open OMA.S_oeis_a337484_c2 PowerSeries

private theorem parent_rec : ∀ n : ℕ, 6 < n →
    (a n : ℤ) = (a (n - 1) : ℤ) + (a (n - 2) : ℤ) - (a (n - 4) : ℤ) - (a (n - 5) : ℤ)
      + (a (n - 6) : ℤ) := by
  obtain ⟨B, hB⟩ : ∃ B : ℕ → Finset (ℕ × ℕ × ℕ),
      ∀ m, B m = Finset.Icc 1 m ×ˢ Finset.Icc 1 m ×ˢ Finset.Icc 1 m := ⟨_, fun _ => rfl⟩
  obtain ⟨comp, hcomp⟩ : ∃ f : ℕ → ℕ, ∀ m,
      f m = ((B m).filter (fun t : ℕ × ℕ × ℕ => t.1 + t.2.1 + t.2.2 = m)).card :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨inc, hinc⟩ : ∃ f : ℕ → ℕ, ∀ m,
      f m = ((B m).filter (fun t : ℕ × ℕ × ℕ =>
        t.1 + t.2.1 + t.2.2 = m ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2)).card := ⟨_, fun _ => rfl⟩
  have L1 : ∀ m, a m + 2 * inc m = comp m := by
    intro m
    have : ((B m).filter (fun t : ℕ × ℕ × ℕ =>
        t.1 + t.2.1 + t.2.2 = m ∧ t.1 > t.2.1 ∧ t.2.1 > t.2.2)).card = inc m := by
      rw [hinc]
      apply Finset.card_nbij' (fun t => (t.2.2, t.2.1, t.1)) (fun t => (t.2.2, t.2.1, t.1)) <;>
        intro x hx <;> simp [hB] at hx ⊢ <;> omega
    rw [hcomp, two_mul]
    nth_rw 2 [← this]
    rw [hinc, hB]
    unfold a
    simp only [Finset.card_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    split_ifs <;> omega
  have L3 : ∀ p, comp (p + 2) = comp (p + 1) + p := by
    intro p
    rw [hcomp, hcomp, ← Finset.card_filter_add_card_filter_not (fun t : ℕ × ℕ × ℕ => t.1 = 1),
      Finset.filter_filter, Finset.filter_filter, add_comm]
    congr 1
    · apply Finset.card_nbij' (fun t => (t.1 - 1, t.2.1, t.2.2)) (fun t => (t.1 + 1, t.2.1, t.2.2)) <;>
        intro x hx <;> simp [hB, Prod.ext_iff] at hx ⊢ <;> omega
    · refine Eq.trans ?_ (Finset.card_range p)
      symm
      apply Finset.card_nbij' (fun y => (1, y + 1, p - y)) (fun t => t.2.1 - 1) <;>
        intro x hx <;> simp [hB, Prod.ext_iff] at hx ⊢ <;> omega
  have L4 : ∀ p, inc (p + 3) = inc p + (p - 1) / 2 := by
    intro p
    rw [hinc, hinc, ← Finset.card_filter_add_card_filter_not (fun t : ℕ × ℕ × ℕ => t.1 = 1),
      Finset.filter_filter, Finset.filter_filter, add_comm]
    congr 1
    · apply Finset.card_nbij' (fun t => (t.1 - 1, t.2.1 - 1, t.2.2 - 1))
        (fun t => (t.1 + 1, t.2.1 + 1, t.2.2 + 1)) <;>
        intro x hx <;> simp [hB, Prod.ext_iff] at hx ⊢ <;> omega
    · refine Eq.trans ?_ (Finset.card_range _)
      symm
      apply Finset.card_nbij' (fun y => (1, y + 2, p - y)) (fun t => t.2.1 - 2) <;>
        intro x hx <;> simp [hB, Prod.ext_iff] at hx ⊢ <;> omega
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 7 := ⟨n - 7, by omega⟩
  simp only [show k + 7 - 1 = k + 6 by omega, show k + 7 - 2 = k + 5 by omega,
    show k + 7 - 4 = k + 3 by omega, show k + 7 - 5 = k + 2 by omega,
    show k + 7 - 6 = k + 1 by omega]
  have := L1 (k + 7)
  have := L1 (k + 6)
  have := L1 (k + 5)
  have := L1 (k + 3)
  have := L1 (k + 2)
  have := L1 (k + 1)
  have := L3 (k + 5)
  have := L3 (k + 4)
  have := L3 (k + 3)
  have := L3 (k + 2)
  have := L3 (k + 1)
  have := L3 k
  have := L4 (k + 4)
  have := L4 (k + 3)
  have := L4 (k + 2)
  have := L4 (k + 1)
  simp only [add_assoc, Nat.reduceAdd] at *
  omega

private theorem init_vals :
    a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 1 ∧ a 4 = 3 ∧ a 5 = 6 ∧ a 6 = 8 := by
  decide

private lemma coeff_mul_X_pow_eq (n k : ℕ) (f : PowerSeries ℤ) :
    coeff n (f * X ^ k) = if k ≤ n then coeff (n - k) f else 0 := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← mul_assoc, mul_comm f X, mul_assoc]
    cases n with
    | zero => simp [coeff_zero_eq_constantCoeff]
    | succ m =>
      rw [coeff_succ_X_mul, ih m]
      simp only [Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub]

private theorem barker_gf :
    PowerSeries.mk (fun n => (a n : ℤ)) *
      ((1 - X) ^ 3 * (1 + X) * (1 + X + X ^ 2)) =
      X ^ 3 * (1 + 2 * X + 2 * X ^ 2 - X ^ 3) := by
  have hden : ((1 - X : PowerSeries ℤ) ^ 3 * (1 + X) * (1 + X + X ^ 2)) =
      1 - X - X ^ 2 + X ^ 4 + X ^ 5 - X ^ 6 := by ring
  have hnum : (X : PowerSeries ℤ) ^ 3 * (1 + 2 * X + 2 * X ^ 2 - X ^ 3) =
      X ^ 3 + C 2 * X ^ 4 + C 2 * X ^ 5 - X ^ 6 := by
    simp only [map_ofNat]; ring
  rw [hden, hnum]
  set A : PowerSeries ℤ := PowerSeries.mk (fun n => (a n : ℤ))
  have hmul : A * (1 - X - X ^ 2 + X ^ 4 + X ^ 5 - X ^ 6) =
      A - A * X ^ 1 - A * X ^ 2 + A * X ^ 4 + A * X ^ 5 - A * X ^ 6 := by ring
  rw [hmul]
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := init_vals
  ext n
  simp only [map_add, map_sub, coeff_mul_X_pow_eq, coeff_C_mul, coeff_X_pow, A, coeff_mk]
  by_cases hn : 6 < n
  · have hrec := parent_rec n hn
    have h1n : 1 ≤ n := by omega
    have h2n : 2 ≤ n := by omega
    have h4n : 4 ≤ n := by omega
    have h5n : 5 ≤ n := by omega
    have h6n : 6 ≤ n := by omega
    have hne3 : n ≠ 3 := by omega
    have hne4 : n ≠ 4 := by omega
    have hne5 : n ≠ 5 := by omega
    have hne6 : n ≠ 6 := by omega
    simp only [h1n, h2n, h4n, h5n, h6n, hne3, hne4, hne5, hne6, ↓reduceIte, mul_zero,
      add_zero, sub_zero]
    omega
  · interval_cases n <;> simp [h0, h1, h2, h3, h4, h5, h6]

end OMA.S_oeis_a337484_c2_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a337484_c2.main :=
  ⟨OMA.S_oeis_a337484_c2_Proof.parent_rec,
   OMA.S_oeis_a337484_c2_Proof.barker_gf,
   OMA.S_oeis_a337484_c2_Proof.init_vals⟩
