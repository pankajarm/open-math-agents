import OMAStatements.S_oeis_a224670_c2
import Mathlib

/-
Route. A matrix is its list of rows; its subblocks are idempotent exactly when consecutive rows
are `compatible` (`block_iff`, `good_iff`). Splitting off the first row (Fin.cons) gives that the
number of row lists starting with a row `r` is `completions n r` (`P_eq`), so the count of the
matrices is `term n` (`card_eq`). The three formulas for `term` are the former edition's proof
(proofs/oeis-a224670.lean, merged upstream), copied with credit and the namespace renamed.
-/

open PowerSeries

namespace OMA.P_oeis_a224670_c2

open OMA.S_oeis_a224670_c2

lemma block_iff (a b c d : ℕ) :
    (!![(a : ℤ), (b : ℤ); (c : ℤ), (d : ℤ)] * !![(a : ℤ), (b : ℤ); (c : ℤ), (d : ℤ)] =
        !![(a : ℤ), (b : ℤ); (c : ℤ), (d : ℤ)]) ↔ idempotent a b c d = true := by
  rw [Matrix.mul_fin_two, idempotent, decide_eq_true_eq]
  constructor
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    have h01 := congrFun (congrFun h 0) 1
    have h10 := congrFun (congrFun h 1) 0
    have h11 := congrFun (congrFun h 1) 1
    simp at h00 h01 h10 h11
    exact ⟨by exact_mod_cast h00, by exact_mod_cast h01, by exact_mod_cast h10,
      by exact_mod_cast h11⟩
  · rintro ⟨h1, h2, h3, h4⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    · exact_mod_cast h1
    · exact_mod_cast h2
    · exact_mod_cast h3
    · exact_mod_cast h4

/-- Consecutive rows are compatible. -/
abbrev chain {n : ℕ} (M : Fin (n + 1) → Row) : Prop :=
  ∀ i : Fin n, compatible (M i.castSucc) (M i.succ) = true

lemma good_iff {n : ℕ} (M : Fin (n + 1) → Fin 3 → Fin 3) :
    (∀ i : Fin n, ∀ j : Fin 2, subblock M i j * subblock M i j = subblock M i j) ↔ chain M := by
  simp only [chain, compatible, decide_eq_true_eq, subblock, block_iff]

lemma chain_cons {n : ℕ} (r : Row) (g : Fin (n + 1) → Row) :
    chain (Fin.cons r g : Fin (n + 2) → Row) ↔ compatible r (g 0) = true ∧ chain g := by
  simp only [chain]
  rw [Fin.forall_fin_succ]
  simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.succ_zero_eq_one, Fin.cons_succ]
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨by simpa using h0, fun i => ?_⟩
    exact h i
  · rintro ⟨h0, h⟩
    refine ⟨by simpa using h0, fun i => ?_⟩
    exact h i

lemma sum_cons {β : Type*} [Fintype β] (n : ℕ) (f : (Fin (n + 1) → β) → ℕ) :
    ∑ x, f x = ∑ r : β, ∑ y : Fin n → β, f (Fin.cons r y) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => β) _ _ (fun _ => rfl)).symm

/-- Row lists of length `n + 1` starting with `r`, consecutive rows compatible. -/
def P (n : ℕ) (r : Row) : ℕ :=
  ∑ g : Fin n → Row, if chain (Fin.cons r g : Fin (n + 1) → Row) then 1 else 0

lemma P_eq (n : ℕ) (r : Row) : P n r = completions n r := by
  induction n generalizing r with
  | zero =>
    simp [P, completions]
  | succ n ih =>
    rw [P, sum_cons, completions]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [← ih s, P]
    by_cases h : compatible r s = true
    · simp only [h, if_true]
      refine Finset.sum_congr rfl (fun g _ => ?_)
      simp only [chain_cons, Fin.cons_zero, h, true_and]
    · simp only [h]
      refine Finset.sum_eq_zero (fun g _ => ?_)
      simp [chain_cons, h]

lemma card_eq (n : ℕ) : (idemMatrices n).card = term n := by
  rw [idemMatrices, Finset.card_filter, term, sum_cons]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [← P_eq, P]
  refine Finset.sum_congr rfl (fun g _ => ?_)
  simp only [good_iff]

private theorem term_rec (k : ℕ) :
    term (k+6) + 5 * term (k+4) + term (k+1) = 4 * term (k+5) + term (k+3) + 2 * term (k+2) := by
  have h (r : Row) : completions (k+6) r + 5 * completions (k+4) r + completions (k+1) r =
      4 * completions (k+5) r + completions (k+3) r + 2 * completions (k+2) r := by
    induction k generalizing r with
    | zero => revert r; decide +kernel
    | succ k ih =>
      rw [completions.eq_2 (n := k+6), completions.eq_2 (n := k+4), completions.eq_2 (n := k+1),
        completions.eq_2 (n := k+5), completions.eq_2 (n := k+3), completions.eq_2 (n := k+2)]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => by split_ifs <;> simp [ih]
  simp only [term, Finset.mul_sum, ← Finset.sum_add_distrib, h]

private theorem term_vals :
    term 1 = 25 ∧ term 2 = 50 ∧ term 3 = 76 ∧ term 4 = 123 ∧ term 5 = 191 := by
  decide +kernel

private def G : ℕ → ℤ
  | 0 => 20
  | 1 => 20
  | n+2 => G (n+1) + G n

private theorem F_eq_G (n : ℕ) :
    2 * Real.sqrt 5 * (-(1 - Real.sqrt 5)^(1+n) + (1 + Real.sqrt 5)^(1+n)) / 2^n = G n := by
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  induction n using Nat.twoStepInduction with
  | zero | one => simp only [G]; field_simp; push_cast; linear_combination 4 * hs
  | more n ih₀ ih₁ =>
    simp only [G]
    push_cast
    rw [← ih₀, ← ih₁, show 1 + (n+2) = (1+n) + 2 by omega, show 1 + (n+1) = (1+n) + 1 by omega,
      pow_add _ (1+n) 2, pow_add _ (1+n) 2, show (1 - Real.sqrt 5)^2 = 2 * (1 - Real.sqrt 5) + 4 by
        linear_combination hs, show (1 + Real.sqrt 5)^2 = 2 * (1 + Real.sqrt 5) + 4 by linear_combination hs]
    field_simp
    ring

private theorem term_closed (n : ℕ) (hn : 0 < n) :
    (term n : ℝ) = -2 + 2 * (1 + n) + (1 + n) * (2 + n) / 2 + G n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h5 : n ≤ 5
    · obtain ⟨t1, t2, t3, t4, t5⟩ := term_vals
      interval_cases n <;> simp [t1, t2, t3, t4, t5, G] <;> norm_num
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n-6, by omega⟩
    have r : (term (m+6) : ℝ) + 5 * term (m+4) + term (m+1) =
        4 * term (m+5) + term (m+3) + 2 * term (m+2) := by exact_mod_cast term_rec m
    have g (k : ℕ) : (G (k+2) : ℝ) = G (k+1) + G k := by simp [G]
    rw [ih (m+5) (by omega) (by omega), ih (m+4) (by omega) (by omega), ih (m+3) (by omega) (by omega),
      ih (m+2) (by omega) (by omega), ih (m+1) (by omega) (by omega)] at r
    push_cast at r ⊢
    linear_combination r - g (m+4) + 3 * g (m+3) - 3 * g (m+2) + g (m+1)

end OMA.P_oeis_a224670_c2

open OMA.S_oeis_a224670_c2 OMA.P_oeis_a224670_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a224670_c2.main := by
  -- the count (new); the three formulas as in the former edition's proof
  refine ⟨card_eq, ?_⟩
  obtain ⟨t1, t2, t3, t4, t5⟩ := term_vals
  refine ⟨?_, fun n hn => ?_, fun n hn => ?_⟩
  · ext n
    rw [show ((1 - X)^3 * (1 - X - X^2) : ℚ⟦X⟧) = 1 - C 4 * X^1 + C 5 * X^2 - X^3 - C 2 * X^4 + X^5 by
        simp only [map_ofNat]; ring,
      show (X * (25 - 50*X + X^2 + 44*X^3 - 21*X^4) : ℚ⟦X⟧) =
        C 25 * X^1 - C 50 * X^2 + X^3 + C 44 * X^4 - C 21 * X^5 by simp only [map_ofNat]; ring]
    simp only [sub_mul, add_mul, one_mul, mul_assoc, map_sub, map_add, coeff_C_mul, coeff_X_pow_mul',
      coeff_mk, series, coeff_X_pow]
    rcases n with _|_|_|_|_|_|n
    iterate 6 norm_num [t1, t2, t3, t4, t5]
    simp (disch := omega) only [if_pos, if_neg, Nat.add_sub_cancel, add_zero, sub_zero, mul_zero,
      show n+1+1+1+1+1+1-2 = n+4 from rfl, show n+1+1+1+1+1+1-3 = n+3 from rfl,
      show n+1+1+1+1+1+1-4 = n+2 from rfl, show n+1+1+1+1+1+1-5 = n+1 from rfl]
    linear_combination (by exact_mod_cast term_rec n : (term (n+6) : ℚ) + 5 * term (n+4) + term (n+1) =
        4 * term (n+5) + term (n+3) + 2 * term (n+2))
  · rw [term_closed n hn, ← F_eq_G n, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, zpow_natCast]
    field_simp
    ring
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n-6, by omega⟩
    show (term (m+6) : ℤ) = 4 * term (m+5) - 5 * term (m+4) + term (m+3) + 2 * term (m+2) - term (m+1)
    have := term_rec m
    omega
