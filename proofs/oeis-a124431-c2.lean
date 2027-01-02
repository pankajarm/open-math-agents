import OMAStatements.S_oeis_a124431_c2
import Mathlib

/-!
# Proof of `oeis-a124431-c2` (Explicit binomial-sum generating function and Mathar's recurrence)

- Part 1 (`part1`): Word-for-word parent ODE proof of Mathar's recurrence for the algebraic
  generating-function proxy `a`, preserved from `@Genbox` (PR 33751), `@PrimordialAA` (earlier
  shortening on `main`), and `@mikkolaaks0` (PR 292477, current proof on `main`).
- Part 2 (`part2`): Proof that `(aBinom n : ℚ) = a n` for all `n : ℕ`. Splitting the binomial sum
  by the parity of `n + k` into `F0` (even `n + k`) and `F1` (odd `n + k`):
  1. Pascal's identity gives the exact relation `2 * X * F1 = (1 - 2 * X + X ^ 2) * F0 - 1`.
  2. A closed-form creative-telescoping identity on `F(m, k) = 2^k * C(m, k)^2` with certificate
     `G(m, k) = 4 * (2*m - k - 1) * F(m - 1, k)` proves `2 * R * D F0 + D R * F0 = 0`, hence
     `D (F0 ^ 2 * R) = 0`, `F0 ^ 2 * R = 1`, and `F0 * S = 1`.
  3. Combining (1) and (2) yields `X * (F0 + F1) = (-1 + 4 * X - X ^ 2 + S) * (2 - 8 * X + 2 * X ^ 2)⁻¹`,
     whose `(n + 1)`-th coefficient is `(aBinom n : ℚ) = a n`.
- Part 3 (`part3`): Mathar's conjectured recurrence directly for the NAME-defined binomial sum
  `aBinom` in `ℤ`, immediate from Parts 1 and 2.

Credit: `@pankajarm`; extending `@vivanpoddar` (PR 18746), `@Genbox` (PR 33751), `@PrimordialAA`
(earlier shortening on `main`), and `@mikkolaaks0` (PR 292477, current proof on `main`).
-/

namespace A124431C2

open PowerSeries OMA.S_oeis_a124431_c2

private noncomputable abbrev D := d⁄dX ℚ

private lemma ode (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

private lemma S_sq_eq_R : S ^ 2 = R := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  rw [S, ← coe_substAlgHom u, ← map_pow, sq, ← binomialSeries_add,
    show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
    binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
  ring

private lemma S_const : constantCoeff S = 1 := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have hzero : constantCoeff (R - 1) = 0 := by simp [R]
  rw [S, ← coeff_zero_eq_constantCoeff, PowerSeries.coeff_subst' u, finsum_eq_single _ 0]
  · simp [PowerSeries.binomialSeries]
  · intro d hd
    rw [coeff_zero_eq_constantCoeff, map_pow, hzero, zero_pow hd, smul_zero]

private lemma part1 : ∀ n : ℕ, 4 ≤ n →
    ((n : ℚ) + 1) * a n + (-4 * (n : ℚ) - 2) * a (n - 1) + (2 * (n : ℚ) - 2) * a (n - 2)
      + (-4 * (n : ℚ) + 10) * a (n - 3) + ((n : ℚ) - 3) * a (n - 4) = 0 := by
  have s : S ^ 2 = R := S_sq_eq_R
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  generalize e : (_ * _⁻¹ : ℚ⟦X⟧) = A
  have q :
      C 4 * D A - C 16 * D A * X + C 8 * D A * X ^ 2 - C 16 * D A * X ^ 3 + C 4 * D A * X ^ 4
        - C 8 * A + C 8 * A * X ^ 2 =
      C 4 - C 4 * X ^ 2 := by
    refine mul_left_cancel₀ (a := (1 - 4 * X + X ^ 2 : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp [map_ofNat])) ?_
    have h := ode S 1
      (A * (2 - 8 * X + 2 * X ^ 2) - (-1 + 4 * X - X ^ 2))
      (by rw [← e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    simp [s, R, ← map_ofNat C] at h
    simp only [map_ofNat] at h ⊢
    linear_combination h
  have c := congrArg (coeff (k + 4)) q
  simp [coeff_mul_X_pow', coeff_derivative] at c ⊢
  linear_combination 1 / 4 * c

private def binomZ (m k : ℤ) : ℚ :=
  if 0 ≤ m ∧ 0 ≤ k then (Nat.choose m.toNat k.toNat : ℚ) else 0

private lemma binomZ_of_neg_left {m k : ℤ} (hm : m < 0) : binomZ m k = 0 := by
  simp [binomZ, show ¬ 0 ≤ m by omega]

private lemma binomZ_of_neg_right {m k : ℤ} (hk : k < 0) : binomZ m k = 0 := by
  simp [binomZ, show ¬ 0 ≤ k by omega]

private lemma binomZ_of_lt {m k : ℤ} (h : m < k) : binomZ m k = 0 := by
  unfold binomZ
  split_ifs with h0
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp
  · rfl

private lemma binomZ_zero_right {m : ℤ} (hm : 0 ≤ m) : binomZ m 0 = 1 := by
  simp [binomZ, hm]

private lemma binomZ_one_right {m : ℤ} (hm : 0 ≤ m) : binomZ m 1 = (m : ℚ) := by
  simp only [binomZ, hm, show (0 : ℤ) ≤ 1 by omega, and_self, ↓reduceIte, Int.toNat_one,
    Nat.choose_one_right]
  exact_mod_cast Int.toNat_of_nonneg hm

private lemma binomZ_pascal {m k : ℤ} (hm : 1 ≤ m) :
    binomZ m k = binomZ (m - 1) (k - 1) + binomZ (m - 1) k := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · simp [binomZ_of_neg_right hk, binomZ_of_neg_right (show k - 1 < 0 by omega)]
  · simp [binomZ_zero_right (by omega : (0 : ℤ) ≤ m),
      binomZ_zero_right (by omega : (0 : ℤ) ≤ m - 1),
      binomZ_of_neg_right (by omega : (-1 : ℤ) < 0)]
  · simp only [binomZ, show (0 : ℤ) ≤ m by omega, show (0 : ℤ) ≤ k by omega,
      show (0 : ℤ) ≤ m - 1 by omega, show (0 : ℤ) ≤ k - 1 by omega, and_self, ↓reduceIte]
    have hm1 : m.toNat = (m - 1).toNat + 1 := by omega
    have hk1 : k.toNat = (k - 1).toNat + 1 := by omega
    rw [hm1, hk1, Nat.choose_succ_succ]
    push_cast
    ring

private lemma binomZ_absorb {m k : ℤ} (hm : 0 ≤ m) :
    (k : ℚ) * binomZ m k = ((m - k + 1 : ℤ) : ℚ) * binomZ m (k - 1) := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · simp [binomZ_of_neg_right hk, binomZ_of_neg_right (show k - 1 < 0 by omega)]
  · simp [binomZ_of_neg_right (by omega : (-1 : ℤ) < 0)]
  · simp only [binomZ, hm, show (0 : ℤ) ≤ k by omega, show (0 : ℤ) ≤ k - 1 by omega,
      and_self, ↓reduceIte]
    by_cases hkm : k ≤ m
    · have hk1 : k.toNat = (k - 1).toNat + 1 := by omega
      have hsub : m.toNat - (k - 1).toNat = (m - k + 1).toNat := by omega
      have hnat : (k - 1).toNat + 1 = k.toNat := by omega
      have hchoose := Nat.choose_succ_right_eq m.toNat (k - 1).toNat
      have hcast : ((Nat.choose m.toNat ((k - 1).toNat + 1) * ((k - 1).toNat + 1) : ℕ) : ℚ) =
          ((Nat.choose m.toNat (k - 1).toNat * (m.toNat - (k - 1).toNat) : ℕ) : ℚ) := by
        exact_mod_cast hchoose
      rw [hnat, hsub] at hcast
      push_cast at hcast
      have hk_q : (k.toNat : ℚ) = (k : ℚ) := by
        exact_mod_cast Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ k)
      have hmk_q : ((m - k + 1).toNat : ℚ) = ((m - k + 1 : ℤ) : ℚ) := by
        exact_mod_cast Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ m - k + 1)
      rw [hk_q, hmk_q] at hcast
      linarith
    · by_cases hkeq : k = m + 1
      · subst hkeq
        have hlt : m.toNat < (m + 1).toNat := by omega
        rw [Nat.choose_eq_zero_of_lt hlt]
        simp
      · have h1 : m.toNat < k.toNat := by omega
        have h2 : m.toNat < (k - 1).toNat := by omega
        rw [Nat.choose_eq_zero_of_lt h1, Nat.choose_eq_zero_of_lt h2]
        simp

private def F (m k : ℤ) : ℚ :=
  if 0 ≤ k then (2 : ℚ) ^ k.toNat * (binomZ m k) ^ 2 else 0

private def H (m k : ℤ) : ℚ :=
  if 0 ≤ k then (2 : ℚ) ^ k.toNat * binomZ m k * binomZ (m + 1) k else 0

private lemma F_of_neg_left {m k : ℤ} (hm : m < 0) : F m k = 0 := by
  simp [F, binomZ_of_neg_left hm]

private lemma F_of_neg_right {m k : ℤ} (hk : k < 0) : F m k = 0 := by
  simp [F, show ¬ 0 ≤ k by omega]

private lemma F_of_lt {m k : ℤ} (h : m < k) : F m k = 0 := by
  simp [F, binomZ_of_lt h]

private lemma H_of_neg_left {m k : ℤ} (hm : m < 0) : H m k = 0 := by
  simp [H, binomZ_of_neg_left hm]

private lemma H_of_neg_right {m k : ℤ} (hk : k < 0) : H m k = 0 := by
  simp [H, show ¬ 0 ≤ k by omega]

private lemma H_of_lt {m k : ℤ} (h : m < k) : H m k = 0 := by
  simp [H, binomZ_of_lt h]

private lemma F_zero_right {m : ℤ} (hm : 0 ≤ m) : F m 0 = 1 := by
  simp [F, binomZ_zero_right hm]

private lemma F_one_right {m : ℤ} (hm : 0 ≤ m) : F m 1 = 2 * (m : ℚ) ^ 2 := by
  simp [F, binomZ_one_right hm]

private lemma zeilberger_pointwise (m k : ℤ) :
    let n : ℤ := 2 * m - k - 1
    ((n + 1 : ℤ) : ℚ) * F m k
      - 2 * ((2 * n + 1 : ℤ) : ℚ) * F (m - 1) (k - 1)
      + 2 * (n : ℚ) * F (m - 1) k
      - 2 * ((2 * n - 1 : ℤ) : ℚ) * F (m - 2) (k - 1)
      + ((n - 1 : ℤ) : ℚ) * F (m - 2) k
    = 4 * (n : ℚ) * F (m - 1) k - 4 * (n : ℚ) * F (m - 2) (k - 2) := by
  intro n
  by_cases hk0 : k < 0
  · simp [F_of_neg_right hk0, F_of_neg_right (show k - 1 < 0 by omega),
      F_of_neg_right (show k - 2 < 0 by omega)]
  · by_cases hm0 : m < 0
    · simp [F_of_neg_left hm0, F_of_neg_left (show m - 1 < 0 by omega),
        F_of_neg_left (show m - 2 < 0 by omega)]
    · by_cases hm1 : m = 0
      · subst hm1
        by_cases hk0' : k = 0
        · subst hk0'
          simp [n, F_of_neg_left (by omega : (-1 : ℤ) < 0),
            F_of_neg_left (by omega : (-2 : ℤ) < 0)]
        · have hlt : (0 : ℤ) < k := by omega
          simp [F_of_lt hlt, F_of_neg_left (by omega : (-1 : ℤ) < 0),
            F_of_neg_left (by omega : (-2 : ℤ) < 0)]
      · by_cases hm2 : m = 1
        · subst hm2
          rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with rfl | rfl | hk2
          · simp [n, F_zero_right (by omega : (0 : ℤ) ≤ 1),
              F_zero_right (by omega : (0 : ℤ) ≤ 0),
              F_of_neg_right (by omega : (-1 : ℤ) < 0),
              F_of_neg_right (by omega : (-2 : ℤ) < 0),
              F_of_neg_left (by omega : (-1 : ℤ) < 0)]
            norm_num
          · simp [n, F_one_right (by omega : (0 : ℤ) ≤ 1),
              F_zero_right (by omega : (0 : ℤ) ≤ 0),
              F_of_lt (by omega : (0 : ℤ) < 1),
              F_of_neg_left (by omega : (-1 : ℤ) < 0)]
          · simp [F_of_lt (by omega : (1 : ℤ) < k),
              F_of_lt (by omega : (0 : ℤ) < k - 1),
              F_of_lt (by omega : (0 : ℤ) < k),
              F_of_neg_left (by omega : (-1 : ℤ) < 0)]
        · have hmge2 : 2 ≤ m := by omega
          rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with rfl | rfl | hk2
          · simp only [zero_sub, show (0 : ℤ) - 2 = -2 by omega,
              F_zero_right (by omega : (0 : ℤ) ≤ m),
              F_zero_right (by omega : (0 : ℤ) ≤ m - 1),
              F_zero_right (by omega : (0 : ℤ) ≤ m - 2),
              F_of_neg_right (by omega : (-1 : ℤ) < 0),
              F_of_neg_right (by omega : (-2 : ℤ) < 0)]
            push_cast [n]
            ring
          · simp only [sub_self, show (1 : ℤ) - 2 = -1 by omega,
              F_one_right (by omega : (0 : ℤ) ≤ m),
              F_one_right (by omega : (0 : ℤ) ≤ m - 1),
              F_one_right (by omega : (0 : ℤ) ≤ m - 2),
              F_zero_right (by omega : (0 : ℤ) ≤ m - 1),
              F_zero_right (by omega : (0 : ℤ) ≤ m - 2),
              F_of_neg_right (by omega : (-1 : ℤ) < 0)]
            push_cast [n]
            ring
          · set a := binomZ (m - 2) (k - 2)
            set b := binomZ (m - 2) (k - 1)
            set c := binomZ (m - 2) k
            have h1 : binomZ (m - 1) (k - 1) = a + b := by
              have := binomZ_pascal (m := m - 1) (k := k - 1) (by omega)
              simpa [show m - 1 - 1 = m - 2 by omega, show k - 1 - 1 = k - 2 by omega] using this
            have h2 : binomZ (m - 1) k = b + c := by
              have := binomZ_pascal (m := m - 1) (k := k) (by omega)
              simpa [show m - 1 - 1 = m - 2 by omega] using this
            have h3 : binomZ m k = a + 2 * b + c := by
              rw [binomZ_pascal (by omega), h1, h2]; ring
            have hab : ((k - 1 : ℤ) : ℚ) * b = ((m - k : ℤ) : ℚ) * a := by
              have := binomZ_absorb (m := m - 2) (k := k - 1) (by omega)
              simpa [a, b, show m - 2 - (k - 1) + 1 = m - k by omega,
                show k - 1 - 1 = k - 2 by omega] using this
            have hbc : (k : ℚ) * c = ((m - k - 1 : ℤ) : ℚ) * b := by
              have := binomZ_absorb (m := m - 2) (k := k) (by omega)
              simpa [b, c, show m - 2 - k + 1 = m - k - 1 by omega] using this
            have hpow1 : (2 : ℚ) ^ (k - 1).toNat = 2 * (2 : ℚ) ^ (k - 2).toNat := by
              have : (k - 1).toNat = (k - 2).toNat + 1 := by omega
              rw [this, pow_succ]; ring
            have hpow0 : (2 : ℚ) ^ k.toNat = 4 * (2 : ℚ) ^ (k - 2).toNat := by
              have : k.toNat = (k - 2).toNat + 2 := by omega
              rw [this, pow_add]; ring
            have hk_ne : (k : ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
            simp only [F, show (0 : ℤ) ≤ k by omega, show (0 : ℤ) ≤ k - 1 by omega,
              show (0 : ℤ) ≤ k - 2 by omega, ↓reduceIte, h3, h1, h2, hpow0, hpow1]
            apply mul_left_cancel₀ hk_ne
            push_cast [n] at hab hbc ⊢
            linear_combination
              8 * (2 : ℚ) ^ (k - 2).toNat * ((2 * (m : ℚ) - (k : ℚ)) * a + 2 * b) * hbc
              - 8 * (2 : ℚ) ^ (k - 2).toNat * ((2 * (m : ℚ) - (k : ℚ) - 2) * b) * hab

private lemma pascal_pointwise (m k : ℤ) (hm : 1 ≤ m) :
    F m k - 2 * F (m - 1) (k - 1) + F (m - 1) k - 2 * H (m - 1) k = 0 := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · simp [F_of_neg_right hk, F_of_neg_right (show k - 1 < 0 by omega), H_of_neg_right hk]
  · simp [F_zero_right (by omega : (0 : ℤ) ≤ m), F_zero_right (by omega : (0 : ℤ) ≤ m - 1),
      F_of_neg_right (by omega : (-1 : ℤ) < 0), H, binomZ_zero_right (by omega : (0 : ℤ) ≤ m - 1),
      binomZ_zero_right (by omega : (0 : ℤ) ≤ m)]
    ring
  · have hpow : (2 : ℚ) ^ k.toNat = 2 * (2 : ℚ) ^ (k - 1).toNat := by
      have : k.toNat = (k - 1).toNat + 1 := by omega
      rw [this, pow_succ]; ring
    have hp := binomZ_pascal (m := m) (k := k) hm
    simp only [F, H, show (0 : ℤ) ≤ k by omega, show (0 : ℤ) ≤ k - 1 by omega, ↓reduceIte,
      show m - 1 + 1 = m by omega, hpow, hp]
    ring

private def c0 (n : ℤ) : ℚ :=
  if 0 ≤ n then ∑ m ∈ Finset.range (n.toNat + 2), F (m : ℤ) (2 * (m : ℤ) - n) else 0

private def c1 (n : ℤ) : ℚ :=
  if 0 ≤ n then ∑ m ∈ Finset.range (n.toNat + 2), H (m : ℤ) (2 * (m : ℤ) + 1 - n) else 0

private lemma c0_of_neg {n : ℤ} (hn : n < 0) : c0 n = 0 := by
  simp [c0, show ¬ 0 ≤ n by omega]

private lemma c0_eq_sum_range (n : ℤ) (M : ℕ) (hM : n + 1 ≤ (M : ℤ)) :
    c0 n = ∑ m ∈ Finset.range M, F (m : ℤ) (2 * (m : ℤ) - n) := by
  by_cases hn : 0 ≤ n
  · unfold c0
    rw [if_pos hn]
    have hle : n.toNat + 2 ≤ M ∨ M = n.toNat + 1 := by omega
    rcases hle with hle | rfl
    · refine Finset.sum_subset (Finset.range_mono hle) ?_
      intro m _ hm
      rw [Finset.mem_range] at hm
      exact F_of_lt (by omega)
    · symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
      intro m _ hm
      rw [Finset.mem_range] at hm
      exact F_of_lt (by omega)
  · rw [c0_of_neg (by omega)]
    symm
    apply Finset.sum_eq_zero
    intro m _
    exact F_of_lt (by omega)

private lemma c1_eq_sum_range (n : ℤ) (M : ℕ) (hM : n + 1 ≤ (M : ℤ)) :
    c1 n = ∑ m ∈ Finset.range M, H (m : ℤ) (2 * (m : ℤ) + 1 - n) := by
  by_cases hn : 0 ≤ n
  · unfold c1
    rw [if_pos hn]
    have hle : n.toNat + 2 ≤ M ∨ M = n.toNat + 1 := by omega
    rcases hle with hle | rfl
    · refine Finset.sum_subset (Finset.range_mono hle) ?_
      intro m _ hm
      rw [Finset.mem_range] at hm
      exact H_of_lt (by omega)
    · symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
      intro m _ hm
      rw [Finset.mem_range] at hm
      exact H_of_lt (by omega)
  · simp only [c1, show ¬ 0 ≤ n by omega, ↓reduceIte]
    symm
    apply Finset.sum_eq_zero
    intro m _
    exact H_of_lt (by omega)

private lemma shift_sum_F (n : ℤ) (s : ℕ) (M : ℕ) (hs : s ≤ M) (hM : n + (s : ℤ) + 1 ≤ (M : ℤ)) :
    ∑ m ∈ Finset.range M, F ((m : ℤ) - s) (2 * ((m : ℤ) - s) - n) = c0 n := by
  have hM' : M = s + (M - s) := (Nat.add_sub_of_le hs).symm
  rw [hM', Finset.sum_range_add]
  have hzero : ∑ m ∈ Finset.range s, F ((m : ℤ) - s) (2 * ((m : ℤ) - s) - n) = 0 := by
    apply Finset.sum_eq_zero
    intro m hm
    rw [Finset.mem_range] at hm
    exact F_of_neg_left (by omega)
  rw [hzero, zero_add, c0_eq_sum_range n (M - s) (by omega)]
  apply Finset.sum_congr rfl
  intro m _
  congr 1 <;> omega

private lemma shift_sum_H (n : ℤ) (s : ℕ) (M : ℕ) (hs : s ≤ M) (hM : n + (s : ℤ) + 1 ≤ (M : ℤ)) :
    ∑ m ∈ Finset.range M, H ((m : ℤ) - s) (2 * ((m : ℤ) - s) + 1 - n) = c1 n := by
  have hM' : M = s + (M - s) := (Nat.add_sub_of_le hs).symm
  rw [hM', Finset.sum_range_add]
  have hzero : ∑ m ∈ Finset.range s, H ((m : ℤ) - s) (2 * ((m : ℤ) - s) + 1 - n) = 0 := by
    apply Finset.sum_eq_zero
    intro m hm
    rw [Finset.mem_range] at hm
    exact H_of_neg_left (by omega)
  rw [hzero, zero_add, c1_eq_sum_range n (M - s) (by omega)]
  apply Finset.sum_congr rfl
  intro m _
  congr 1 <;> omega

private lemma c0_recurrence (n : ℕ) :
    ((n : ℚ) + 1) * c0 (n + 1)
      - 2 * (2 * (n : ℚ) + 1) * c0 n
      + 2 * (n : ℚ) * c0 ((n : ℤ) - 1)
      - 2 * (2 * (n : ℚ) - 1) * c0 ((n : ℤ) - 2)
      + ((n : ℚ) - 1) * c0 ((n : ℤ) - 3) = 0 := by
  set M := n + 3
  have hsum : ∑ m ∈ Finset.range M,
      (((n : ℚ) + 1) * F (m : ℤ) (2 * (m : ℤ) - (n + 1))
        - 2 * (2 * (n : ℚ) + 1) * F ((m : ℤ) - 1) (2 * ((m : ℤ) - 1) - n)
        + 2 * (n : ℚ) * F ((m : ℤ) - 1) (2 * ((m : ℤ) - 1) - ((n : ℤ) - 1))
        - 2 * (2 * (n : ℚ) - 1) * F ((m : ℤ) - 2) (2 * ((m : ℤ) - 2) - ((n : ℤ) - 2))
        + ((n : ℚ) - 1) * F ((m : ℤ) - 2) (2 * ((m : ℤ) - 2) - ((n : ℤ) - 3))) =
      ∑ m ∈ Finset.range M,
        (4 * (n : ℚ) * F ((m : ℤ) - 1) (2 * (m : ℤ) - (n + 1))
          - 4 * (n : ℚ) * F ((m : ℤ) - 2) (2 * (m : ℤ) - (n + 1) - 2)) := by
    apply Finset.sum_congr rfl
    intro m _
    have hz := zeilberger_pointwise (m : ℤ) (2 * (m : ℤ) - ((n : ℤ) + 1))
    dsimp only at hz
    have hn_eq : 2 * (m : ℤ) - (2 * (m : ℤ) - ((n : ℤ) + 1)) - 1 = (n : ℤ) := by omega
    rw [hn_eq] at hz
    have eq1 : F ((m : ℤ) - 1) (2 * ((m : ℤ) - 1) - (n : ℤ)) =
        F ((m : ℤ) - 1) (2 * (m : ℤ) - ((n : ℤ) + 1) - 1) := by congr 1; omega
    have eq2 : F ((m : ℤ) - 1) (2 * ((m : ℤ) - 1) - ((n : ℤ) - 1)) =
        F ((m : ℤ) - 1) (2 * (m : ℤ) - ((n : ℤ) + 1)) := by congr 1; omega
    have eq3 : F ((m : ℤ) - 2) (2 * ((m : ℤ) - 2) - ((n : ℤ) - 2)) =
        F ((m : ℤ) - 2) (2 * (m : ℤ) - ((n : ℤ) + 1) - 1) := by congr 1; omega
    have eq4 : F ((m : ℤ) - 2) (2 * ((m : ℤ) - 2) - ((n : ℤ) - 3)) =
        F ((m : ℤ) - 2) (2 * (m : ℤ) - ((n : ℤ) + 1)) := by congr 1; omega
    push_cast at hz ⊢
    rw [eq1, eq2, eq3, eq4]
    exact hz
  have hrhs : ∑ m ∈ Finset.range M,
      (4 * (n : ℚ) * F ((m : ℤ) - 1) (2 * (m : ℤ) - ((n : ℤ) + 1))
        - 4 * (n : ℚ) * F ((m : ℤ) - 2) (2 * (m : ℤ) - ((n : ℤ) + 1) - 2)) = 0 := by
    let g : ℕ → ℚ := fun m => 4 * (n : ℚ) * F ((m : ℤ) - 2) (2 * (m : ℤ) - ((n : ℤ) + 1) - 2)
    have htele : ∑ m ∈ Finset.range M, (g (m + 1) - g m) = g M - g 0 :=
      Finset.sum_range_sub g M
    have hcongr : ∑ m ∈ Finset.range M,
        (4 * (n : ℚ) * F ((m : ℤ) - 1) (2 * (m : ℤ) - ((n : ℤ) + 1))
          - 4 * (n : ℚ) * F ((m : ℤ) - 2) (2 * (m : ℤ) - ((n : ℤ) + 1) - 2)) =
        ∑ m ∈ Finset.range M, (g (m + 1) - g m) := by
      apply Finset.sum_congr rfl
      intro m _
      simp only [g]
      have h1 : (((m + 1 : ℕ) : ℤ) - 2) = (m : ℤ) - 1 := by omega
      have h2 : 2 * ((m + 1 : ℕ) : ℤ) - ((n : ℤ) + 1) - 2 = 2 * (m : ℤ) - ((n : ℤ) + 1) := by omega
      rw [h1, h2]
    rw [hcongr, htele]
    simp only [g]
    rw [F_of_lt (by omega : ((M : ℤ) - 2) < 2 * (M : ℤ) - ((n : ℤ) + 1) - 2),
      F_of_neg_left (by omega : ((0 : ℕ) : ℤ) - 2 < 0)]
    ring
  rw [hrhs] at hsum
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have s0 : ∑ m ∈ Finset.range M, F (m : ℤ) (2 * (m : ℤ) - ((n : ℤ) + 1)) = c0 ((n : ℤ) + 1) :=
    (c0_eq_sum_range ((n : ℤ) + 1) M (by omega)).symm
  have s1 : ∑ m ∈ Finset.range M, F ((m : ℤ) - 1) (2 * ((m : ℤ) - 1) - (n : ℤ)) = c0 (n : ℤ) := by
    simpa using shift_sum_F (n : ℤ) 1 M (by omega) (by omega)
  have s2 : ∑ m ∈ Finset.range M, F ((m : ℤ) - 1) (2 * ((m : ℤ) - 1) - ((n : ℤ) - 1)) =
      c0 ((n : ℤ) - 1) := by
    simpa using shift_sum_F ((n : ℤ) - 1) 1 M (by omega) (by omega)
  have s3 : ∑ m ∈ Finset.range M, F ((m : ℤ) - 2) (2 * ((m : ℤ) - 2) - ((n : ℤ) - 2)) =
      c0 ((n : ℤ) - 2) := by
    simpa using shift_sum_F ((n : ℤ) - 2) 2 M (by omega) (by omega)
  have s4 : ∑ m ∈ Finset.range M, F ((m : ℤ) - 2) (2 * ((m : ℤ) - 2) - ((n : ℤ) - 3)) =
      c0 ((n : ℤ) - 3) := by
    simpa using shift_sum_F ((n : ℤ) - 3) 2 M (by omega) (by omega)
  rw [s0, s1, s2, s3, s4] at hsum
  exact hsum

private lemma c0_c1_rel (n : ℕ) (hn : 1 ≤ n) :
    2 * c1 ((n : ℤ) - 1) = c0 n - 2 * c0 ((n : ℤ) - 1) + c0 ((n : ℤ) - 2) := by
  set M := n + 2
  have hsum : ∑ m ∈ Finset.range M,
      (F (m : ℤ) (2 * (m : ℤ) - (n : ℤ))
        - 2 * F ((m : ℤ) - 1) (2 * ((m : ℤ) - 1) - ((n : ℤ) - 1))
        + F ((m : ℤ) - 1) (2 * ((m : ℤ) - 1) - ((n : ℤ) - 2))
        - 2 * H ((m : ℤ) - 1) (2 * ((m : ℤ) - 1) + 1 - ((n : ℤ) - 1))) = 0 := by
    apply Finset.sum_eq_zero
    intro m _
    by_cases hm0 : m = 0
    · subst hm0
      rw [F_of_neg_right (by omega : 2 * ((0 : ℕ) : ℤ) - (n : ℤ) < 0),
        F_of_neg_left (by omega : ((0 : ℕ) : ℤ) - 1 < 0),
        F_of_neg_left (by omega : ((0 : ℕ) : ℤ) - 1 < 0),
        H_of_neg_left (by omega : ((0 : ℕ) : ℤ) - 1 < 0)]
      ring
    · have hp := pascal_pointwise (m : ℤ) (2 * (m : ℤ) - (n : ℤ)) (by omega)
      have eq1 : F ((m : ℤ) - 1) (2 * ((m : ℤ) - 1) - ((n : ℤ) - 1)) =
          F ((m : ℤ) - 1) (2 * (m : ℤ) - (n : ℤ) - 1) := by congr 1; omega
      have eq2 : F ((m : ℤ) - 1) (2 * ((m : ℤ) - 1) - ((n : ℤ) - 2)) =
          F ((m : ℤ) - 1) (2 * (m : ℤ) - (n : ℤ)) := by congr 1; omega
      have eq3 : H ((m : ℤ) - 1) (2 * ((m : ℤ) - 1) + 1 - ((n : ℤ) - 1)) =
          H ((m : ℤ) - 1) (2 * (m : ℤ) - (n : ℤ)) := by congr 1; omega
      rw [eq1, eq2, eq3]
      exact hp
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have s0 : ∑ m ∈ Finset.range M, F (m : ℤ) (2 * (m : ℤ) - (n : ℤ)) = c0 (n : ℤ) :=
    (c0_eq_sum_range (n : ℤ) M (by omega)).symm
  have s1 : ∑ m ∈ Finset.range M, F ((m : ℤ) - 1) (2 * ((m : ℤ) - 1) - ((n : ℤ) - 1)) =
      c0 ((n : ℤ) - 1) := by
    simpa using shift_sum_F ((n : ℤ) - 1) 1 M (by omega) (by omega)
  have s2 : ∑ m ∈ Finset.range M, F ((m : ℤ) - 1) (2 * ((m : ℤ) - 1) - ((n : ℤ) - 2)) =
      c0 ((n : ℤ) - 2) := by
    simpa using shift_sum_F ((n : ℤ) - 2) 1 M (by omega) (by omega)
  have s3 : ∑ m ∈ Finset.range M, H ((m : ℤ) - 1) (2 * ((m : ℤ) - 1) + 1 - ((n : ℤ) - 1)) =
      c1 ((n : ℤ) - 1) := by
    simpa using shift_sum_H ((n : ℤ) - 1) 1 M (by omega) (by omega)
  rw [s0, s1, s2, s3] at hsum
  linarith

private lemma c0_add_c1_eq_aBinom (n : ℕ) :
    c0 (n : ℤ) + c1 (n : ℤ) = (aBinom n : ℚ) := by
  have heven : c0 (n : ℤ) =
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k => (n + k) % 2 = 0),
        ((2 ^ k * Nat.choose ((n + k) / 2) k * Nat.choose ((n + k + 1) / 2) k : ℕ) : ℚ) := by
    rw [c0_eq_sum_range (n : ℤ) (n + 2) (by omega)]
    have hfilt : ∑ m ∈ Finset.range (n + 2), F (m : ℤ) (2 * (m : ℤ) - (n : ℤ)) =
        ∑ m ∈ (Finset.range (n + 2)).filter (fun m => n ≤ 2 * m ∧ 2 * m ≤ 2 * n),
          F (m : ℤ) (2 * (m : ℤ) - (n : ℤ)) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro m hm hnot
      simp only [Finset.mem_filter, hm, true_and, not_and_or, not_le] at hnot
      rcases hnot with h1 | h2
      · exact F_of_neg_right (by omega)
      · exact F_of_lt (by omega)
    rw [hfilt]
    refine Finset.sum_nbij' (fun m => 2 * m - n) (fun k => (n + k) / 2) ?_ ?_ ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
      omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
      omega
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm
      omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      omega
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm
      have hk_nn : (0 : ℤ) ≤ 2 * (m : ℤ) - (n : ℤ) := by omega
      have hk_nat : (2 * (m : ℤ) - (n : ℤ)).toNat = 2 * m - n := by omega
      have hdiv1 : (n + (2 * m - n)) / 2 = m := by omega
      have hdiv2 : (n + (2 * m - n) + 1) / 2 = m := by omega
      simp only [F, binomZ, hk_nn, show (0 : ℤ) ≤ (m : ℤ) by omega, and_self, ↓reduceIte,
        hk_nat, Int.toNat_natCast, hdiv1, hdiv2]
      push_cast
      ring
  have hodd : c1 (n : ℤ) =
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ (n + k) % 2 = 0),
        ((2 ^ k * Nat.choose ((n + k) / 2) k * Nat.choose ((n + k + 1) / 2) k : ℕ) : ℚ) := by
    rw [c1_eq_sum_range (n : ℤ) (n + 2) (by omega)]
    have hfilt : ∑ m ∈ Finset.range (n + 2), H (m : ℤ) (2 * (m : ℤ) + 1 - (n : ℤ)) =
        ∑ m ∈ (Finset.range (n + 2)).filter (fun m => n ≤ 2 * m + 1 ∧ 2 * m + 1 ≤ 2 * n),
          H (m : ℤ) (2 * (m : ℤ) + 1 - (n : ℤ)) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro m hm hnot
      simp only [Finset.mem_filter, hm, true_and, not_and_or, not_le] at hnot
      rcases hnot with h1 | h2
      · exact H_of_neg_right (by omega)
      · exact H_of_lt (by omega)
    rw [hfilt]
    refine Finset.sum_nbij' (fun m => 2 * m + 1 - n) (fun k => (n + k) / 2) ?_ ?_ ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
      omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
      omega
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm
      omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      omega
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm
      have hk_nn : (0 : ℤ) ≤ 2 * (m : ℤ) + 1 - (n : ℤ) := by omega
      have hk_nat : (2 * (m : ℤ) + 1 - (n : ℤ)).toNat = 2 * m + 1 - n := by omega
      have hdiv1 : (n + (2 * m + 1 - n)) / 2 = m := by omega
      have hdiv2 : (n + (2 * m + 1 - n) + 1) / 2 = m + 1 := by omega
      have hm1 : ((m : ℤ) + 1).toNat = m + 1 := by omega
      simp only [H, binomZ, hk_nn, show (0 : ℤ) ≤ (m : ℤ) by omega,
        show (0 : ℤ) ≤ (m : ℤ) + 1 by omega, and_self, ↓reduceIte,
        hk_nat, Int.toNat_natCast, hm1, hdiv1, hdiv2]
      push_cast
      ring
  rw [heven, hodd, Finset.sum_filter_add_sum_filter_not]
  unfold aBinom
  push_cast
  rfl

private lemma eq_C_of_deriv_eq_zero {P : ℚ⟦X⟧} (hP : D P = 0) : P = C (constantCoeff P) := by
  ext n
  cases n with
  | zero => simp
  | succ k =>
    have hc := congrArg (coeff k) hP
    rw [coeff_derivative, map_zero] at hc
    have hne : ((k : ℚ) + 1) ≠ 0 := by positivity
    have hzero : coeff (k + 1) P = 0 := by
      have : coeff (k + 1) P * ((k : ℚ) + 1) = 0 := by simpa using hc
      exact (mul_eq_zero.mp this).resolve_right hne
    simp [hzero]

private lemma part2 : ∀ n : ℕ, (aBinom n : ℚ) = a n := by
  let F0 : ℚ⟦X⟧ := PowerSeries.mk (fun n => c0 (n : ℤ))
  let F1 : ℚ⟦X⟧ := PowerSeries.mk (fun n => c1 (n : ℤ))
  let FBin : ℚ⟦X⟧ := PowerSeries.mk (fun n => (aBinom n : ℚ))
  have hFBin : FBin = F0 + F1 := by
    ext n
    simp [FBin, F0, F1, c0_add_c1_eq_aBinom]
  have hF0_0 : c0 0 = 1 := by
    rw [c0_eq_sum_range 0 2 (by omega), Finset.sum_range_succ, Finset.sum_range_one]
    simp [F_zero_right (by omega : (0 : ℤ) ≤ 0), F_of_lt (by omega : (1 : ℤ) < 2)]
  have hcoeff_F0 : ∀ k : ℕ, coeff k F0 = c0 (k : ℤ) := fun k => by simp [F0]
  have hcoeff_DF0 : ∀ k : ℕ, coeff k (D F0) = ((k : ℚ) + 1) * c0 ((k : ℤ) + 1) := fun k => by
    rw [coeff_derivative, hcoeff_F0]
    push_cast
    ring
  have hrel : 2 * X * F1 = (1 - 2 * X + X ^ 2) * F0 - 1 := by
    ext n
    cases n with
    | zero =>
      simp [F0, F1, hF0_0]
    | succ k =>
      cases k with
      | zero =>
        have h1 := c0_c1_rel 1 (by omega)
        simp only [Nat.cast_one, sub_self, show (1 : ℤ) - 2 = -1 by omega,
          c0_of_neg (by omega : (-1 : ℤ) < 0), add_zero] at h1
        have hlhs : coeff 1 (2 * X * F1) = 2 * c1 0 := by
          have hexp : 2 * X * F1 = C 2 * (F1 * X) := by simp only [map_ofNat]; ring
          rw [hexp]
          simp [F1]
        have hcoeff : coeff 1 ((1 - 2 * X + X ^ 2) * F0 - 1) = c0 1 - 2 * c0 0 := by
          have hexp : (1 - 2 * X + X ^ 2) * F0 - 1 = F0 - C 2 * (F0 * X) + F0 * X ^ 2 - 1 := by
            simp only [map_ofNat]; ring
          rw [hexp]
          simp [coeff_mul_X_pow', F0]
        rw [hlhs, hcoeff]
        linarith
      | succ m =>
        have h1 := c0_c1_rel (m + 2) (by omega)
        have hsub1 : ((m + 2 : ℕ) : ℤ) - 1 = ((m + 1 : ℕ) : ℤ) := by omega
        have hsub2 : ((m + 2 : ℕ) : ℤ) - 2 = (m : ℤ) := by omega
        rw [hsub1, hsub2] at h1
        have hlhs : coeff (m + 2) (2 * X * F1) = 2 * c1 ((m + 1 : ℕ) : ℤ) := by
          have hexp : 2 * X * F1 = C 2 * (F1 * X) := by simp only [map_ofNat]; ring
          rw [hexp]
          simp [F1]
        have hrhs : coeff (m + 2) ((1 - 2 * X + X ^ 2) * F0 - 1) =
            c0 ((m + 2 : ℕ) : ℤ) - 2 * c0 ((m + 1 : ℕ) : ℤ) + c0 (m : ℤ) := by
          have hexp : (1 - 2 * X + X ^ 2) * F0 - 1 = F0 - C 2 * (F0 * X) + F0 * X ^ 2 - 1 := by
            simp only [map_ofNat]; ring
          rw [hexp]
          simp [coeff_mul_X_pow', F0]
        rw [hlhs, hrhs]
        linarith
  have hode : 2 * R * D F0 + D R * F0 = 0 := by
    ext n
    have hexp : 2 * R * D F0 + D R * F0 =
        C 2 * D F0 - C 8 * (D F0 * X ^ 1) + C 4 * (D F0 * X ^ 2) - C 8 * (D F0 * X ^ 3)
          + C 2 * (D F0 * X ^ 4)
        - C 4 * F0 + C 4 * (F0 * X ^ 1) - C 12 * (F0 * X ^ 2) + C 4 * (F0 * X ^ 3) := by
      simp [R, ← map_ofNat C]
      simp only [map_ofNat]
      ring
    rw [hexp, map_zero]
    have hrec := c0_recurrence n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow']
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ 4 ≤ n by omega) with
      rfl | rfl | rfl | rfl | hn4
    · norm_num [c0_of_neg (by omega : (-1 : ℤ) < 0), c0_of_neg (by omega : (-2 : ℤ) < 0),
        c0_of_neg (by omega : (-3 : ℤ) < 0)] at hrec
      simp only [Nat.not_le.mpr (by omega : 0 < 1), Nat.not_le.mpr (by omega : 0 < 2),
        Nat.not_le.mpr (by omega : 0 < 3), Nat.not_le.mpr (by omega : 0 < 4),
        ↓reduceIte, hcoeff_DF0, hcoeff_F0]
      norm_num
      linarith
    · norm_num [c0_of_neg (by omega : (-1 : ℤ) < 0), c0_of_neg (by omega : (-2 : ℤ) < 0)] at hrec
      simp only [show 1 ≤ 1 by omega, Nat.not_le.mpr (by omega : 1 < 2),
        Nat.not_le.mpr (by omega : 1 < 3), Nat.not_le.mpr (by omega : 1 < 4),
        ↓reduceIte, hcoeff_DF0, hcoeff_F0]
      norm_num
      linarith
    · norm_num [c0_of_neg (by omega : (-1 : ℤ) < 0)] at hrec
      simp only [show 1 ≤ 2 by omega, show 2 ≤ 2 by omega,
        Nat.not_le.mpr (by omega : 2 < 3), Nat.not_le.mpr (by omega : 2 < 4),
        ↓reduceIte, hcoeff_DF0, hcoeff_F0]
      norm_num
      linarith
    · norm_num at hrec
      simp only [show 1 ≤ 3 by omega, show 2 ≤ 3 by omega, show 3 ≤ 3 by omega,
        Nat.not_le.mpr (by omega : 3 < 4),
        ↓reduceIte, hcoeff_DF0, hcoeff_F0]
      norm_num
      linarith
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn4
      simp only [show 1 ≤ 4 + m by omega, show 2 ≤ 4 + m by omega,
        show 3 ≤ 4 + m by omega, show 4 ≤ 4 + m by omega, ↓reduceIte,
        show 4 + m - 1 = 3 + m by omega, show 4 + m - 2 = 2 + m by omega,
        show 4 + m - 3 = 1 + m by omega, show 4 + m - 4 = m by omega,
        hcoeff_DF0, hcoeff_F0]
      have e5 : c0 (((4 + m : ℕ) : ℤ) + 1) = c0 ((m : ℤ) + 5) := by congr 1; omega
      have e4 : c0 ((4 + m : ℕ) : ℤ) = c0 ((m : ℤ) + 4) := by congr 1; omega
      have e4' : c0 (((3 + m : ℕ) : ℤ) + 1) = c0 ((m : ℤ) + 4) := by congr 1; omega
      have e3 : c0 (((4 + m : ℕ) : ℤ) - 1) = c0 ((m : ℤ) + 3) := by congr 1; omega
      have e3' : c0 ((3 + m : ℕ) : ℤ) = c0 ((m : ℤ) + 3) := by congr 1; omega
      have e3'' : c0 (((2 + m : ℕ) : ℤ) + 1) = c0 ((m : ℤ) + 3) := by congr 1; omega
      have e2 : c0 (((4 + m : ℕ) : ℤ) - 2) = c0 ((m : ℤ) + 2) := by congr 1; omega
      have e2' : c0 ((2 + m : ℕ) : ℤ) = c0 ((m : ℤ) + 2) := by congr 1; omega
      have e2'' : c0 (((1 + m : ℕ) : ℤ) + 1) = c0 ((m : ℤ) + 2) := by congr 1; omega
      have e1 : c0 (((4 + m : ℕ) : ℤ) - 3) = c0 ((m : ℤ) + 1) := by congr 1; omega
      have e1' : c0 ((1 + m : ℕ) : ℤ) = c0 ((m : ℤ) + 1) := by congr 1; omega
      rw [e5, e4, e3, e2, e1] at hrec
      rw [e5, e4', e3'', e2'', e4, e3', e2', e1']
      push_cast at hrec ⊢
      linarith
  have hF0_sq_R : F0 ^ 2 * R = 1 := by
    have hd : D (F0 ^ 2 * R) = 0 := by
      have : D (F0 ^ 2 * R) = F0 * (2 * R * D F0 + D R * F0) := by
        simp [sq]; ring
      rw [this, hode, mul_zero]
    have hc := eq_C_of_deriv_eq_zero hd
    have hconst : constantCoeff (F0 ^ 2 * R) = 1 := by
      simp [F0, R, hF0_0]
    rw [hconst, map_one] at hc
    exact hc
  have hF0_S : F0 * S = 1 := by
    have hsq : (F0 * S - 1) * (F0 * S + 1) = 0 := by
      calc (F0 * S - 1) * (F0 * S + 1) = F0 ^ 2 * S ^ 2 - 1 := by ring
        _ = F0 ^ 2 * R - 1 := by rw [S_sq_eq_R]
        _ = 0 := by rw [hF0_sq_R, sub_self]
    have hne : F0 * S + 1 ≠ 0 := by
      refine ne_of_apply_ne constantCoeff ?_
      simp [F0, hF0_0, S_const]
    have hzero : F0 * S - 1 = 0 := (mul_eq_zero.mp hsq).resolve_right hne
    exact sub_eq_zero.mp hzero
  have hXFBin : X * FBin = (-1 + 4 * X - X ^ 2 + S) * (2 - 8 * X + 2 * X ^ 2 : ℚ⟦X⟧)⁻¹ := by
    have h2X : 2 * X * FBin = (1 + X ^ 2) * F0 - 1 := by
      rw [hFBin, mul_add, hrel]
      ring
    have hmul : X * FBin * (2 - 8 * X + 2 * X ^ 2) = -1 + 4 * X - X ^ 2 + S := by
      have hfac : X * FBin * (2 - 8 * X + 2 * X ^ 2) = (1 - 4 * X + X ^ 2) * (2 * X * FBin) := by
        ring
      rw [hfac, h2X]
      have hR : (1 - 4 * X + X ^ 2) * (1 + X ^ 2) = R := by simp [R]; ring
      calc (1 - 4 * X + X ^ 2) * ((1 + X ^ 2) * F0 - 1)
          = ((1 - 4 * X + X ^ 2) * (1 + X ^ 2)) * F0 - (1 - 4 * X + X ^ 2) := by ring
        _ = R * F0 - (1 - 4 * X + X ^ 2) := by rw [hR]
        _ = S ^ 2 * F0 - (1 - 4 * X + X ^ 2) := by rw [S_sq_eq_R]
        _ = S * (F0 * S) - (1 - 4 * X + X ^ 2) := by ring
        _ = S * 1 - (1 - 4 * X + X ^ 2) := by rw [hF0_S]
        _ = -1 + 4 * X - X ^ 2 + S := by ring
    have hunit : constantCoeff (2 - 8 * X + 2 * X ^ 2 : ℚ⟦X⟧) ≠ 0 := by
      simp [map_ofNat]
    calc X * FBin = X * FBin * ((2 - 8 * X + 2 * X ^ 2) * (2 - 8 * X + 2 * X ^ 2 : ℚ⟦X⟧)⁻¹) := by
            rw [PowerSeries.mul_inv_cancel _ hunit, mul_one]
      _ = (X * FBin * (2 - 8 * X + 2 * X ^ 2)) * (2 - 8 * X + 2 * X ^ 2 : ℚ⟦X⟧)⁻¹ := by
            ring
      _ = (-1 + 4 * X - X ^ 2 + S) * (2 - 8 * X + 2 * X ^ 2 : ℚ⟦X⟧)⁻¹ := by
            rw [hmul]
  intro n
  have hc := congrArg (coeff (n + 1)) hXFBin
  have hlhs : coeff (n + 1) (X * FBin) = (aBinom n : ℚ) := by
    rw [mul_comm, show (X : ℚ⟦X⟧) = X ^ 1 from (pow_one X).symm, coeff_mul_X_pow']
    simp [FBin]
  rw [hlhs] at hc
  exact hc

private lemma part3 : ∀ n : ℕ, 4 ≤ n →
    ((n : ℤ) + 1) * (aBinom n : ℤ) + 2 * (-2 * (n : ℤ) - 1) * (aBinom (n - 1) : ℤ)
      + 2 * ((n : ℤ) - 1) * (aBinom (n - 2) : ℤ)
      + 2 * (-2 * (n : ℤ) + 5) * (aBinom (n - 3) : ℤ)
      + ((n : ℤ) - 3) * (aBinom (n - 4) : ℤ) = 0 := by
  intro n hn
  have hq := part1 n hn
  rw [← part2 n, ← part2 (n - 1), ← part2 (n - 2), ← part2 (n - 3), ← part2 (n - 4)] at hq
  have hq' : ((((n : ℤ) + 1) * (aBinom n : ℤ) + 2 * (-2 * (n : ℤ) - 1) * (aBinom (n - 1) : ℤ)
      + 2 * ((n : ℤ) - 1) * (aBinom (n - 2) : ℤ)
      + 2 * (-2 * (n : ℤ) + 5) * (aBinom (n - 3) : ℤ)
      + ((n : ℤ) - 3) * (aBinom (n - 4) : ℤ) : ℤ) : ℚ) = 0 := by
    push_cast
    linarith
  exact_mod_cast hq'

end A124431C2

theorem OMA.solution : type_of% @OMA.S_oeis_a124431_c2.main :=
  ⟨A124431C2.part1, A124431C2.part2, A124431C2.part3⟩

