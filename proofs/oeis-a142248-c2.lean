import OMAStatements.S_oeis_a142248_c2
import Mathlib

/-
Route. Everything up to `rec` is the proof of the earlier edition oeis-a142248, copied from
proofs/oeis-a142248.lean on upstream main (proof by @bnb9001, pull request 25841, later
shortened; its header credits @bnb9001), with the namespace renamed: the odd values of A138123
are 1 and w(k) = L(k) - [3 | k] for k >= 2, so a(n) = w(n+1) for n >= 2. The generating function
(new here): a(1..6) = 1, 3, 7, 11, 17, 29 from that description, then the coefficient of x^n of the
product with 1 - x - x^2 - x^3 + x^4 + x^5 vanishes for n >= 7 by the recurrence.
-/

namespace OMA.P_oeis_a142248_c2

open OMA.S_oeis_a142248_c2

open Finset

theorem T_eq (n m : ℕ) (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    T (n + 1 - m) m = (if 2 * m = n + 1 then (L m : ℤ) else 0) +
      (if 3 * m = 2 * (n + 1) then (-1) ^ (n + 1 - m + 1) else 0) := by
  unfold T
  split_ifs <;> first | omega | (simp only [add_zero]; congr 2; omega)

theorem A_eq (n : ℕ) : A138123 n =
    (if (n + 1) % 2 = 0 then (L ((n + 1) / 2) : ℤ) else 0) +
      (if (n + 1) % 3 = 0 then (-1) ^ ((n + 1) / 3 + 1) else 0) := by
  unfold A138123
  rw [sum_congr rfl (fun m hm => T_eq n m (mem_Icc.mp hm).1 (mem_Icc.mp hm).2),
    sum_add_distrib]
  congr 1
  · split_ifs with h
    · rw [sum_eq_single ((n + 1) / 2)]
      · rw [if_pos (by omega)]
      · intro b _ hb; rw [if_neg (by omega)]
      · intro hn; exfalso; apply hn; rw [mem_Icc]; omega
    · apply sum_eq_zero; intro m _; rw [if_neg (by omega)]
  · split_ifs with h
    · rw [sum_eq_single (2 * (n + 1) / 3)]
      · rw [if_pos (by omega)]; congr 1; omega
      · intro b _ hb; rw [if_neg (by omega)]
      · intro hn; exfalso; apply hn; rw [mem_Icc]; omega
    · apply sum_eq_zero; intro m _; rw [if_neg (by omega)]

theorem L_rec (k : ℕ) (hk : 1 ≤ k) : L (k + 2) = L (k + 1) + L k := by
  cases k with
  | zero => omega
  | succ j => simp [L, Nat.fib_add_two]; ring

theorem L_two_le (k : ℕ) (hk : 2 ≤ k) : 2 ≤ L k := by
  unfold L
  have : Nat.fib 3 ≤ Nat.fib (k + 1) := Nat.fib_mono (by omega)
  have h3 : Nat.fib 3 = 2 := by decide
  omega

theorem L_one : L 1 = 1 := by decide

theorem L_mod (k : ℕ) (hk : 1 ≤ k) : L k % 2 = if k % 3 = 0 then 0 else 1 := by
  induction k using Nat.twoStepInduction with
  | zero => omega
  | one => decide
  | more n ih0 ih1 =>
    cases n with
    | zero => decide
    | succ n =>
      rw [L_rec (n + 1) (by omega), Nat.add_mod]
      simp_rw [ih0 (by omega), ih1 (by omega)]
      have := Nat.mod_lt n (by decide : 0 < 3)
      interval_cases h : n % 3 <;> simp [Nat.add_mod, h]

/-- the values `w(k) = L(k) - [3 | k]` -/
def w (k : ℕ) : ℕ := L k - if k % 3 = 0 then 1 else 0

theorem L_pos (k : ℕ) (hk : 1 ≤ k) : 1 ≤ L k := by
  rcases (show k = 1 ∨ 2 ≤ k by omega) with h | h
  · subst h; decide
  · have := L_two_le k h; omega

theorem w_cast (k : ℕ) (hk : 1 ≤ k) :
    (w k : ℤ) = (L k : ℤ) - (if k % 3 = 0 then 1 else 0) := by
  unfold w
  have := L_pos k hk
  split_ifs
  · push_cast [Nat.cast_sub this]; ring
  · simp

theorem w_odd (k : ℕ) (hk : 1 ≤ k) : Odd (w k) := by
  have hm := L_mod k hk
  have := L_pos k hk
  rw [Nat.odd_iff]; unfold w
  split_ifs at hm ⊢ <;> omega

theorem neg_one_pow_odd (n : ℕ) (h2 : (n + 1) % 2 = 0) (h3 : (n + 1) % 3 = 0) :
    ((-1 : ℤ)) ^ ((n + 1) / 3 + 1) = -1 := by
  rw [show (n + 1) / 3 + 1 = 2 * ((n + 1) / 6) + 1 by omega, pow_succ, pow_mul]; norm_num

theorem isTerm_iff (v : ℕ) : IsTerm v ↔ v = 1 ∨ ∃ k, 2 ≤ k ∧ v = w k := by
  constructor
  · rintro ⟨hodd, n, hn, hA⟩
    rw [A_eq] at hA
    by_cases h2 : (n + 1) % 2 = 0
    · rw [if_pos h2] at hA
      set k := (n + 1) / 2 with hk
      have hk1 : 1 ≤ k := by omega
      have hv : v = w k := by
        have := w_cast k hk1
        by_cases h3 : (n + 1) % 3 = 0
        · rw [if_pos h3, neg_one_pow_odd n h2 h3] at hA
          rw [if_pos (by omega : k % 3 = 0)] at this
          omega
        · rw [if_neg h3] at hA
          rw [if_neg (by omega : ¬ k % 3 = 0)] at this
          omega
      rcases (show k = 1 ∨ 2 ≤ k by omega) with h | h
      · left; rw [hv, h]; decide
      · exact Or.inr ⟨k, h, hv⟩
    · rw [if_neg h2, zero_add] at hA
      left
      split_ifs at hA with h3
      · rcases neg_one_pow_eq_or ℤ ((n + 1) / 3 + 1) with h | h
        · rw [h] at hA; exact_mod_cast hA.symm
        · rw [h] at hA; omega
      · have : v = 0 := by exact_mod_cast hA.symm
        rw [this] at hodd; exact absurd hodd (by decide)
  · rintro (rfl | ⟨k, hk, rfl⟩)
    · refine ⟨by decide, 1, le_rfl, ?_⟩
      rw [A_eq]; norm_num [L_one]
    · refine ⟨w_odd k (by omega), 2 * k - 1, by omega, ?_⟩
      rw [A_eq, show 2 * k - 1 + 1 = 2 * k by omega, if_pos (by omega),
        show 2 * k / 2 = k by omega, w_cast k (by omega)]
      by_cases h3 : k % 3 = 0
      · rw [if_pos (by omega : 2 * k % 3 = 0), if_pos h3,
          show 2 * k / 3 + 1 = 2 * (k / 3) + 1 by omega, pow_succ, pow_mul]
        norm_num; ring
      · rw [if_neg (by omega : ¬ 2 * k % 3 = 0), if_neg h3]; ring

/-- the terms in increasing order -/
def g : ℕ → ℕ
  | 0 => 1
  | j + 1 => w (j + 3)

theorem g_strictMono : StrictMono g := by
  apply strictMono_nat_of_lt_succ
  intro j
  rcases j with _ | j
  · show 1 < w 3; decide
  · show w (j + 3) < w (j + 4)
    have e := L_rec (j + 2) (by omega)
    rw [show j + 2 + 2 = j + 4 by ring, show j + 2 + 1 = j + 3 by ring] at e
    have h2 := L_two_le (j + 2) (by omega)
    unfold w
    split_ifs <;> omega

theorem isTerm_iff_range (v : ℕ) : IsTerm v ↔ ∃ j, g j = v := by
  rw [isTerm_iff]
  constructor
  · rintro (rfl | ⟨k, hk, rfl⟩)
    · exact ⟨0, rfl⟩
    · rcases (show k = 2 ∨ 3 ≤ k by omega) with h | h
      · subst h; exact ⟨1, by decide⟩
      · exact ⟨k - 2, by
          obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
          rw [show j + 3 - 2 = j + 1 by omega]; rfl⟩
  · rintro ⟨j, rfl⟩
    rcases j with _ | j
    · left; rfl
    · right; exact ⟨j + 3, by omega, rfl⟩

theorem nth_eq : Nat.nth IsTerm = g := by
  have hr : Set.ofPred IsTerm = Set.range g := Set.ext isTerm_iff_range
  have hi : (Set.ofPred IsTerm).Infinite := hr ▸ Set.infinite_range_of_injective g_strictMono.injective
  exact ((Nat.nth_strictMono hi).range_inj g_strictMono).mp ((Nat.range_nth_of_infinite hi).trans hr)

theorem a_eq (n : ℕ) (hn : 2 ≤ n) : a n = w (n + 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
  simp [a, nth_eq, g]

theorem rec : ∀ n : ℕ, 6 < n →
    (a n : ℤ) = a (n - 1) + a (n - 2) + a (n - 3) - a (n - 4) - a (n - 5) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
  simp (disch := omega) only [a_eq, w_cast]
  have hi := L_rec (m + 6) (by omega)
  have lo := L_rec (m + 3) (by omega)
  simp (disch := decide) only [Nat.add_sub_assoc, Nat.reduceSub, Nat.add_assoc, Nat.reduceAdd] at *
  split_ifs <;> omega

theorem a1 : a 1 = 1 := by simp [a, nth_eq, g]

theorem gf_of (f : ℕ → ℤ) (h0 : f 0 = 0) (h1 : f 1 = 1) (h2 : f 2 = 3) (h3 : f 3 = 7)
    (h4 : f 4 = 11) (h5 : f 5 = 17) (h6 : f 6 = 29)
    (hr : ∀ k, f (k + 7) = f (k + 6) + f (k + 5) + f (k + 4) - f (k + 3) - f (k + 2)) :
    PowerSeries.mk f * ((PowerSeries.X - 1) * (PowerSeries.X ^ 2 + PowerSeries.X - 1) *
        (PowerSeries.X ^ 2 + PowerSeries.X + 1)) =
      PowerSeries.X * (-2 * PowerSeries.X ^ 5 - 3 * PowerSeries.X ^ 4 + 3 * PowerSeries.X ^ 2 +
        2 * PowerSeries.X + 1) := by
  have e : PowerSeries.mk f * ((PowerSeries.X - 1) * (PowerSeries.X ^ 2 + PowerSeries.X - 1) *
        (PowerSeries.X ^ 2 + PowerSeries.X + 1)) =
      PowerSeries.mk f - PowerSeries.mk f * PowerSeries.X ^ 1 - PowerSeries.mk f * PowerSeries.X ^ 2
        - PowerSeries.mk f * PowerSeries.X ^ 3 + PowerSeries.mk f * PowerSeries.X ^ 4
        + PowerSeries.mk f * PowerSeries.X ^ 5 := by ring
  have e2 : (PowerSeries.X * (-2 * PowerSeries.X ^ 5 - 3 * PowerSeries.X ^ 4 +
      3 * PowerSeries.X ^ 2 + 2 * PowerSeries.X + 1) : PowerSeries ℤ) =
      PowerSeries.X ^ 1 + PowerSeries.C 2 * PowerSeries.X ^ 2 + PowerSeries.C 3 * PowerSeries.X ^ 3
        - PowerSeries.C 3 * PowerSeries.X ^ 5 - PowerSeries.C 2 * PowerSeries.X ^ 6 := by
    simp only [map_ofNat]; ring
  rw [e, e2]
  ext n
  simp only [map_add, map_sub, ↓PowerSeries.coeff_C_mul_X_pow, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_mk, PowerSeries.coeff_X_pow]
  rcases n with _ | _ | _ | _ | _ | _ | _ | k
  · simp [h0]
  · simp [h0, h1]
  · simp [h0, h1, h2]
  · simp [h0, h1, h2, h3]
  · simp [h0, h1, h2, h3, h4]
  · simp [h0, h1, h2, h3, h4, h5]
  · simp [h0, h1, h2, h3, h4, h5, h6]
  · simp only [show ¬ (k + 7 = 1) by omega, show ¬ (k + 7 = 2) by omega,
      show ¬ (k + 7 = 3) by omega, show ¬ (k + 7 = 5) by omega, show ¬ (k + 7 = 6) by omega,
      if_false, if_pos (show 1 ≤ k + 7 by omega),
      if_pos (show 2 ≤ k + 7 by omega), if_pos (show 3 ≤ k + 7 by omega),
      if_pos (show 4 ≤ k + 7 by omega), if_pos (show 5 ≤ k + 7 by omega),
      show k + 7 - 1 = k + 6 by omega, show k + 7 - 2 = k + 5 by omega,
      show k + 7 - 3 = k + 4 by omega, show k + 7 - 4 = k + 3 by omega,
      show k + 7 - 5 = k + 2 by omega, hr k]
    ring

theorem gf :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) *
        ((PowerSeries.X - 1) * (PowerSeries.X ^ 2 + PowerSeries.X - 1) *
          (PowerSeries.X ^ 2 + PowerSeries.X + 1)) =
      PowerSeries.X * (-2 * PowerSeries.X ^ 5 - 3 * PowerSeries.X ^ 4 + 3 * PowerSeries.X ^ 2 +
        2 * PowerSeries.X + 1) := by
  apply gf_of
  · simp
  · simp [a1]
  · simp [a_eq 2 (by omega)]; decide
  · simp [a_eq 3 (by omega)]; decide
  · simp [a_eq 4 (by omega)]; decide
  · simp [a_eq 5 (by omega)]; decide
  · simp [a_eq 6 (by omega)]; decide
  · intro k
    have r := rec (k + 7) (by omega)
    simp only [show k + 7 - 1 = k + 6 by omega, show k + 7 - 2 = k + 5 by omega,
      show k + 7 - 3 = k + 4 by omega, show k + 7 - 4 = k + 3 by omega,
      show k + 7 - 5 = k + 2 by omega] at r
    simp only [show k + 7 ≠ 0 by omega, show k + 6 ≠ 0 by omega, show k + 5 ≠ 0 by omega,
      show k + 4 ≠ 0 by omega, show k + 3 ≠ 0 by omega, show k + 2 ≠ 0 by omega, if_false]
    exact r

end OMA.P_oeis_a142248_c2

open OMA.P_oeis_a142248_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a142248_c2.main := ⟨gf, rec⟩
