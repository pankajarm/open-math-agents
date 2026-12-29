import OMAStatements.S_oeis_a266595_c2
import Mathlib

/-!
Rule 37 from a single ON cell. The rows are determined exactly:
row 1 is ON away from the cells 1 and -1, every even row from row 2 on is ON exactly at the cells
-1, 0, 1, and every odd row from row 3 on is ON exactly at the cells of absolute value at least 3.
The four parts of the statement follow by counting.
-/

namespace P4A266595

open OMA.S_oeis_a266595_c2

theorem e000 : eca 37 false false false = true := by decide
theorem e001 : eca 37 false false true = false := by decide
theorem e010 : eca 37 false true false = true := by decide
theorem e011 : eca 37 false true true = false := by decide
theorem e100 : eca 37 true false false = false := by decide
theorem e101 : eca 37 true false true = true := by decide
theorem e110 : eca 37 true true false = false := by decide
theorem e111 : eca 37 true true true = false := by decide

/-- Rule 37 on decidable propositions: ON exactly for the neighbourhoods 101, 010, 000. -/
theorem eca37 (p q r : Prop) [Decidable p] [Decidable q] [Decidable r] :
    eca 37 (decide p) (decide q) (decide r) =
      decide ((p ∧ ¬q ∧ r) ∨ (¬p ∧ q ∧ ¬r) ∨ (¬p ∧ ¬q ∧ ¬r)) := by
  by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;>
    simp [hp, hq, hr, e000, e001, e010, e011, e100, e101, e110, e111]

/-- One step of the automaton on a row described by a decidable predicate. -/
theorem step {t : ℕ} {P : ℤ → Prop} [DecidablePred P] (h : ∀ i, state t i = decide (P i))
    (i : ℤ) :
    state (t + 1) i = decide ((P (i - 1) ∧ ¬P i ∧ P (i + 1)) ∨ (¬P (i - 1) ∧ P i ∧ ¬P (i + 1)) ∨
      (¬P (i - 1) ∧ ¬P i ∧ ¬P (i + 1))) := by
  rw [← eca37, ← h, ← h, ← h]
  rfl

theorem row0 (i : ℤ) : state 0 i = decide (i = 0) := rfl

theorem row1 (i : ℤ) : state 1 i = decide (i ≠ 1 ∧ i ≠ -1) := by
  rw [step row0]
  exact decide_eq_decide.mpr (by omega)

theorem row2 (i : ℤ) : state 2 i = decide (-1 ≤ i ∧ i ≤ 1) := by
  rw [step row1]
  exact decide_eq_decide.mpr (by omega)

/-- From an even row of the stable shape to the next odd row. -/
theorem even_to_odd {t : ℕ} (h : ∀ i : ℤ, state t i = decide (-1 ≤ i ∧ i ≤ 1)) (i : ℤ) :
    state (t + 1) i = decide (i ≤ -3 ∨ 3 ≤ i) := by
  rw [step h]
  exact decide_eq_decide.mpr (by omega)

/-- From an odd row of the stable shape to the next even row. -/
theorem odd_to_even {t : ℕ} (h : ∀ i : ℤ, state t i = decide (i ≤ -3 ∨ 3 ≤ i)) (i : ℤ) :
    state (t + 1) i = decide (-1 ≤ i ∧ i ≤ 1) := by
  rw [step h]
  exact decide_eq_decide.mpr (by omega)

theorem rows (t : ℕ) : (∀ i : ℤ, state (2 * t + 2) i = decide (-1 ≤ i ∧ i ≤ 1)) ∧
    (∀ i : ℤ, state (2 * t + 3) i = decide (i ≤ -3 ∨ 3 ≤ i)) := by
  induction t with
  | zero => exact ⟨row2, even_to_odd row2⟩
  | succ t ih =>
    have h2 : ∀ i : ℤ, state (2 * (t + 1) + 2) i = decide (-1 ≤ i ∧ i ≤ 1) :=
      odd_to_even ih.2
    exact ⟨h2, even_to_odd h2⟩

/-- Even rows: all cells of the row except three are OFF. -/
theorem a_even (t : ℕ) : a (2 * t + 2) = 4 * t + 2 := by
  have h := (rows t).1
  have hset : (Finset.range (2 * (2 * t + 2) + 1)).filter
      (fun j : ℕ => state (2 * t + 2) ((j : ℤ) - ((2 * t + 2 : ℕ) : ℤ)) = false) =
      Finset.range (2 * (2 * t + 2) + 1) \ Finset.Icc (2 * t + 1) (2 * t + 3) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_sdiff, Finset.mem_Icc, h,
      decide_eq_false_iff_not]
    push_cast
    omega
  have hsub : Finset.Icc (2 * t + 1) (2 * t + 3) ⊆ Finset.range (2 * (2 * t + 2) + 1) := by
    intro j hj
    simp only [Finset.mem_Icc] at hj
    simp only [Finset.mem_range]
    omega
  show ((Finset.range (2 * (2 * t + 2) + 1)).filter
      (fun j : ℕ => state (2 * t + 2) ((j : ℤ) - ((2 * t + 2 : ℕ) : ℤ)) = false)).card = 4 * t + 2
  rw [hset, Finset.card_sdiff_of_subset hsub, Finset.card_range, Nat.card_Icc]
  omega

/-- Odd rows from row 3 on: exactly the five cells -2, ..., 2 are OFF. -/
theorem a_odd (t : ℕ) : a (2 * t + 3) = 5 := by
  have h := (rows t).2
  have hset : (Finset.range (2 * (2 * t + 3) + 1)).filter
      (fun j : ℕ => state (2 * t + 3) ((j : ℤ) - ((2 * t + 3 : ℕ) : ℤ)) = false) =
      Finset.Icc (2 * t + 1) (2 * t + 5) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, h, decide_eq_false_iff_not]
    push_cast
    omega
  show ((Finset.range (2 * (2 * t + 3) + 1)).filter
      (fun j : ℕ => state (2 * t + 3) ((j : ℤ) - ((2 * t + 3 : ℕ) : ℤ)) = false)).card = 5
  rw [hset, Nat.card_Icc]
  omega

theorem a_zero : a 0 = 0 := by decide

theorem a_one : a 1 = 2 := by decide

theorem a_two : a 2 = 2 := a_even 0

theorem a_three : a 3 = 5 := a_odd 0

theorem a_four : a 4 = 6 := a_even 1

theorem a_five : a 5 = 5 := a_odd 1

theorem closed (n : ℕ) (hn : 2 ≤ n) :
    (a n : ℚ) = (2 * (-1) ^ n * n + 2 * n - 7 * (-1) ^ n + 3) / 2 := by
  obtain ⟨t, rfl | rfl⟩ : ∃ t, n = 2 * t + 2 ∨ n = 2 * t + 3 := ⟨(n - 2) / 2, by omega⟩
  · have hp : (-1 : ℚ) ^ (2 * t + 2) = 1 := by
      rw [show 2 * t + 2 = 2 * (t + 1) by ring, pow_mul]
      norm_num
    rw [a_even, hp]
    push_cast
    ring
  · have hp : (-1 : ℚ) ^ (2 * t + 3) = -1 := by
      rw [show 2 * t + 3 = 2 * (t + 1) + 1 by ring, pow_succ, pow_mul]
      norm_num
    rw [a_odd, hp]
    push_cast
    ring

theorem recur (n : ℕ) (hn : 5 < n) : (a n : ℤ) = 2 * a (n - 2) - a (n - 4) := by
  obtain ⟨t, rfl | rfl⟩ : ∃ t, n = 2 * t + 6 ∨ n = 2 * t + 7 := ⟨(n - 6) / 2, by omega⟩
  · have e1 : 2 * t + 6 - 2 = 2 * (t + 1) + 2 := by omega
    have e2 : 2 * t + 6 - 4 = 2 * t + 2 := by omega
    have e3 : 2 * t + 6 = 2 * (t + 2) + 2 := by omega
    rw [e1, e2, e3, a_even, a_even, a_even]
    push_cast
    ring
  · have e1 : 2 * t + 7 - 2 = 2 * (t + 1) + 3 := by omega
    have e2 : 2 * t + 7 - 4 = 2 * t + 3 := by omega
    have e3 : 2 * t + 7 = 2 * (t + 2) + 3 := by omega
    rw [e1, e2, e3, a_odd, a_odd, a_odd]
    norm_num

/-- The generating function identity for any integer sequence with the first six values of
A266595 and its recurrence from index 6 on. -/
theorem gf_aux (f : ℕ → ℤ) (h0 : f 0 = 0) (h1 : f 1 = 2) (h2 : f 2 = 2) (h3 : f 3 = 5)
    (h4 : f 4 = 6) (h5 : f 5 = 5) (hrec : ∀ n, 5 < n → f n = 2 * f (n - 2) - f (n - 4)) :
    PowerSeries.mk f * ((1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X) ^ 2) =
      (PowerSeries.X * (2 + 2 * PowerSeries.X + PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3 -
        3 * PowerSeries.X ^ 4) : PowerSeries ℤ) := by
  have hC2 : (PowerSeries.C (2 : ℤ) : PowerSeries ℤ) = 2 := map_ofNat _ 2
  have hC3 : (PowerSeries.C (3 : ℤ) : PowerSeries ℤ) = 3 := map_ofNat _ 3
  have hL : PowerSeries.mk f * ((1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X) ^ 2) =
      PowerSeries.mk f - PowerSeries.C (2 : ℤ) * (PowerSeries.mk f * PowerSeries.X ^ 2) +
        PowerSeries.mk f * PowerSeries.X ^ 4 := by
    rw [hC2]
    ring
  have hR : (PowerSeries.X * (2 + 2 * PowerSeries.X + PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3 -
        3 * PowerSeries.X ^ 4) : PowerSeries ℤ) =
      PowerSeries.C (2 : ℤ) * PowerSeries.X ^ 1 + PowerSeries.C (2 : ℤ) * PowerSeries.X ^ 2 +
        PowerSeries.X ^ 3 + PowerSeries.C (2 : ℤ) * PowerSeries.X ^ 4 -
        PowerSeries.C (3 : ℤ) * PowerSeries.X ^ 5 := by
    rw [hC2, hC3]
    ring
  rw [hL, hR]
  ext n
  have hl : PowerSeries.coeff n (PowerSeries.mk f -
      PowerSeries.C (2 : ℤ) * (PowerSeries.mk f * PowerSeries.X ^ 2) +
        PowerSeries.mk f * PowerSeries.X ^ 4) =
      f n - 2 * (if 2 ≤ n then f (n - 2) else 0) + (if 4 ≤ n then f (n - 4) else 0) := by
    rw [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow',
      PowerSeries.coeff_mul_X_pow']
    simp only [PowerSeries.coeff_mk]
  have hr : PowerSeries.coeff n (PowerSeries.C (2 : ℤ) * PowerSeries.X ^ 1 +
      PowerSeries.C (2 : ℤ) * PowerSeries.X ^ 2 + PowerSeries.X ^ 3 +
        PowerSeries.C (2 : ℤ) * PowerSeries.X ^ 4 - PowerSeries.C (3 : ℤ) * PowerSeries.X ^ 5) =
      (if n = 1 then 2 else 0) + (if n = 2 then 2 else 0) + (if n = 3 then 1 else 0) +
        (if n = 4 then 2 else 0) - (if n = 5 then 3 else 0) := by
    simp only [map_add, map_sub, PowerSeries.coeff_C_mul_X_pow, PowerSeries.coeff_X_pow]
  rw [hl, hr]
  obtain h | h : n ≤ 5 ∨ 5 < n := by omega
  · interval_cases n <;> simp [h0, h1, h2, h3, h4, h5]
  · have e2 : 2 ≤ n := by omega
    have e4 : 4 ≤ n := by omega
    have n1 : ¬n = 1 := by omega
    have n2 : ¬n = 2 := by omega
    have n3 : ¬n = 3 := by omega
    have n4 : ¬n = 4 := by omega
    have n5 : ¬n = 5 := by omega
    rw [if_pos e2, if_pos e4, if_neg n1, if_neg n2, if_neg n3, if_neg n4, if_neg n5, hrec n h]
    ring

end P4A266595

theorem OMA.solution : type_of% @OMA.S_oeis_a266595_c2.main := by
  refine ⟨P4A266595.closed, P4A266595.recur, ?_, ?_⟩
  · rw [P4A266595.a_five, P4A266595.a_three, P4A266595.a_one]
    norm_num
  · refine P4A266595.gf_aux (fun n => (OMA.S_oeis_a266595_c2.a n : ℤ)) ?_ ?_ ?_ ?_ ?_ ?_
      P4A266595.recur
    · simp [P4A266595.a_zero]
    · simp [P4A266595.a_one]
    · simp [P4A266595.a_two]
    · simp [P4A266595.a_three]
    · simp [P4A266595.a_four]
    · simp [P4A266595.a_five]
