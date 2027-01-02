import OMAStatements.S_oeis_a280321_c2
import Mathlib

/-!
# Proof of `oeis-a280321-c2` (Closed form, recurrence, initial values, and Barker's generating function)

- Parts 1 and 2 (`closed`, `recurrence`): Preserved from the parent proofs of `oeis-a280321` by
  `@caa1982` (PR 6835), `@VestigeClub` (PR 11160), `@kumagi` (PR 21883), and `@jeanibarz`
  (PR 123418, current proof on `main`).
- Part 3 (`init_vals`): Direct finite verification of `a 0 = 1` and `a 1 = 12`.
- Part 4 (`gf_eq`): Coefficient-by-coefficient proof of Barker's cleared-denominator generating
  function `(1 - X)^3 * (∑ a(n) X^n) = 1 + 9*X - 8*X^2 + 9*X^3 - 3*X^4` in `PowerSeries ℤ`.

Credit: `@pankajarm`; extending `@AkiRA-COM-FP` (PR 5971), `@caa1982` (PR 6835), `@VestigeClub`
(PR 11160), `@kumagi` (PR 21883), and `@jeanibarz` (PR 123418, current proof on `main`).
-/

namespace A280321C2

open Finset PowerSeries OMA.S_oeis_a280321_c2

private def Z (n : ℕ) : Finset (ℕ × ℕ) :=
  (range (n + 1) ×ˢ range (n + 1)).filter (fun p => p.1 * p.2 = 0)

private lemma Z_eq (n : ℕ) : Z n = ({0} ×ˢ range (n + 1)) ∪ (Icc 1 n ×ˢ {0}) := by
  ext ⟨x, y⟩
  simp [Z, mul_eq_zero]
  omega

private lemma Z_card (n : ℕ) : (Z n).card = 2 * n + 1 := by
  rw [Z_eq, card_union_of_disjoint]
  · simp
    omega
  · rw [disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    simp at h1 h2
    omega

private lemma key (n : ℕ) (hn : 1 < n) (a b c d : ℕ) :
    ((a : ℤ) * d - b * c = n * (a * d + b * c)) ↔ (a * d = 0 ∧ b * c = 0) := by
  constructor
  · intro h
    have hX : (0 : ℤ) ≤ a * d := by positivity
    have hY : (0 : ℤ) ≤ b * c := by positivity
    have hn' : (2 : ℤ) ≤ n := by exact_mod_cast hn
    have : (a : ℤ) * d = 0 ∧ (b : ℤ) * c = 0 := by
      constructor <;>
        nlinarith [mul_nonneg (sub_nonneg.mpr hn') hX, mul_nonneg (sub_nonneg.mpr hn') hY]
    exact_mod_cast this
  · rintro ⟨h1, h2⟩
    simp only [← Nat.cast_mul, h1, h2]
    simp

private lemma a_eq (n : ℕ) (hn : 1 < n) : OMA.S_oeis_a280321_c2.a n = (Z n ×ˢ Z n).card := by
  unfold OMA.S_oeis_a280321_c2.a
  apply card_nbij' (fun t => ((t.1, t.2.2.2), (t.2.1, t.2.2.1)))
    (fun p => (p.1.1, p.2.1, p.2.2, p.1.2))
  iterate 2
    · intro _ h
      simp only [mem_coe, mem_filter, mem_product, mem_range, Z, key n hn] at h ⊢
      tauto
  all_goals intro _ _; rfl

private lemma closed (n : ℕ) (hn : 1 < n) : OMA.S_oeis_a280321_c2.a n = (1 + 2 * n) ^ 2 := by
  rw [a_eq n hn, card_product, Z_card]
  ring

private lemma recurrence (n : ℕ) (hn : 4 < n) :
    (a n : ℤ) = 3 * (a (n - 1) : ℤ) - 3 * (a (n - 2) : ℤ) + (a (n - 3) : ℤ) := by
  simp (disch := omega) only [closed, Nat.cast_pow, Nat.cast_add,
    Nat.cast_mul, Nat.cast_sub, Nat.cast_ofNat]
  ring

private lemma a_zero : a 0 = 1 := by decide

private lemma a_one : a 1 = 12 := by decide

private lemma gf_eq :
    (1 - PowerSeries.X : PowerSeries ℤ) ^ 3 * PowerSeries.mk (fun n => (a n : ℤ)) =
      1 + 9 * PowerSeries.X - 8 * PowerSeries.X ^ 2 + 9 * PowerSeries.X ^ 3
        - 3 * PowerSeries.X ^ 4 := by
  let G : PowerSeries ℤ := PowerSeries.mk (fun n => (a n : ℤ))
  have hlhs : (1 - X : PowerSeries ℤ) ^ 3 * G =
      G - C 3 * (G * X ^ 1) + C 3 * (G * X ^ 2) - G * X ^ 3 := by
    simp only [map_ofNat]
    ring
  have hrhs : (1 + 9 * X - 8 * X ^ 2 + 9 * X ^ 3 - 3 * X ^ 4 : PowerSeries ℤ) =
      C 1 + C 9 * X ^ 1 - C 8 * X ^ 2 + C 9 * X ^ 3 - C 3 * X ^ 4 := by
    simp only [map_one, map_ofNat]
    ring
  have hG : ∀ k : ℕ, coeff k G = (a k : ℤ) := fun k => by simp [G]
  change (1 - X : PowerSeries ℤ) ^ 3 * G = _
  rw [hlhs, hrhs]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_C, hG]
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ 5 ≤ n by omega) with
    rfl | rfl | rfl | rfl | rfl | hn5
  · simp [a_zero]
  · simp [a_zero, a_one]
  · simp [a_zero, a_one, closed 2 (by omega)]
  · simp [a_zero, a_one, closed 2 (by omega), closed 3 (by omega)]
  · simp [a_one, closed 2 (by omega), closed 3 (by omega), closed 4 (by omega)]
  · have hrec := recurrence n (by omega)
    simp only [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega,
      show 4 ≤ n by omega, show ¬ n = 0 by omega, show ¬ n - 1 = 0 by omega,
      show ¬ n - 2 = 0 by omega, show ¬ n - 3 = 0 by omega, show ¬ n - 4 = 0 by omega,
      ↓reduceIte]
    linarith

end A280321C2

theorem OMA.solution : type_of% @OMA.S_oeis_a280321_c2.main :=
  ⟨A280321C2.closed, A280321C2.recurrence, ⟨A280321C2.a_zero, A280321C2.a_one⟩, A280321C2.gf_eq⟩
