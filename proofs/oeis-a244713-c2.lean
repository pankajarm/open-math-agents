import OMAStatements.S_oeis_a244713_c2
import Mathlib

/-
Route. The characterization of the represented numbers (k = 1 mod 3, or k = 0 or 18 mod 27), the
count lemma and the shift nth (i + 11) = nth i + 27 are taken from the merged proof of oeis-a244713
(@jagraj28, pull request 46603, shortening pull request 19371 of @jagong-cmu). The generating
function: the denominator is (1 - x)(1 - x^11) = 1 - x - x^11 + x^12; the coefficients of the
product for n < 12 come from the first twelve terms, and vanish for n >= 12 by the shift.
-/

namespace OMA.P_oeis_a244713_c2

open OMA.S_oeis_a244713_c2 PowerSeries

/-- The residue classes found by @jagong-cmu (proof of oeis-a244713). -/
def q (k : ℕ) : Prop := 0 < k ∧ (k % 3 = 1 ∨ k % 27 = 0 ∨ k % 27 = 18)

instance : DecidablePred q := fun _ => instDecidableAnd

theorem hq : primRep = q := by
  funext k
  refine propext ⟨fun ⟨hk, x, y, hg, he⟩ => ⟨hk, ?_⟩, fun ⟨hk, h⟩ => ⟨hk, ?_⟩⟩
  · have := (by decide : ∀ a b : ZMod 27, (a ^ 2 + a * b - 2 * b ^ 2).val % 3 = 1 ∨
      (a ^ 2 + a * b - 2 * b ^ 2).val = 0 ∨ (a ^ 2 + a * b - 2 * b ^ 2).val = 18 ∨
      (a.val % 3 = 0 ∧ b.val % 3 = 0)) x y
    rw [show (x : ZMod 27) ^ 2 + x * y - 2 * y ^ 2 = k by
      exact_mod_cast congrArg (Int.cast : ℤ → ZMod 27) he, ZMod.val_natCast] at this
    have h1 := ZMod.val_intCast (n := 27) x
    have h2 := ZMod.val_intCast (n := 27) y
    have : ¬ ((3 : ℤ) ∣ x ∧ 3 ∣ y) := fun ⟨a, b⟩ => by
      have := Int.dvd_coe_gcd a b; rw [hg] at this; omega
    omega
  · rcases h with h | h | h
    · obtain ⟨t, rfl⟩ : ∃ t, k = 3 * t + 1 := ⟨k / 3, by omega⟩
      exact ⟨t + 1, t, Int.isCoprime_iff_gcd_eq_one.1 ⟨1, -1, by ring⟩, by push_cast; ring⟩
    · obtain ⟨t, rfl⟩ : ∃ t, k = 27 * t := ⟨k / 27, by omega⟩
      exact ⟨3 * t + 2, 3 * t - 1, Int.isCoprime_iff_gcd_eq_one.1 ⟨t, -(t + 1), by ring⟩,
        by push_cast; ring⟩
    · obtain ⟨t, rfl⟩ : ∃ t, k = 27 * t + 18 := ⟨k / 27, by omega⟩
      exact ⟨3 * t + 4, 3 * t + 1, Int.isCoprime_iff_gcd_eq_one.1 ⟨-t, t + 1, by ring⟩,
        by push_cast; ring⟩

theorem hi : {k | q k}.Infinite :=
  Set.infinite_of_forall_exists_gt fun m => ⟨3 * m + 1, ⟨by omega, by omega⟩, by omega⟩

theorem hc : ∀ k ≥ 1, Nat.count q (k + 27) = Nat.count q k + 11 := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [show k + 1 + 27 = k + 27 + 1 by omega, Nat.count_succ q (k + 27), Nat.count_succ q k, ih]
    by_cases h : q k <;> simp [h, show q (k + 27) ↔ q k by unfold q; omega]

theorem hs (i : ℕ) : Nat.nth q (i + 11) = Nat.nth q i + 27 := by
  have hm : q _ := Nat.nth_mem_of_infinite hi i
  rw [← Nat.nth_count (p := q) (n := Nat.nth q i + 27) (by unfold q at *; omega), hc _ hm.1,
    Nat.count_nth_of_infinite hi]

/-- The first twelve terms. -/
def first : List ℕ := [1, 4, 7, 10, 13, 16, 18, 19, 22, 25, 27, 28]

theorem nth_first : ∀ i < 12, Nat.nth q i = first.getD i 0 := by
  have key : ∀ i < 12, q (first.getD i 0) ∧ Nat.count q (first.getD i 0) = i := by decide
  intro i hi
  obtain ⟨h1, h2⟩ := key i hi
  have := Nat.nth_count h1
  rw [h2] at this
  exact this

/-- Coefficients of the numerator `(1 + 2x)(1 + x + x^2)(1 + x^3 + x^7)`. -/
def num : List ℤ := [1, 3, 3, 3, 3, 3, 2, 1, 3, 3, 2]

theorem num_eq : ((1 + 2 * X) * (1 + X + X ^ 2) * (1 + X ^ 3 + X ^ 7) : PowerSeries ℤ) =
    ∑ i ∈ Finset.range 11, C (num.getD i 0) * X ^ i := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, num]
  simp only [List.getD_cons_succ, List.getD_cons_zero, map_one, map_ofNat]
  ring

theorem coeff_num (n : ℕ) : coeff n ((1 + 2 * X) * (1 + X + X ^ 2) * (1 + X ^ 3 + X ^ 7) :
    PowerSeries ℤ) = num.getD n 0 := by
  rw [num_eq, map_sum]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_range]
  split_ifs with h
  · rfl
  · rw [List.getD_eq_default]; simp [num]; omega

theorem gf : PowerSeries.mk (fun n => (a (n + 1) : ℤ)) *
    ((1 - X) ^ 2 * (1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + X ^ 7 + X ^ 8 + X ^ 9 +
      X ^ 10)) = (1 + 2 * X) * (1 + X + X ^ 2) * (1 + X ^ 3 + X ^ 7) := by
  have hb : ∀ n, (a (n + 1) : ℤ) = (Nat.nth q n : ℤ) := by
    intro n; unfold a; rw [hq]; rfl
  set f := PowerSeries.mk (fun n => (a (n + 1) : ℤ)) with hf
  have e : f * ((1 - X) ^ 2 * (1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 + X ^ 7 + X ^ 8 +
      X ^ 9 + X ^ 10)) = f - f * X ^ 1 - f * X ^ 11 + f * X ^ 12 := by ring
  rw [e]
  ext n
  rw [coeff_num]
  simp only [map_add, map_sub, coeff_mul_X_pow', hf, coeff_mk, hb]
  rcases lt_or_ge n 12 with h | h
  · interval_cases n <;> simp [nth_first, first, num]
  · obtain ⟨j, rfl⟩ : ∃ j, n = j + 12 := ⟨n - 12, by omega⟩
    have h1 := hs (j + 1)
    have h2 := hs j
    rw [List.getD_eq_default _ _ (by simp [num])]
    rw [if_pos (show 1 ≤ j + 12 by omega), if_pos (show 11 ≤ j + 12 by omega),
      if_pos (show 12 ≤ j + 12 by omega), show j + 12 - 1 = j + 11 by omega,
      show j + 12 - 11 = j + 1 by omega, show j + 12 - 12 = j by omega,
      show j + 12 = j + 1 + 11 by omega, h1, h2]
    push_cast
    ring

theorem rec : ∀ n : ℕ, 13 ≤ n → (a n : ℤ) = a (n - 1) + a (n - 11) - a (n - 12) := by
  intro n hn
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 13 := ⟨n - 13, by omega⟩
  unfold a
  rw [hq, show j + 13 - 1 - 1 = j + 11 by omega, show j + 13 - 11 - 1 = j + 1 by omega,
    show j + 13 - 12 - 1 = j by omega, show j + 13 - 1 = (j + 1) + 11 by omega, hs, hs]
  push_cast; ring

end OMA.P_oeis_a244713_c2

open OMA.P_oeis_a244713_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a244713_c2.main := ⟨rec, gf⟩
