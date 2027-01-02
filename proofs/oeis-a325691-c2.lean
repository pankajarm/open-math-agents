import OMAStatements.S_oeis_a325691_c2
import Mathlib

/-!
# Proof of oeis-a325691-c2 (recurrence, generating function, and initial values of OEIS A325691)

Source: https://oeis.org/A325691 (Gus Wiseman; conjectures by Colin Barker)
Parent statement on main: statements/oeis-a325691.lean by @ivillar (PR #18869, commit dc6ce5e2a8)
Parent proof on main: first solved by @ivillar (PR #24259, commit d9560e42d6);
  shortened on main by @oneski (PR #213650, commit 90de9aee23),
  @xor2k (PR #187555, commit 9cee5d2921),
  @bobcy2015 (PR #329052, commit 4736687d8d), and
  @Ixionnyu (PR #384527, commit b4f2415e3e)
Corrected edition credit: @pankajarm

Structure of the proof:
1. Recurrence for `a n` (`n > 8`): adapted from the shortened parent proof on main, expressing
   `a n` as `C n` with `C (r + 3) = C r + DD r + 1`, `DD (r + 4) = DD r + Par r`, and
   `Par (r + 2) = Par r`.
2. Initial values `a(0..8)`: verified directly by `decide`.
3. Generating function in `PowerSeries ℤ`: expand the denominator
   `(1 - X)^3 * (1 + X)^2 * (1 + X^2) * (1 + X + X^2) = 1 - X^2 - X^3 - X^4 + X^5 + X^6 + X^7 - X^9`
   and compare coefficients at `n = 0..8` (using the initial values) and `n = k + 9` (using the
   recurrence).
-/

namespace OMA.S_oeis_a325691_c2_Proof

open OMA.S_oeis_a325691_c2 Finset

private theorem icc_range' (k X : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ Icc k X, f i = ∑ j ∈ range (X + 1 - k), f (k + j) := by
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]

/-- Weighted sum over the partitions `j + i + (r - i - j)` of `r` with fixed smallest part `j`. -/
private def I3 (w : ℕ → ℕ → ℕ → ℕ) (r j : ℕ) : ℕ :=
  ∑ u ∈ range ((r - j) / 2 + 1 - j), w j (j + u) (r - (j + u) - j)

/-- Weighted sum over the partitions of `r` into 3 parts, all at least `k`. -/
private def H3 (w : ℕ → ℕ → ℕ → ℕ) (r k : ℕ) : ℕ :=
  ∑ s ∈ range (r / 3 + 1 - k), I3 w r (k + s)

private theorem I3_shift (w : ℕ → ℕ → ℕ → ℕ) (r j : ℕ) :
    I3 w (r + 3) (j + 1) = I3 (fun x y z => w (x + 1) (y + 1) (z + 1)) r j := by
  unfold I3
  rw [show (r + 3 - (j + 1)) / 2 + 1 - (j + 1) = (r - j) / 2 + 1 - j by omega]
  refine sum_congr rfl fun u hu => ?_
  rw [mem_range] at hu
  rw [show r + 3 - (j + 1 + u) - (j + 1) = r - (j + u) - j + 1 by omega,
    show j + 1 + u = j + u + 1 by omega]

private theorem H3_peel (w : ℕ → ℕ → ℕ → ℕ) (r : ℕ) :
    H3 w (r + 3) 1 = H3 (fun x y z => w (x + 1) (y + 1) (z + 1)) r 1 + I3 w (r + 3) 1 := by
  unfold H3
  rw [show (r + 3) / 3 + 1 - 1 = r / 3 + 1 - 1 + 1 by omega, sum_range_succ',
    Nat.add_zero]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  rw [show 1 + (s + 1) = 1 + s + 1 by omega]
  exact I3_shift w r (1 + s)

private theorem H3_congr (w w' : ℕ → ℕ → ℕ → ℕ) (r k : ℕ) (h : ∀ x y z, w x y z = w' x y z) :
    H3 w r k = H3 w' r k := by
  rw [show w = w' from funext fun x => funext fun y => funext fun z => h x y z]

private theorem H3_add (f g : ℕ → ℕ → ℕ → ℕ) (r k : ℕ) :
    H3 (fun x y z => f x y z + g x y z) r k = H3 f r k + H3 g r k := by
  simp [H3, I3, sum_add_distrib]

/-- The indicator that the largest part `z` is at most `y + x`. -/
private def w (x y z : ℕ) : ℕ := if z ≤ y + x then 1 else 0

/-- The indicator of the near-degenerate partitions `z = x + y + 1`. -/
private def w' (x y z : ℕ) : ℕ := if z = x + y + 1 then 1 else 0

private def C (r : ℕ) : ℕ := H3 w r 1

private def DD (r : ℕ) : ℕ := if r % 2 = 1 then (r - 1) / 4 else 0

private def Par (r : ℕ) : ℕ := r % 2

private theorem I3_deg (r j : ℕ) (hj : 1 ≤ j) :
    I3 w' r j = if r % 2 = 1 ∧ 4 * j + 1 ≤ r then 1 else 0 := by
  unfold I3 w'
  split_ifs with h
  · rw [sum_eq_single_of_mem ((r - 4 * j - 1) / 2) (by simp; omega)]
    · rw [if_pos (by omega)]
    · intro b hb hne
      simp at hb
      exact if_neg (by omega)
  · refine sum_eq_zero fun u hu => ?_
    rw [mem_range] at hu
    rw [if_neg (by omega)]

private theorem cnt (r K : ℕ) :
    ∑ s ∈ range K, (if 4 * (1 + s) + 1 ≤ r then 1 else 0) = min K ((r - 1) / 4) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, ih]
    split_ifs <;> omega

private theorem deg_eq (r : ℕ) : H3 w' r 1 = DD r := by
  unfold H3 DD
  rw [sum_congr rfl fun s _ => I3_deg r (1 + s) (by omega)]
  by_cases hr : r % 2 = 1
  · simp only [hr, true_and]
    rw [cnt, if_pos trivial]
    omega
  · rw [if_neg hr]
    exact sum_eq_zero fun s _ => if_neg fun h => hr h.1

private theorem slice (r : ℕ) : I3 w (r + 3) 1 = 1 := by
  unfold I3 w
  rw [sum_eq_single_of_mem (r / 2) (by simp)]
  · rw [if_pos (by omega)]
  · intro b hb hne
    simp at hb
    exact if_neg (by omega)

private theorem relC (r : ℕ) : C (r + 3) = C r + DD r + 1 := by
  unfold C
  rw [H3_peel, H3_congr _ (fun x y z => w x y z + w' x y z) r 1
    (fun x y z => by unfold w w'; split_ifs <;> omega), H3_add, deg_eq, slice]

private theorem relD (r : ℕ) : DD (r + 4) = DD r + Par r := by
  unfold DD Par
  split_ifs <;> omega

private theorem relP (r : ℕ) : Par (r + 2) = Par r := by
  unfold Par
  omega

private theorem a_eq (n : ℕ) : a n = C n := by
  unfold a C H3
  rw [icc_range']
  refine sum_congr rfl fun s _ => ?_
  unfold I3
  rw [icc_range']
  rfl

private theorem a_rec : ∀ n : ℕ, 8 < n →
    (a n : ℤ) = a (n - 2) + a (n - 3) + a (n - 4) - a (n - 5) - a (n - 6) - a (n - 7) +
      a (n - 9) := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 9 ≤ n from hn)
  simp only [Nat.reduceSubDiff, a_eq]
  have := relC m
  have := relC (m + 2)
  have := relC (m + 4)
  have := relC (m + 6)
  have := relD m
  have := relD (m + 2)
  have := relP m
  grind

private theorem a_init :
    a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 1 ∧ a 4 = 1 ∧ a 5 = 1 ∧ a 6 = 2 ∧ a 7 = 2 ∧ a 8 = 3 := by
  decide

private theorem a_gf :
    PowerSeries.mk (fun n => (a n : ℤ)) *
      ((1 - PowerSeries.X) ^ 3 * (1 + PowerSeries.X) ^ 2 * (1 + PowerSeries.X ^ 2) *
        (1 + PowerSeries.X + PowerSeries.X ^ 2)) =
      PowerSeries.X ^ 3 * (1 + PowerSeries.X - PowerSeries.X ^ 4) := by
  set G : PowerSeries ℤ := PowerSeries.mk (fun n => (a n : ℤ))
  have hL :
      G * ((1 - PowerSeries.X) ^ 3 * (1 + PowerSeries.X) ^ 2 * (1 + PowerSeries.X ^ 2) *
        (1 + PowerSeries.X + PowerSeries.X ^ 2)) =
      G - PowerSeries.X ^ 2 * G - PowerSeries.X ^ 3 * G - PowerSeries.X ^ 4 * G +
        PowerSeries.X ^ 5 * G + PowerSeries.X ^ 6 * G + PowerSeries.X ^ 7 * G -
        PowerSeries.X ^ 9 * G := by
    ring
  have hR :
      (PowerSeries.X : PowerSeries ℤ) ^ 3 * (1 + PowerSeries.X - PowerSeries.X ^ 4) =
      PowerSeries.X ^ 3 + PowerSeries.X ^ 4 - PowerSeries.X ^ 7 := by
    ring
  rw [hL, hR]
  have hcoeff_Xpow : ∀ (k n : ℕ),
      PowerSeries.coeff n (PowerSeries.X ^ k * G) = if k ≤ n then (a (n - k) : ℤ) else 0 := by
    intro k n
    induction k generalizing n with
    | zero => simp [G]
    | succ k ih =>
        rw [pow_succ', mul_assoc]
        cases n with
        | zero =>
            simp [PowerSeries.coeff_zero_eq_constantCoeff]
        | succ m =>
            rw [PowerSeries.coeff_succ_X_mul, ih m]
            simp only [Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub]
  ext n
  simp only [map_sub, map_add, hcoeff_Xpow, PowerSeries.coeff_X_pow]
  have hG : PowerSeries.coeff n G = (a n : ℤ) := PowerSeries.coeff_mk n _
  rw [hG]
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      rcases a_init with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
      simp [h0, h1, h2, h3, h4, h5, h6, h7, h8]
  | k + 9 =>
      have hrec := a_rec (k + 9) (by omega)
      have hne3 : k + 9 ≠ 3 := by omega
      have hne4 : k + 9 ≠ 4 := by omega
      have hne7 : k + 9 ≠ 7 := by omega
      simp only [hne3, hne4, hne7, ↓reduceIte]
      have h2 : 2 ≤ k + 9 := by omega
      have h3 : 3 ≤ k + 9 := by omega
      have h4 : 4 ≤ k + 9 := by omega
      have h5 : 5 ≤ k + 9 := by omega
      have h6 : 6 ≤ k + 9 := by omega
      have h7 : 7 ≤ k + 9 := by omega
      have h9 : 9 ≤ k + 9 := by omega
      simp only [h2, h3, h4, h5, h6, h7, h9, ↓reduceIte]
      linarith

end OMA.S_oeis_a325691_c2_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a325691_c2.main :=
  ⟨OMA.S_oeis_a325691_c2_Proof.a_rec,
   OMA.S_oeis_a325691_c2_Proof.a_gf,
   OMA.S_oeis_a325691_c2_Proof.a_init⟩
