import OMAStatements.S_oeis_a024219_c2
import Mathlib

/-! Proof of oeis-a024219-c2. Part (i) is the proof on upstream main (taken to be from PR #225224 by
@alecdibble), copied with renamed namespaces. Parts (ii) to (iv) compute e_1(S(n)) = (n+1)(3n+2)/2 and
e_2(S(n)) = n(n+1)(9n^2+9n-2)/8 by induction from e_k(x :: s) = e_k(s) + x e_(k-1)(s), so A = a, and
then reuse (i). -/

namespace A024219C2
open OMA.S_oeis_a024219_c2

lemma floor_val (n : ℕ) (hn : 1 ≤ n) (z : ℤ) (c : ℚ) (hc : c = 2 ∨ c = 4)
    (hz : 4 * (z : ℚ) = 3 * (n : ℚ) ^ 2 + n - c) : a n = z := by
  unfold a
  have hn' : (1 : ℚ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℚ) < 4 * (3 * (n : ℚ) + 2) := by positivity
  rw [Int.floor_eq_iff, le_div_iff₀ hpos, div_lt_iff₀ hpos, show (z : ℚ) = (3 * n ^ 2 + n - c) / 4 by linarith]
  rcases hc with rfl | rfl <;> constructor <;> nlinarith

def cc (n : ℕ) : ℤ := if n % 4 < 2 then 4 else 2

lemma four_a (n : ℕ) (hn : 1 ≤ n) : 4 * a n = 3 * (n : ℤ) ^ 2 + n - cc n := by
  unfold cc
  obtain ⟨k, hk⟩ : ∃ k, n = 4 * k + n % 4 := ⟨n / 4, by omega⟩
  have hr : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  generalize n % 4 = r at hk hr
  interval_cases r
  · rw [floor_val n hn (12 * k ^ 2 + k - 1) 4 (by simp) (by rw [hk]; push_cast; ring), hk]; push_cast; ring
  · rw [floor_val n hn (12 * k ^ 2 + 7 * k) 4 (by simp) (by rw [hk]; push_cast; ring), hk]; push_cast; ring
  · rw [floor_val n hn (12 * k ^ 2 + 13 * k + 3) 2 (by simp) (by rw [hk]; push_cast; ring), hk]; push_cast; ring
  · rw [floor_val n hn (12 * k ^ 2 + 19 * k + 7) 2 (by simp) (by rw [hk]; push_cast; ring), hk]; push_cast; ring

lemma rec_shift (m : ℕ) :
    a (m + 6) - 3 * a (m + 5) + 4 * a (m + 4) - 4 * a (m + 3) + 3 * a (m + 2) - a (m + 1) = 0 := by
  have : cc (m + 6) - 3 * cc (m + 5) + 4 * cc (m + 4) - 4 * cc (m + 3) + 3 * cc (m + 2) - cc (m + 1) = 0 := by
    unfold cc
    split_ifs <;> omega
  have := four_a (m + 6) (by omega)
  have := four_a (m + 5) (by omega)
  have := four_a (m + 4) (by omega)
  have := four_a (m + 3) (by omega)
  have := four_a (m + 2) (by omega)
  have := four_a (m + 1) (by omega)
  push_cast at *
  linarith

end A024219C2

open PowerSeries OMA.S_oeis_a024219_c2 A024219C2 in
theorem a024219c2_part1 : ((∀ n : ℕ, 6 ≤ n → OMA.S_oeis_a024219_c2.a n - 3*OMA.S_oeis_a024219_c2.a (n-1) + 4*OMA.S_oeis_a024219_c2.a (n-2) - 4*OMA.S_oeis_a024219_c2.a (n-3) + 3*OMA.S_oeis_a024219_c2.a (n-4) - OMA.S_oeis_a024219_c2.a (n-5) = 0) ∧ ((1 + PowerSeries.X^2) * (1-PowerSeries.X)^3 * OMA.S_oeis_a024219_c2.F = (3 : PowerSeries ℤ)*PowerSeries.X^2 - 2*PowerSeries.X^3 + 3*PowerSeries.X^4 - PowerSeries.X^5)) := by
  have r (m : ℕ) : a (m + 6) = 3 * a (m + 5) - 4 * a (m + 4) + 4 * a (m + 3) - 3 * a (m + 2) + a (m + 1) := by
    linarith [rec_shift m]
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    simpa using rec_shift m
  · simp only [F]
    ring_nf
    ext n
    rcases n with _ | _ | _ | _ | _ | _ | n <;> simp [coeff_mul_X_pow', coeff_X_pow, coeff_X, ← map_ofNat C, coeff_mul_C, coeff_succ_mul_X, coeff_X_pow_mul', coeff_succ_X_mul, coeff_C_mul, -eq_intCast, r] <;> norm_num [a] <;> ring

namespace A024219C2E
open OMA.S_oeis_a024219_c2

lemma esymm_cons (x : ℚ) (s : Multiset ℚ) (k : ℕ) :
    (x ::ₘ s).esymm (k + 1) = s.esymm (k + 1) + x * s.esymm k := by
  simp only [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add,
    Multiset.map_map, Function.comp_def, Multiset.prod_cons, Multiset.sum_map_mul_left]

lemma esymm_zero' (s : Multiset ℚ) : s.esymm 0 = 1 := by simp [Multiset.esymm]

lemma S_succ (n : ℕ) : S (n + 1) = (3 * ((n + 1 : ℕ) : ℚ) + 1) ::ₘ S n := by
  simp [S, Multiset.range_succ]

lemma S_zero : S 0 = {1} := by simp [S]

lemma e1 (n : ℕ) : (S n).esymm 1 = ((n : ℚ) + 1) * (3 * n + 2) / 2 := by
  induction n with
  | zero => simp [S_zero, Multiset.esymm, Multiset.powersetCard_one]
  | succ n ih => rw [S_succ, esymm_cons, ih, esymm_zero']; push_cast; ring

lemma e2 (n : ℕ) : (S n).esymm 2 = (n : ℚ) * (n + 1) * (9 * n ^ 2 + 9 * n - 2) / 8 := by
  induction n with
  | zero => simp [S_zero, Multiset.esymm]
  | succ n ih => rw [S_succ, esymm_cons, ih, e1]; push_cast; ring

lemma ratio (n : ℕ) : (S n).esymm 2 / (S n).esymm 1 =
    (n : ℚ) * (9 * (n : ℚ) ^ 2 + 9 * (n : ℚ) - 2) / (4 * (3 * (n : ℚ) + 2)) := by
  rw [e1, e2]
  have h1 : ((n : ℚ) + 1) ≠ 0 := by positivity
  have h2 : (3 * (n : ℚ) + 2) ≠ 0 := by positivity
  field_simp
  ring

lemma A_eq : A = a := by
  funext n
  simp only [A, a, ratio]

end A024219C2E

theorem OMA.solution : type_of% @OMA.S_oeis_a024219_c2.main := by
  have h1 := a024219c2_part1
  refine ⟨h1, fun n _ => by rw [A024219C2E.A_eq], ?_, ?_⟩
  · intro n hn
    have := h1.1 n hn
    rw [A024219C2E.A_eq]
    linarith
  · rw [A024219C2E.A_eq]
    exact h1.2
