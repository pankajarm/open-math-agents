import OMAStatements.S_oeis_a190952_c2
import Mathlib

/-
Route. Conjecture 1: the earlier proof of oeis-a190952 (pull request 47903 by ivillar), reused: for x > 0,
exp x < x^m iff x < m log x, and log x / x is antitone on [e, ∞). Conjecture 2: a pair (j, k) with
j + f(k) = N is fixed by k, and such k are those with f(k) < N, that is exp(k+1) < (k+1)^N. For N ≥ 3 these
are 1 ≤ k ≤ a(N) - 1 (the set of m ≥ 2 with exp m < m^N is the interval from 2 to a(N)); for N ≤ 2 there
are none, as N log m ≤ 2m/e < m.
-/

open Nat Finset Set Real Int

namespace OMA.P_oeis_a190952_c2

open OMA.S_oeis_a190952_c2

theorem key (m : ℕ) {x : ℝ} (hx : 0 < x) : exp x < x ^ m ↔ x < m * Real.log x := by
  have h : x ^ m = exp (m * Real.log x) := by
    rw [← Real.log_pow, exp_log (pow_pos hx m)]
  rw [h, exp_lt_exp]

theorem bdd (m : ℕ) : BddAbove {k : ℕ | exp k < (k : ℝ) ^ m} := by
  refine ⟨(m + 1).factorial, fun k hk => ?_⟩
  by_contra hlt
  push_neg at hlt
  simp only [mem_setOf_eq] at hk
  have hk0 : (0 : ℝ) ≤ k := cast_nonneg k
  have hf : (0 : ℝ) < (m + 1).factorial := mod_cast factorial_pos _
  have hkf : ((m + 1).factorial : ℝ) ≤ k := mod_cast hlt.le
  have h1 := pow_div_factorial_le_exp (k : ℝ) hk0 (m + 1)
  have h2 : (k : ℝ) ^ m ≤ (k : ℝ) ^ (m + 1) / (m + 1).factorial := by
    rw [le_div_iff₀ hf, pow_succ]
    exact mul_le_mul_of_nonneg_left hkf (pow_nonneg hk0 m)
  linarith

theorem ge_of_mem (m k : ℕ) (hk : exp k < (k : ℝ) ^ m) : k ≤ a m :=
  le_csSup (bdd m) hk

theorem ch (m n : ℕ) (hm : 3 ≤ m) (hn : 1 ≤ n) :
    a m ≤ n ↔ (m : ℝ) ≤ ((n : ℝ) + 1) / Real.log ((n : ℝ) + 1) := by
  have hx : (1 : ℝ) < (n : ℝ) + 1 := by norm_cast; omega
  have hl : 0 < Real.log ((n : ℝ) + 1) := log_pos hx
  rw [le_div_iff₀ hl]
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    have hmem : exp ((n + 1 : ℕ) : ℝ) < ((n + 1 : ℕ) : ℝ) ^ m := by
      rw [key m (by positivity)]
      push_cast
      linarith
    have := ge_of_mem m (n + 1) hmem
    omega
  · intro h
    show sSup {k : ℕ | exp k < (k : ℝ) ^ m} ≤ n
    apply csSup_le'
    intro k hk
    simp only [mem_setOf_eq] at hk
    by_contra hkn
    push_neg at hkn
    have hk1 : ((n : ℝ) + 1) ≤ k := mod_cast hkn
    have hkpos : (0 : ℝ) < k := by linarith
    rw [key m hkpos] at hk
    have hm' : (3 : ℝ) ≤ m := mod_cast hm
    rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | h2
    · norm_num at h
      nlinarith [log_two_gt_d9]
    · have he : exp 1 ≤ (n : ℝ) + 1 := by
        have := exp_one_lt_d9
        have : (2 : ℝ) ≤ n := mod_cast h2
        linarith
      have hanti := log_div_self_antitoneOn (mem_Ici.mpr he)
        (mem_Ici.mpr (le_trans he hk1)) hk1
      simp only at hanti
      rw [div_le_div_iff₀ hkpos (by linarith)] at hanti
      have hm0 : (0 : ℝ) < m := by linarith
      have e1 : (k : ℝ) * ((n : ℝ) + 1) < (m * Real.log k) * ((n : ℝ) + 1) :=
        mul_lt_mul_of_pos_right hk (by linarith)
      have e2 : (m : ℝ) * (Real.log k * ((n : ℝ) + 1)) ≤ m * (Real.log ((n : ℝ) + 1) * k) :=
        mul_le_mul_of_nonneg_left hanti hm0.le
      have e3 : (m : ℝ) * Real.log ((n : ℝ) + 1) * k ≤ ((n : ℝ) + 1) * k :=
        mul_le_mul_of_nonneg_right h hkpos.le
      nlinarith [e1, e2, e3]


theorem item1 : ∀ n : ℕ, 1 ≤ n →
    ({m : ℕ | 3 ≤ m ∧ a m ≤ n}.ncard : ℤ) =
      ⌊((n : ℝ) + 1) / Real.log ((n : ℝ) + 1)⌋ - 2 := by
  intro n hn
  have hx : (1 : ℝ) < (n : ℝ) + 1 := by norm_cast; omega
  have hl : 0 < Real.log ((n : ℝ) + 1) := log_pos hx
  set t := ((n : ℝ) + 1) / Real.log ((n : ℝ) + 1) with ht
  have ht0 : 0 ≤ t := by positivity
  have ht2 : 2 ≤ t := by
    rw [ht, le_div_iff₀ hl]
    have h1 := log_le_sub_one_of_pos (show 0 < ((n : ℝ) + 1) / exp 1 by positivity)
    rw [log_div (by positivity) (by positivity), log_exp] at h1
    have he2 : 2 ≤ exp 1 := by
      have := add_one_le_exp (1 : ℝ)
      linarith
    have h3 : ((n : ℝ) + 1) / exp 1 ≤ ((n : ℝ) + 1) / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have hset : {m : ℕ | 3 ≤ m ∧ a m ≤ n} = ↑(Finset.Icc 3 ⌊t⌋₊) := by
    ext m
    simp only [mem_setOf_eq, coe_Icc, Set.mem_Icc]
    exact ⟨fun ⟨h3, h⟩ => ⟨h3, le_floor ((ch m n h3 hn).1 h)⟩, fun ⟨h3, h⟩ => ⟨h3, (ch m n h3 hn).2 (le_trans (cast_le.mpr h) (floor_le ht0))⟩⟩
  rw [hset, ncard_coe_finset, Nat.card_Icc]
  have hF : 2 ≤ ⌊t⌋₊ := le_floor (mod_cast ht2)
  have hfl : ⌊t⌋ = ((⌊t⌋₊ : ℕ) : ℤ) :=
    Int.floor_eq_iff.2 ⟨mod_cast floor_le ht0, mod_cast Nat.lt_floor_add_one t⟩
  rw [hfl]
  omega

theorem two_mem (N : ℕ) (hN : 3 ≤ N) : exp ((2 : ℕ) : ℝ) < ((2 : ℕ) : ℝ) ^ N := by
  rw [key N (by norm_num)]
  have hl := log_two_gt_d9
  have h3 : (3 : ℝ) ≤ N := mod_cast hN
  push_cast
  nlinarith

theorem mem_of_le (N m : ℕ) (hN : 3 ≤ N) (h2 : 2 ≤ m) (hm : m ≤ a N) :
    exp (m : ℝ) < (m : ℝ) ^ N := by
  have haN : exp ((a N : ℕ) : ℝ) < ((a N : ℕ) : ℝ) ^ N :=
    Nat.sSup_mem ⟨2, two_mem N hN⟩ (bdd N)
  rcases (show m = 2 ∨ 3 ≤ m by omega) with rfl | h3
  · exact two_mem N hN
  · have hm0 : (0 : ℝ) < m := by
      have : (3 : ℝ) ≤ m := mod_cast h3
      linarith
    have hA0 : (0 : ℝ) < (a N : ℝ) := by
      have : (m : ℝ) ≤ a N := mod_cast hm
      linarith
    rw [key N hA0] at haN
    rw [key N hm0]
    have he : exp 1 ≤ (m : ℝ) := by
      have := exp_one_lt_d9
      have : (3 : ℝ) ≤ m := mod_cast h3
      linarith
    have hmA : (m : ℝ) ≤ a N := mod_cast hm
    have hanti := log_div_self_antitoneOn (mem_Ici.mpr he) (mem_Ici.mpr (le_trans he hmA)) hmA
    simp only at hanti
    rw [div_le_div_iff₀ hA0 hm0] at hanti
    have hN0 : (0 : ℝ) < N := by
      have : (3 : ℝ) ≤ N := mod_cast hN
      linarith
    have e1 : (m : ℝ) * (a N : ℝ) < (m : ℝ) * (N * Real.log (a N)) :=
      mul_lt_mul_of_pos_left haN hm0
    have e2 : (N : ℝ) * (Real.log (a N) * m) ≤ N * (Real.log m * a N) :=
      mul_le_mul_of_nonneg_left hanti hN0.le
    by_contra hc
    push_neg at hc
    have e3 : (N : ℝ) * Real.log m * a N ≤ m * a N := mul_le_mul_of_nonneg_right hc hA0.le
    nlinarith [e1, e2, e3]

theorem not_mem_small (N m : ℕ) (hN : N ≤ 2) (h2 : 2 ≤ m) : ¬ exp (m : ℝ) < (m : ℝ) ^ N := by
  have hm0 : (0 : ℝ) < m := by
    have : (2 : ℝ) ≤ m := mod_cast h2
    linarith
  rw [key N hm0]
  push_neg
  have h1 := log_le_sub_one_of_pos (show 0 < (m : ℝ) / exp 1 by positivity)
  rw [log_div hm0.ne' (by positivity), log_exp] at h1
  have he2 : 2 ≤ exp 1 := by
    have := add_one_le_exp (1 : ℝ)
    linarith
  have hlog0 : 0 ≤ Real.log m := Real.log_nonneg (by
    have : (2 : ℝ) ≤ m := mod_cast h2
    linarith)
  have hN2 : (N : ℝ) ≤ 2 := mod_cast hN
  have h3 : (m : ℝ) / exp 1 ≤ (m : ℝ) / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h4 : (N : ℝ) * Real.log m ≤ 2 * Real.log m := mul_le_mul_of_nonneg_right hN2 hlog0
  linarith

theorem f_iff (k N : ℕ) (hk : 1 ≤ k) :
    f k + 1 ≤ (N : ℤ) ↔ exp (((k + 1 : ℕ)) : ℝ) < (((k + 1 : ℕ)) : ℝ) ^ N := by
  have hx : (1 : ℝ) < (k : ℝ) + 1 := by
    have : (1 : ℝ) ≤ k := mod_cast hk
    linarith
  have hl : 0 < Real.log ((k : ℝ) + 1) := log_pos hx
  rw [key N (by positivity)]
  push_cast
  rw [show f k + 1 ≤ (N : ℤ) ↔ f k < (N : ℤ) by omega, f, Int.floor_lt, div_lt_iff₀ hl]
  push_cast
  rfl

theorem pairs_ncard (N : ℕ) :
    {p : ℕ × ℕ | 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ (p.1 : ℤ) + f p.2 = N}.ncard =
      {k : ℕ | 1 ≤ k ∧ f k + 1 ≤ (N : ℤ)}.ncard := by
  apply Set.ncard_congr (fun p _ => p.2)
  · rintro ⟨j, k⟩ ⟨hj, hk, he⟩
    refine ⟨hk, ?_⟩
    simp only at he ⊢
    have : (1 : ℤ) ≤ j := mod_cast hj
    omega
  · rintro ⟨j, k⟩ ⟨j', k'⟩ ⟨_, _, he⟩ ⟨_, _, he'⟩ h
    simp only at h he he'
    subst h
    have : (j : ℤ) = j' := by omega
    simp only [Prod.mk.injEq, and_true]
    exact_mod_cast this
  · rintro k ⟨hk, hf⟩
    refine ⟨(((N : ℤ) - f k).toNat, k), ⟨?_, hk, ?_⟩, rfl⟩
    · simp only
      omega
    · simp only
      rw [Int.toNat_of_nonneg (by omega)]
      ring

theorem coeff_big (N : ℕ) (hN : 3 ≤ N) : gfCoeff N = a N := by
  have h2 : 2 ≤ a N := le_csSup (bdd N) (two_mem N hN)
  have hset : {k : ℕ | 1 ≤ k ∧ f k + 1 ≤ (N : ℤ)} = ↑(Finset.Icc 1 (a N - 1)) := by
    ext k
    simp only [mem_setOf_eq, coe_Icc, Set.mem_Icc]
    constructor
    · rintro ⟨hk, hf⟩
      rw [f_iff k N hk] at hf
      have := ge_of_mem N (k + 1) hf
      omega
    · rintro ⟨hk, hka⟩
      refine ⟨hk, (f_iff k N hk).2 (mem_of_le N (k + 1) hN (by omega) (by omega))⟩
  unfold gfCoeff
  rw [pairs_ncard, hset, ncard_coe_finset, Nat.card_Icc, if_pos (by omega)]
  omega

theorem coeff_small (N : ℕ) (hN : N ≤ 2) : gfCoeff N = if 1 ≤ N then 1 else 0 := by
  have hset : {k : ℕ | 1 ≤ k ∧ f k + 1 ≤ (N : ℤ)} = ∅ := by
    ext k
    simp only [mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hk hf
    rw [f_iff k N hk] at hf
    exact not_mem_small N (k + 1) hN (by omega) hf
  unfold gfCoeff
  rw [pairs_ncard, hset, Set.ncard_empty, zero_add]

theorem item2 :
    PowerSeries.mk (fun N => (gfCoeff N : ℤ)) =
      PowerSeries.mk (fun n => if 3 ≤ n then (a n : ℤ) else 0) + PowerSeries.X + PowerSeries.X ^ 2 := by
  ext N
  rw [map_add, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_X,
    PowerSeries.coeff_X_pow]
  rcases (show N ≤ 2 ∨ 3 ≤ N by omega) with h | h
  · rw [coeff_small N h]
    interval_cases N <;> simp
  · rw [coeff_big N h, if_pos h, if_neg (by omega), if_neg (by omega)]
    simp

end OMA.P_oeis_a190952_c2

open OMA.P_oeis_a190952_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a190952_c2.main := ⟨item1, item2⟩
