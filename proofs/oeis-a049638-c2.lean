import OMAStatements.S_oeis_a049638_c2
import Mathlib

/-!
Proof of the completing edition of A049638.
Part (i) and the g.f. argument are the proof on upstream main (proofs/oeis-a049638.lean,
PR 22693 by @agchua), copied with namespaces renamed. Part (ii): a lattice point (x,y) of the
rectangle is hidden from (i,j) exactly when gcd(i-x, j-y) > 1 (Bezout), so after reflecting the
rectangle the hidden-point array of A049627 equals the PARI array, and (ii) follows from (i).
-/


namespace OMAA049638c2Helpers

open PowerSeries OMA.S_oeis_a049638_c2

theorem row_eq (m : ℕ) (hm : 2 ≤ m) :
    (∑ j ∈ Finset.range (4 + 1), if 1 < Nat.gcd m j then (1 : ℤ) else 0) =
      1 + (if m % 2 = 0 then 2 else 0) + (if m % 3 = 0 then 1 else 0) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [Nat.gcd_comm m 2, Nat.gcd_rec 2 m, Nat.gcd_comm m 3, Nat.gcd_rec 3 m, Nat.gcd_comm m 4,
    Nat.gcd_rec 4 m]
  simp only [Nat.gcd_zero_right, Nat.gcd_one_right, show 1 < m from hm, ↓reduceIte]
  rw [← Nat.mod_mod_of_dvd m (show 2 ∣ 12 by norm_num),
    ← Nat.mod_mod_of_dvd m (show 3 ∣ 12 by norm_num),
    ← Nat.mod_mod_of_dvd m (show 4 ∣ 12 by norm_num)]
  have : m % 12 < 12 := Nat.mod_lt _ (by norm_num)
  interval_cases m % 12 <;> decide

theorem key (n : ℕ) (h : 1 ≤ n) : a (n + 1) =
    a n + 4 - (if (n + 1) % 2 = 0 then 2 else 0) - (if (n + 1) % 3 = 0 then 1 else 0) := by
  have := row_eq (n + 1) (by omega)
  simp only [a, T, Finset.sum_range_succ _ (n + 1)]
  push_cast
  linarith

theorem cX (f : ℕ → ℚ) (c : ℚ) (n k : ℕ) :
    coeff n (PowerSeries.mk f * (C c * X ^ k)) = if k ≤ n then c * f (n - k) else 0 := by
  rw [mul_left_comm, coeff_C_mul, coeff_mul_X_pow', coeff_mk]
  split_ifs <;> simp

end OMAA049638c2Helpers

open PowerSeries OMA.S_oeis_a049638_c2 OMAA049638c2Helpers in
theorem OMAA049638c2Helpers.parent_gf :
    PowerSeries.mk (fun n => (OMA.S_oeis_a049638_c2.a n : ℚ)) *
        ((1 + PowerSeries.X) * (1 + PowerSeries.X + PowerSeries.X ^ 2) * (PowerSeries.X - 1) ^ 2) =
      2 * ((1 + PowerSeries.X) * (1 + PowerSeries.X + PowerSeries.X ^ 2) * (PowerSeries.X - 1) ^ 2) -
        PowerSeries.X * (-7 - 9 * PowerSeries.X - 5 * PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3 +
          3 * PowerSeries.X ^ 4) := by
  have hD : ((1 + X) * (1 + X + X ^ 2) * (X - 1) ^ 2 : PowerSeries ℚ) =
      C 1 * X ^ 0 - C 1 * X ^ 2 - C 1 * X ^ 3 + C 1 * X ^ 5 := by
    simp only [map_one]
    ring
  have hN : (2 * ((1 + X) * (1 + X + X ^ 2) * (X - 1) ^ 2) - X * (-7 - 9 * X - 5 * X ^ 2
      + 2 * X ^ 3 + 3 * X ^ 4) : PowerSeries ℚ) = C 2 * X ^ 0 + C 7 * X ^ 1 + C 7 * X ^ 2
      + C 3 * X ^ 3 - C 2 * X ^ 4 - C 1 * X ^ 5 := by
    simp only [map_one, map_ofNat]
    ring
  rw [hN, hD]
  ext n
  simp only [mul_add, mul_sub, map_add, map_sub, cX, coeff_C_mul_X_pow]
  rcases Nat.lt_or_ge n 6 with h | h
  · obtain ⟨v0, v1, v2, v3, v4, v5⟩ : a 0 = 2 ∧ a 1 = 7 ∧ a 2 = 9 ∧ a 3 = 12 ∧ a 4 = 14 ∧
        a 5 = 18 := by decide
    interval_cases n <;> simp [v0, v1, v2, v3, v4, v5] <;> norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    have h1 := key (m + 5) (by omega)
    have h2 := key (m + 4) (by omega)
    have h3 := key (m + 2) (by omega)
    have h4 := key (m + 1) (by omega)
    simp only [add_assoc, Nat.reduceAdd] at h1 h2 h3 h4
    have : a (m + 6) - a (m + 4) - a (m + 3) + a (m + 1) = 0 := by
      split_ifs at h1 h2 h3 h4 <;> omega
    qify at this
    simp only [↓reduceIte, Nat.reduceLeDiff, Nat.reduceSubDiff, Nat.reduceEqDiff]
    linarith

namespace OMAA049638c2Helpers

open OMA.S_oeis_a049638_c2

theorem hidden_iff (i j x y : ℕ) (hx : x ≤ i) (hy : y ≤ j) :
    Hidden i j x y ↔ 1 < Nat.gcd (i - x) (j - y) := by
  have cx : ((i - x : ℕ) : ℚ) = (i : ℚ) - x := by push_cast [hx]; ring
  have cy : ((j - y : ℕ) : ℚ) = (j : ℚ) - y := by push_cast [hy]; ring
  constructor
  · rintro ⟨h, k, ⟨⟨t, ⟨ht0, ht1⟩, hq⟩, hne1, hne2⟩⟩
    rw [AffineMap.lineMap_apply_module] at hq
    simp only [Prod.ext_iff, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hq
    obtain ⟨hq1, hq2⟩ := hq
    have e1 : t * ((i - x : ℕ) : ℚ) = (h : ℚ) - x := by rw [cx]; linarith
    have e2 : t * ((j - y : ℕ) : ℚ) = (k : ℚ) - y := by rw [cy]; linarith
    by_contra hg
    rcases Nat.lt_or_ge (Nat.gcd (i - x) (j - y)) 1 with h0 | h1
    · have hg0 : Nat.gcd (i - x) (j - y) = 0 := by omega
      rw [Nat.gcd_eq_zero_iff] at hg0
      have hxi : (x : ℚ) = i := by
        have := hg0.1; have : ((i - x : ℕ) : ℚ) = 0 := by exact_mod_cast this
        linarith
      have hyj : (y : ℚ) = j := by
        have := hg0.2; have : ((j - y : ℕ) : ℚ) = 0 := by exact_mod_cast this
        linarith
      apply hne1
      refine Prod.ext ?_ ?_
      · simp only; rw [← hq1, ← hxi]; ring
      · simp only; rw [← hq2, ← hyj]; ring
    · have hg1 : Nat.gcd (i - x) (j - y) = 1 := by omega
      have bz := Nat.gcd_eq_gcd_ab (i - x) (j - y)
      rw [hg1] at bz
      set A := Nat.gcdA (i - x) (j - y)
      set B := Nat.gcdB (i - x) (j - y)
      have bzq : (1 : ℚ) = ((i - x : ℕ) : ℚ) * A + ((j - y : ℕ) : ℚ) * B := by
        exact_mod_cast bz
      have ht : t = ((h - x) * A + (k - y) * B : ℤ) := by
        push_cast
        calc t = t * 1 := by ring
          _ = (t * ((i - x : ℕ) : ℚ)) * A + (t * ((j - y : ℕ) : ℚ)) * B := by rw [bzq]; ring
          _ = _ := by rw [e1, e2]
      set m : ℤ := (h - x) * A + (k - y) * B
      have m0 : (0 : ℚ) ≤ m := ht ▸ ht0
      have m1 : (m : ℚ) ≤ 1 := ht ▸ ht1
      have m0' : 0 ≤ m := by exact_mod_cast m0
      have m1' : m ≤ 1 := by exact_mod_cast m1
      rcases (show m = 0 ∨ m = 1 by omega) with hm | hm
      · rw [hm] at ht; simp at ht
        apply hne1
        refine Prod.ext ?_ ?_
        · simp only; rw [← hq1, ht]; ring
        · simp only; rw [← hq2, ht]; ring
      · rw [hm] at ht; simp at ht
        apply hne2
        refine Prod.ext ?_ ?_
        · simp only; rw [← hq1, ht]; ring
        · simp only; rw [← hq2, ht]; ring
  · intro hg
    set g := Nat.gcd (i - x) (j - y)
    obtain ⟨u, hu⟩ := Nat.gcd_dvd_left (i - x) (j - y)
    obtain ⟨v, hv⟩ := Nat.gcd_dvd_right (i - x) (j - y)
    have gq : (1 : ℚ) < g := by exact_mod_cast hg
    have gne : (g : ℚ) ≠ 0 := by positivity
    refine ⟨(x : ℤ) + u, (y : ℤ) + v, ⟨⟨1 / (g : ℚ), ⟨by positivity, ?_⟩, ?_⟩, ?_, ?_⟩⟩
    · rw [div_le_one (by positivity)]; exact gq.le
    · rw [AffineMap.lineMap_apply_module]
      have hu' : (i : ℚ) - x = g * u := by rw [← cx]; exact_mod_cast hu
      have hv' : (j : ℚ) - y = g * v := by rw [← cy]; exact_mod_cast hv
      refine Prod.ext ?_ ?_
      · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]; push_cast
        field_simp; linear_combination hu'
      · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]; push_cast
        field_simp; linear_combination hv'
    · intro heq
      simp only [Prod.ext_iff] at heq
      push_cast at heq
      have u0 : (u : ℚ) = 0 := by linarith [heq.1]
      have v0 : (v : ℚ) = 0 := by linarith [heq.2]
      have uz : u = 0 := by exact_mod_cast u0
      have vz : v = 0 := by exact_mod_cast v0
      have h1 : i - x = 0 := by rw [hu, uz, mul_zero]
      have h2 : j - y = 0 := by rw [hv, vz, mul_zero]
      have : g = 0 := by simp only [g, h1, h2, Nat.gcd_zero_left]
      omega
    · intro heq
      simp only [Prod.ext_iff] at heq
      push_cast at heq
      have hu' : (i : ℚ) - x = g * u := by rw [← cx]; exact_mod_cast hu
      have hv' : (j : ℚ) - y = g * v := by rw [← cy]; exact_mod_cast hv
      have u0 : ((g : ℚ) - 1) * u = 0 := by linarith [heq.1]
      have v0 : ((g : ℚ) - 1) * v = 0 := by linarith [heq.2]
      have gm : (g : ℚ) - 1 ≠ 0 := by linarith
      have u0' : (u : ℚ) = 0 := by
        rcases mul_eq_zero.1 u0 with h | h
        · exact absurd h gm
        · exact h
      have v0' : (v : ℚ) = 0 := by
        rcases mul_eq_zero.1 v0 with h | h
        · exact absurd h gm
        · exact h
      have uz : u = 0 := by exact_mod_cast u0'
      have vz : v = 0 := by exact_mod_cast v0'
      have h1 : i - x = 0 := by rw [hu, uz, mul_zero]
      have h2 : j - y = 0 := by rw [hv, vz, mul_zero]
      have : g = 0 := by simp only [g, h1, h2, Nat.gcd_zero_left]
      omega

theorem H_eq (i j : ℕ) :
    (H i j : ℤ) = ∑ x ∈ Finset.range (i + 1), ∑ y ∈ Finset.range (j + 1),
      if 1 < Nat.gcd x y then (1 : ℤ) else 0 := by
  have hset : {p : ℕ × ℕ | p.1 ≤ i ∧ p.2 ≤ j ∧ Hidden i j p.1 p.2} =
      ↑((Finset.range (i + 1) ×ˢ Finset.range (j + 1)).filter
        (fun p : ℕ × ℕ => 1 < Nat.gcd (i - p.1) (j - p.2))) := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_product, Finset.mem_range]
    constructor
    · rintro ⟨hx, hy, hh⟩
      exact ⟨⟨by omega, by omega⟩, (hidden_iff i j x y hx hy).1 hh⟩
    · rintro ⟨⟨hx, hy⟩, hh⟩
      exact ⟨by omega, by omega, (hidden_iff i j x y (by omega) (by omega)).2 hh⟩
  unfold H
  rw [hset, Set.ncard_coe_finset, Finset.card_filter]
  push_cast
  rw [Finset.sum_product]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun y hy => ?_
  simp only [Finset.mem_range] at hx hy
  have e1 : i - (i + 1 - 1 - x) = x := by omega
  have e2 : j - (j + 1 - 1 - y) = y := by omega
  rw [e1, e2]

theorem THid_eq (i j : ℕ) : THid i j = T i j := by
  unfold THid T
  rw [H_eq]

end OMAA049638c2Helpers

open OMA.S_oeis_a049638_c2 OMAA049638c2Helpers in
theorem OMA.solution : type_of% @OMA.S_oeis_a049638_c2.main := by
  refine ⟨parent_gf, ?_⟩
  have : (fun n => (aHid n : ℚ)) = fun n => (a n : ℚ) := by
    funext n; simp only [aHid, a, THid_eq]
  rw [this]
  exact parent_gf
