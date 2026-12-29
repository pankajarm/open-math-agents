import OMAStatements.S_oeis_a071283_c2

/-!
Proof outline. The insertion rule is evaluated at positions written as q (n+2) + r.
For each order n from 1 to 4 this gives the symbol of the order n stream at the
positions n (n+1) s + c that are needed: a separator or a fraction whose numerator
is linear in s. The order 4 numerators at 10 s + c, c = 0, ..., 9, are
2s, 4s, 3s, 1s, 4s + 1, 3s + 1, 4s + 2, 2s + 1, 3s + 2, 4s + 3.
Both parts of the statement follow from these 10 values.
-/

namespace OMA.P_oeis_a071283_c2

open OMA.S_oeis_a071283_c2 Finset

theorem es (n : ℕ) (old : ℕ → Symbol) (i q r : ℕ) (hq : i = q * (n + 2) + r) (hr : r < n + 2) :
    expandStream n old i =
      if r + 1 < n then old (q * n + r)
      else if r + 1 = n then
        if ((q + 1) * n) % 2 = 1 then Symbol.frac q (n + 1) else old ((q + 1) * n - 1)
      else if r = n then
        if ((q + 1) * n) % 2 = 1 then Symbol.sep else Symbol.frac q (n + 1)
      else old ((q + 1) * n - 1) := by
  have h1 : i / (n + 2) = q := by
    rw [hq, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr]; simp
  have h2 : i % (n + 2) = r := by
    rw [hq, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  simp only [expandStream, h1, h2]

theorem es_lt (n : ℕ) (old : ℕ → Symbol) (i q r : ℕ) (hq : i = q * (n + 2) + r)
    (hr : r < n + 2) (h : r + 1 < n) : expandStream n old i = old (q * n + r) := by
  rw [es n old i q r hq hr, if_pos h]

theorem es_frac (n : ℕ) (old : ℕ → Symbol) (i q r : ℕ) (hq : i = q * (n + 2) + r)
    (hr : r < n + 2) (h : r + 1 = n) (hj : ((q + 1) * n) % 2 = 1) :
    expandStream n old i = Symbol.frac q (n + 1) := by
  rw [es n old i q r hq hr, if_neg (by omega), if_pos h, if_pos hj]

theorem es_old (n : ℕ) (old : ℕ → Symbol) (i q r : ℕ) (hq : i = q * (n + 2) + r)
    (hr : r < n + 2) (h : r + 1 = n) (hj : ((q + 1) * n) % 2 = 0) :
    expandStream n old i = old ((q + 1) * n - 1) := by
  rw [es n old i q r hq hr, if_neg (by omega), if_pos h, if_neg (by omega)]

theorem es_sep (n : ℕ) (old : ℕ → Symbol) (i q r : ℕ) (hq : i = q * (n + 2) + r)
    (hr : r < n + 2) (h : r = n) (hj : ((q + 1) * n) % 2 = 1) :
    expandStream n old i = Symbol.sep := by
  rw [es n old i q r hq hr, if_neg (by omega), if_neg (by omega), if_pos h, if_pos hj]

theorem es_frac' (n : ℕ) (old : ℕ → Symbol) (i q r : ℕ) (hq : i = q * (n + 2) + r)
    (hr : r < n + 2) (h : r = n) (hj : ((q + 1) * n) % 2 = 0) :
    expandStream n old i = Symbol.frac q (n + 1) := by
  rw [es n old i q r hq hr, if_neg (by omega), if_neg (by omega), if_pos h, if_neg (by omega)]

theorem es_last (n : ℕ) (old : ℕ → Symbol) (i q r : ℕ) (hq : i = q * (n + 2) + r)
    (hr : r < n + 2) (h : r = n + 1) : expandStream n old i = old ((q + 1) * n - 1) := by
  rw [es n old i q r hq hr, if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem p1 (i : ℕ) :
    peirce 1 i = if i % 2 = 0 then Symbol.frac (i / 2) 1 else Symbol.sep := rfl

theorem p2 (i : ℕ) : peirce 2 i = expandStream 1 (peirce 1) i := rfl

theorem p3 (i : ℕ) : peirce 3 i = expandStream 2 (peirce 2) i := rfl

theorem p4 (i : ℕ) : peirce 4 i = expandStream 3 (peirce 3) i := rfl

theorem q2_0 (s : ℕ) : peirce 2 (6 * s + 0) = Symbol.frac (2 * s + 0) 2 := by
  rw [p2, es_frac 1 _ (6 * s + 0) (2 * s + 0) 0 (by ring) (by norm_num) (by norm_num) (by omega)]

theorem q3_0 (s : ℕ) : peirce 3 (12 * s + 0) = Symbol.frac (2 * s + 0) 2 := by
  rw [p3, es_lt 2 _ (12 * s + 0) (3 * s + 0) 0 (by ring) (by norm_num) (by norm_num),
    show (3 * s + 0) * 2 + 0 = 6 * s + 0 from by ring, q2_0]

theorem q4_0 (s : ℕ) : peirce 4 (20 * s + 0) = Symbol.frac (2 * s + 0) 2 := by
  rw [p4, es_lt 3 _ (20 * s + 0) (4 * s + 0) 0 (by ring) (by norm_num) (by norm_num),
    show (4 * s + 0) * 3 + 0 = 12 * s + 0 from by ring, q3_0]

theorem q4_2 (s : ℕ) : peirce 4 (20 * s + 2) = Symbol.frac (4 * s + 0) 4 := by
  rw [p4, es_frac 3 _ (20 * s + 2) (4 * s + 0) 2 (by ring) (by norm_num) (by norm_num) (by omega)]

theorem q3_2 (s : ℕ) : peirce 3 (12 * s + 2) = Symbol.frac (3 * s + 0) 3 := by
  rw [p3, es_frac' 2 _ (12 * s + 2) (3 * s + 0) 2 (by ring) (by norm_num) (by norm_num) (by omega)]

theorem q4_4 (s : ℕ) : peirce 4 (20 * s + 4) = Symbol.frac (3 * s + 0) 3 := by
  rw [p4, es_last 3 _ (20 * s + 4) (4 * s + 0) 4 (by ring) (by norm_num) (by norm_num),
    show ((4 * s + 0) + 1) * 3 - 1 = 12 * s + 2 from by omega, q3_2]

theorem q1_0 (s : ℕ) : peirce 1 (2 * s + 0) = Symbol.frac (1 * s + 0) 1 := by
  rw [p1, if_pos (by omega), show (2 * s + 0) / 2 = 1 * s + 0 from by omega]

theorem q2_2 (s : ℕ) : peirce 2 (6 * s + 2) = Symbol.frac (1 * s + 0) 1 := by
  rw [p2, es_last 1 _ (6 * s + 2) (2 * s + 0) 2 (by ring) (by norm_num) (by norm_num),
    show ((2 * s + 0) + 1) * 1 - 1 = 2 * s + 0 from by omega, q1_0]

theorem q3_4 (s : ℕ) : peirce 3 (12 * s + 4) = Symbol.frac (1 * s + 0) 1 := by
  rw [p3, es_lt 2 _ (12 * s + 4) (3 * s + 1) 0 (by ring) (by norm_num) (by norm_num),
    show (3 * s + 1) * 2 + 0 = 6 * s + 2 from by ring, q2_2]

theorem q4_6 (s : ℕ) : peirce 4 (20 * s + 6) = Symbol.frac (1 * s + 0) 1 := by
  rw [p4, es_lt 3 _ (20 * s + 6) (4 * s + 1) 1 (by ring) (by norm_num) (by norm_num),
    show (4 * s + 1) * 3 + 1 = 12 * s + 4 from by ring, q3_4]

theorem q4_8 (s : ℕ) : peirce 4 (20 * s + 8) = Symbol.frac (4 * s + 1) 4 := by
  rw [p4, es_frac' 3 _ (20 * s + 8) (4 * s + 1) 3 (by ring) (by norm_num) (by norm_num) (by omega)]

theorem q3_6 (s : ℕ) : peirce 3 (12 * s + 6) = Symbol.frac (3 * s + 1) 3 := by
  rw [p3, es_frac' 2 _ (12 * s + 6) (3 * s + 1) 2 (by ring) (by norm_num) (by norm_num) (by omega)]

theorem q4_10 (s : ℕ) : peirce 4 (20 * s + 10) = Symbol.frac (3 * s + 1) 3 := by
  rw [p4, es_lt 3 _ (20 * s + 10) (4 * s + 2) 0 (by ring) (by norm_num) (by norm_num),
    show (4 * s + 2) * 3 + 0 = 12 * s + 6 from by ring, q3_6]

theorem q4_12 (s : ℕ) : peirce 4 (20 * s + 12) = Symbol.frac (4 * s + 2) 4 := by
  rw [p4, es_frac 3 _ (20 * s + 12) (4 * s + 2) 2 (by ring) (by norm_num) (by norm_num) (by omega)]

theorem q2_4 (s : ℕ) : peirce 2 (6 * s + 4) = Symbol.frac (2 * s + 1) 2 := by
  rw [p2, es_frac' 1 _ (6 * s + 4) (2 * s + 1) 1 (by ring) (by norm_num) (by norm_num) (by omega)]

theorem q3_8 (s : ℕ) : peirce 3 (12 * s + 8) = Symbol.frac (2 * s + 1) 2 := by
  rw [p3, es_lt 2 _ (12 * s + 8) (3 * s + 2) 0 (by ring) (by norm_num) (by norm_num),
    show (3 * s + 2) * 2 + 0 = 6 * s + 4 from by ring, q2_4]

theorem q4_14 (s : ℕ) : peirce 4 (20 * s + 14) = Symbol.frac (2 * s + 1) 2 := by
  rw [p4, es_last 3 _ (20 * s + 14) (4 * s + 2) 4 (by ring) (by norm_num) (by norm_num),
    show ((4 * s + 2) + 1) * 3 - 1 = 12 * s + 8 from by omega, q3_8]

theorem q3_10 (s : ℕ) : peirce 3 (12 * s + 10) = Symbol.frac (3 * s + 2) 3 := by
  rw [p3, es_frac' 2 _ (12 * s + 10) (3 * s + 2) 2 (by ring) (by norm_num) (by norm_num) (by omega)]

theorem q4_16 (s : ℕ) : peirce 4 (20 * s + 16) = Symbol.frac (3 * s + 2) 3 := by
  rw [p4, es_lt 3 _ (20 * s + 16) (4 * s + 3) 1 (by ring) (by norm_num) (by norm_num),
    show (4 * s + 3) * 3 + 1 = 12 * s + 10 from by ring, q3_10]

theorem q4_18 (s : ℕ) : peirce 4 (20 * s + 18) = Symbol.frac (4 * s + 3) 4 := by
  rw [p4, es_frac' 3 _ (20 * s + 18) (4 * s + 3) 3 (by ring) (by norm_num) (by norm_num) (by omega)]

theorem v0 (s : ℕ) : numeratorAt 4 (10 * s + 0) = 2 * s + 0 := by
  unfold numeratorAt
  rw [show 2 * (10 * s + 0) = 20 * s + 0 from by ring, q4_0]

theorem v1 (s : ℕ) : numeratorAt 4 (10 * s + 1) = 4 * s + 0 := by
  unfold numeratorAt
  rw [show 2 * (10 * s + 1) = 20 * s + 2 from by ring, q4_2]

theorem v2 (s : ℕ) : numeratorAt 4 (10 * s + 2) = 3 * s + 0 := by
  unfold numeratorAt
  rw [show 2 * (10 * s + 2) = 20 * s + 4 from by ring, q4_4]

theorem v3 (s : ℕ) : numeratorAt 4 (10 * s + 3) = 1 * s + 0 := by
  unfold numeratorAt
  rw [show 2 * (10 * s + 3) = 20 * s + 6 from by ring, q4_6]

theorem v4 (s : ℕ) : numeratorAt 4 (10 * s + 4) = 4 * s + 1 := by
  unfold numeratorAt
  rw [show 2 * (10 * s + 4) = 20 * s + 8 from by ring, q4_8]

theorem v5 (s : ℕ) : numeratorAt 4 (10 * s + 5) = 3 * s + 1 := by
  unfold numeratorAt
  rw [show 2 * (10 * s + 5) = 20 * s + 10 from by ring, q4_10]

theorem v6 (s : ℕ) : numeratorAt 4 (10 * s + 6) = 4 * s + 2 := by
  unfold numeratorAt
  rw [show 2 * (10 * s + 6) = 20 * s + 12 from by ring, q4_12]

theorem v7 (s : ℕ) : numeratorAt 4 (10 * s + 7) = 2 * s + 1 := by
  unfold numeratorAt
  rw [show 2 * (10 * s + 7) = 20 * s + 14 from by ring, q4_14]

theorem v8 (s : ℕ) : numeratorAt 4 (10 * s + 8) = 3 * s + 2 := by
  unfold numeratorAt
  rw [show 2 * (10 * s + 8) = 20 * s + 16 from by ring, q4_16]

theorem v9 (s : ℕ) : numeratorAt 4 (10 * s + 9) = 4 * s + 3 := by
  unfold numeratorAt
  rw [show 2 * (10 * s + 9) = 20 * s + 18 from by ring, q4_18]

theorem split (i : ℕ) : ∃ s r, r < 10 ∧ i = 10 * s + r :=
  ⟨i / 10, i % 10, Nat.mod_lt _ (by norm_num), by omega⟩

theorem rec_part (i : ℕ) : (numeratorAt 4 (i + 20) : ℤ) =
    2 * (numeratorAt 4 (i + 10) : ℤ) - (numeratorAt 4 i : ℤ) := by
  obtain ⟨s, r, hr, rfl⟩ := split i
  interval_cases r
  · rw [show 10 * s + 0 + 20 = 10 * (s + 2) + 0 from by ring,
      show 10 * s + 0 + 10 = 10 * (s + 1) + 0 from by ring, v0, v0, v0]
    push_cast; ring
  · rw [show 10 * s + 1 + 20 = 10 * (s + 2) + 1 from by ring,
      show 10 * s + 1 + 10 = 10 * (s + 1) + 1 from by ring, v1, v1, v1]
    push_cast; ring
  · rw [show 10 * s + 2 + 20 = 10 * (s + 2) + 2 from by ring,
      show 10 * s + 2 + 10 = 10 * (s + 1) + 2 from by ring, v2, v2, v2]
    push_cast; ring
  · rw [show 10 * s + 3 + 20 = 10 * (s + 2) + 3 from by ring,
      show 10 * s + 3 + 10 = 10 * (s + 1) + 3 from by ring, v3, v3, v3]
    push_cast; ring
  · rw [show 10 * s + 4 + 20 = 10 * (s + 2) + 4 from by ring,
      show 10 * s + 4 + 10 = 10 * (s + 1) + 4 from by ring, v4, v4, v4]
    push_cast; ring
  · rw [show 10 * s + 5 + 20 = 10 * (s + 2) + 5 from by ring,
      show 10 * s + 5 + 10 = 10 * (s + 1) + 5 from by ring, v5, v5, v5]
    push_cast; ring
  · rw [show 10 * s + 6 + 20 = 10 * (s + 2) + 6 from by ring,
      show 10 * s + 6 + 10 = 10 * (s + 1) + 6 from by ring, v6, v6, v6]
    push_cast; ring
  · rw [show 10 * s + 7 + 20 = 10 * (s + 2) + 7 from by ring,
      show 10 * s + 7 + 10 = 10 * (s + 1) + 7 from by ring, v7, v7, v7]
    push_cast; ring
  · rw [show 10 * s + 8 + 20 = 10 * (s + 2) + 8 from by ring,
      show 10 * s + 8 + 10 = 10 * (s + 1) + 8 from by ring, v8, v8, v8]
    push_cast; ring
  · rw [show 10 * s + 9 + 20 = 10 * (s + 2) + 9 from by ring,
      show 10 * s + 9 + 10 = 10 * (s + 1) + 9 from by ring, v9, v9, v9]
    push_cast; ring

theorem lookup_zero (k : ℕ) (hk : 20 ≤ k) : [0, 0, 0, 0, 1, 1, 2, 1, 2, 3, 2, 4, 3, 1, 3, 2, 2, 1, 1, 1][k]! = 0 := by
  rw [getElem!_neg]
  · rfl
  · simp; omega

/-- The series coefficient at 10 s + r has two terms: k = r and k = r + 10. -/
theorem gf_all (s r : ℕ) (hr : r < 10) :
    gfCoeff 10 [0, 0, 0, 0, 1, 1, 2, 1, 2, 3, 2, 4, 3, 1, 3, 2, 2, 1, 1, 1] (10 * s + r)
      = [0, 0, 0, 0, 1, 1, 2, 1, 2, 3, 2, 4, 3, 1, 3, 2, 2, 1, 1, 1][r]! * (s + 1) + [0, 0, 0, 0, 1, 1, 2, 1, 2, 3, 2, 4, 3, 1, 3, 2, 2, 1, 1, 1][r + 10]! * s := by
  unfold gfCoeff
  have hterm : ∀ k ∈ range (10 * s + r + 1),
      [0, 0, 0, 0, 1, 1, 2, 1, 2, 3, 2, 4, 3, 1, 3, 2, 2, 1, 1, 1][k]! *
        (if (10 * s + r - k) % 10 = 0 then (10 * s + r - k) / 10 + 1 else 0)
      = (if k = r then [0, 0, 0, 0, 1, 1, 2, 1, 2, 3, 2, 4, 3, 1, 3, 2, 2, 1, 1, 1][r]! * (s + 1) else 0)
        + (if k = r + 10 then [0, 0, 0, 0, 1, 1, 2, 1, 2, 3, 2, 4, 3, 1, 3, 2, 2, 1, 1, 1][r + 10]! * s else 0) := by
    intro k hk
    have hk' : k ≤ 10 * s + r := by
      have := mem_range.mp hk
      omega
    by_cases h1 : k = r
    · rw [h1, if_pos (by omega), if_pos rfl, if_neg (by omega),
        show (10 * s + r - r) / 10 + 1 = s + 1 from by omega, add_zero]
    · by_cases h2 : k = r + 10
      · rw [h2, if_pos (by omega), if_neg (by omega), if_pos rfl,
          show (10 * s + r - (r + 10)) / 10 + 1 = s from by omega, zero_add]
      · rw [if_neg h1, if_neg h2, add_zero]
        by_cases h3 : (10 * s + r - k) % 10 = 0
        · rw [lookup_zero k (by omega), zero_mul]
        · rw [if_neg h3, mul_zero]
  rw [sum_congr rfl hterm, sum_add_distrib, sum_ite_eq', sum_ite_eq',
    if_pos (mem_range.mpr (by omega))]
  split_ifs with h
  · rfl
  · have hs : s = 0 := by
      by_contra h0
      exact h (mem_range.mpr (by omega))
    rw [hs, mul_zero]

theorem gf_part (i : ℕ) :
    numeratorAt 4 i = gfCoeff 10 [0, 0, 0, 0, 1, 1, 2, 1, 2, 3, 2, 4, 3, 1, 3, 2, 2, 1, 1, 1] i := by
  obtain ⟨s, r, hr, rfl⟩ := split i
  interval_cases r
  · rw [gf_all s 0 (by norm_num), v0]
    have h1 : [0, 0, 0, 0, 1, 1, 2, 1, 2, 3, 2, 4, 3, 1, 3, 2, 2, 1, 1, 1][0]! = 0 := rfl
    have h2 : [0, 0, 0, 0, 1, 1, 2, 1, 2, 3, 2, 4, 3, 1, 3, 2, 2, 1, 1, 1][0 + 10]! = 2 := rfl
    rw [h1, h2]
    omega
  · rw [gf_all s 1 (by norm_num), v1]
    have h1 : [0, 0, 0, 0, 1, 1, 2, 1, 2, 3, 2, 4, 3, 1, 3, 2, 2, 1, 1, 1][1]! = 0 := rfl
    have h2 : [0, 0, 0, 0, 1, 1, 2, 1, 2, 3, 2, 4, 3, 1, 3, 2, 2, 1, 1, 1][1 + 10]! = 4 := rfl
    rw [h1, h2]
    omega
  · rw [gf_all s 2 (by norm_num), v2]
    have h1 : [0, 0, 0, 0, 1, 1, 2, 1, 2, 3, 2, 4, 3, 1, 3, 2, 2, 1, 1, 1][2]! = 0 := rfl
    have h2 : [0, 0, 0, 0, 1, 1, 2, 1, 2, 3, 2, 4, 3, 1, 3, 2, 2, 1, 1, 1][2 + 10]! = 3 := rfl
    rw [h1, h2]
    omega
  · rw [gf_all s 3 (by norm_num), v3]
    have h1 : [0, 0, 0, 0, 1, 1, 2, 1, 2, 3, 2, 4, 3, 1, 3, 2, 2, 1, 1, 1][3]! = 0 := rfl
    have h2 : [0, 0, 0, 0, 1, 1, 2, 1, 2, 3, 2, 4, 3, 1, 3, 2, 2, 1, 1, 1][3 + 10]! = 1 := rfl
    rw [h1, h2]
    omega
  · rw [gf_all s 4 (by norm_num), v4]
    have h1 : [0, 0, 0, 0, 1, 1, 2, 1, 2, 3, 2, 4, 3, 1, 3, 2, 2, 1, 1, 1][4]! = 1 := rfl
    have h2 : [0, 0, 0, 0, 1, 1, 2, 1, 2, 3, 2, 4, 3, 1, 3, 2, 2, 1, 1, 1][4 + 10]! = 3 := rfl
    rw [h1, h2]
    omega
  · rw [gf_all s 5 (by norm_num), v5]
    have h1 : [0, 0, 0, 0, 1, 1, 2, 1, 2, 3, 2, 4, 3, 1, 3, 2, 2, 1, 1, 1][5]! = 1 := rfl
    have h2 : [0, 0, 0, 0, 1, 1, 2, 1, 2, 3, 2, 4, 3, 1, 3, 2, 2, 1, 1, 1][5 + 10]! = 2 := rfl
    rw [h1, h2]
    omega
  · rw [gf_all s 6 (by norm_num), v6]
    have h1 : [0, 0, 0, 0, 1, 1, 2, 1, 2, 3, 2, 4, 3, 1, 3, 2, 2, 1, 1, 1][6]! = 2 := rfl
    have h2 : [0, 0, 0, 0, 1, 1, 2, 1, 2, 3, 2, 4, 3, 1, 3, 2, 2, 1, 1, 1][6 + 10]! = 2 := rfl
    rw [h1, h2]
    omega
  · rw [gf_all s 7 (by norm_num), v7]
    have h1 : [0, 0, 0, 0, 1, 1, 2, 1, 2, 3, 2, 4, 3, 1, 3, 2, 2, 1, 1, 1][7]! = 1 := rfl
    have h2 : [0, 0, 0, 0, 1, 1, 2, 1, 2, 3, 2, 4, 3, 1, 3, 2, 2, 1, 1, 1][7 + 10]! = 1 := rfl
    rw [h1, h2]
    omega
  · rw [gf_all s 8 (by norm_num), v8]
    have h1 : [0, 0, 0, 0, 1, 1, 2, 1, 2, 3, 2, 4, 3, 1, 3, 2, 2, 1, 1, 1][8]! = 2 := rfl
    have h2 : [0, 0, 0, 0, 1, 1, 2, 1, 2, 3, 2, 4, 3, 1, 3, 2, 2, 1, 1, 1][8 + 10]! = 1 := rfl
    rw [h1, h2]
    omega
  · rw [gf_all s 9 (by norm_num), v9]
    have h1 : [0, 0, 0, 0, 1, 1, 2, 1, 2, 3, 2, 4, 3, 1, 3, 2, 2, 1, 1, 1][9]! = 3 := rfl
    have h2 : [0, 0, 0, 0, 1, 1, 2, 1, 2, 3, 2, 4, 3, 1, 3, 2, 2, 1, 1, 1][9 + 10]! = 1 := rfl
    rw [h1, h2]
    omega

theorem main' :
  (∀ i : ℕ, (numeratorAt 4 (i + 20) : ℤ) =
    2 * (numeratorAt 4 (i + 10) : ℤ) - (numeratorAt 4 i : ℤ)) ∧
  (∀ i : ℕ, numeratorAt 4 i = gfCoeff 10
    [0, 0, 0, 0, 1, 1, 2, 1, 2, 3, 2, 4, 3, 1, 3, 2, 2, 1, 1, 1] i) :=
  ⟨rec_part, gf_part⟩

end OMA.P_oeis_a071283_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a071283_c2.main := OMA.P_oeis_a071283_c2.main'
