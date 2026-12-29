import OMAStatements.S_oeis_a071287_c2

/-!
Proof outline. The insertion rule is evaluated at positions written as q (n+2) + r.
For each order n from 1 to 6 this gives the symbol of the order n stream at the
positions n (n+1) s + c that are needed: a separator or a fraction whose numerator
is linear in s. The order 6 numerators at 21 s + c, c = 0, ..., 20, are
2s, 4s, 6s, 5s, 3s, 1s, 6s + 1, 5s + 1, 4s + 1, 6s + 2, 3s + 1, 5s + 2, 4s + 2, 6s + 3, 2s + 1, 5s + 3, 6s + 4, 3s + 2, 4s + 3, 5s + 4, 6s + 5.
Both parts of the statement follow from these 21 values.
-/

namespace OMA.P_oeis_a071287_c2

open OMA.S_oeis_a071287_c2 Finset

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

theorem p5 (i : ℕ) : peirce 5 i = expandStream 4 (peirce 4) i := rfl

theorem p6 (i : ℕ) : peirce 6 i = expandStream 5 (peirce 5) i := rfl

theorem q2_0 (s : ℕ) : peirce 2 (6 * s + 0) = Symbol.frac (2 * s + 0) 2 := by
  rw [p2, es_frac 1 _ (6 * s + 0) (2 * s + 0) 0 (by ring) (by norm_num) (by norm_num) (by omega)]

theorem q3_0 (s : ℕ) : peirce 3 (12 * s + 0) = Symbol.frac (2 * s + 0) 2 := by
  rw [p3, es_lt 2 _ (12 * s + 0) (3 * s + 0) 0 (by ring) (by norm_num) (by norm_num),
    show (3 * s + 0) * 2 + 0 = 6 * s + 0 from by ring, q2_0]

theorem q4_0 (s : ℕ) : peirce 4 (20 * s + 0) = Symbol.frac (2 * s + 0) 2 := by
  rw [p4, es_lt 3 _ (20 * s + 0) (4 * s + 0) 0 (by ring) (by norm_num) (by norm_num),
    show (4 * s + 0) * 3 + 0 = 12 * s + 0 from by ring, q3_0]

theorem q5_0 (s : ℕ) : peirce 5 (30 * s + 0) = Symbol.frac (2 * s + 0) 2 := by
  rw [p5, es_lt 4 _ (30 * s + 0) (5 * s + 0) 0 (by ring) (by norm_num) (by norm_num),
    show (5 * s + 0) * 4 + 0 = 20 * s + 0 from by ring, q4_0]

theorem q6_0 (s : ℕ) : peirce 6 (42 * s + 0) = Symbol.frac (2 * s + 0) 2 := by
  rw [p6, es_lt 5 _ (42 * s + 0) (6 * s + 0) 0 (by ring) (by norm_num) (by norm_num),
    show (6 * s + 0) * 5 + 0 = 30 * s + 0 from by ring, q5_0]

theorem q4_2 (s : ℕ) : peirce 4 (20 * s + 2) = Symbol.frac (4 * s + 0) 4 := by
  rw [p4, es_frac 3 _ (20 * s + 2) (4 * s + 0) 2 (by ring) (by norm_num) (by norm_num) (by omega)]

theorem q5_2 (s : ℕ) : peirce 5 (30 * s + 2) = Symbol.frac (4 * s + 0) 4 := by
  rw [p5, es_lt 4 _ (30 * s + 2) (5 * s + 0) 2 (by ring) (by norm_num) (by norm_num),
    show (5 * s + 0) * 4 + 2 = 20 * s + 2 from by ring, q4_2]

theorem q6_2 (s : ℕ) : peirce 6 (42 * s + 2) = Symbol.frac (4 * s + 0) 4 := by
  rw [p6, es_lt 5 _ (42 * s + 2) (6 * s + 0) 2 (by ring) (by norm_num) (by norm_num),
    show (6 * s + 0) * 5 + 2 = 30 * s + 2 from by ring, q5_2]

theorem q6_4 (s : ℕ) : peirce 6 (42 * s + 4) = Symbol.frac (6 * s + 0) 6 := by
  rw [p6, es_frac 5 _ (42 * s + 4) (6 * s + 0) 4 (by ring) (by norm_num) (by norm_num) (by omega)]

theorem q5_4 (s : ℕ) : peirce 5 (30 * s + 4) = Symbol.frac (5 * s + 0) 5 := by
  rw [p5, es_frac' 4 _ (30 * s + 4) (5 * s + 0) 4 (by ring) (by norm_num) (by norm_num) (by omega)]

theorem q6_6 (s : ℕ) : peirce 6 (42 * s + 6) = Symbol.frac (5 * s + 0) 5 := by
  rw [p6, es_last 5 _ (42 * s + 6) (6 * s + 0) 6 (by ring) (by norm_num) (by norm_num),
    show ((6 * s + 0) + 1) * 5 - 1 = 30 * s + 4 from by omega, q5_4]

theorem q3_2 (s : ℕ) : peirce 3 (12 * s + 2) = Symbol.frac (3 * s + 0) 3 := by
  rw [p3, es_frac' 2 _ (12 * s + 2) (3 * s + 0) 2 (by ring) (by norm_num) (by norm_num) (by omega)]

theorem q4_4 (s : ℕ) : peirce 4 (20 * s + 4) = Symbol.frac (3 * s + 0) 3 := by
  rw [p4, es_last 3 _ (20 * s + 4) (4 * s + 0) 4 (by ring) (by norm_num) (by norm_num),
    show ((4 * s + 0) + 1) * 3 - 1 = 12 * s + 2 from by omega, q3_2]

theorem q5_6 (s : ℕ) : peirce 5 (30 * s + 6) = Symbol.frac (3 * s + 0) 3 := by
  rw [p5, es_lt 4 _ (30 * s + 6) (5 * s + 1) 0 (by ring) (by norm_num) (by norm_num),
    show (5 * s + 1) * 4 + 0 = 20 * s + 4 from by ring, q4_4]

theorem q6_8 (s : ℕ) : peirce 6 (42 * s + 8) = Symbol.frac (3 * s + 0) 3 := by
  rw [p6, es_lt 5 _ (42 * s + 8) (6 * s + 1) 1 (by ring) (by norm_num) (by norm_num),
    show (6 * s + 1) * 5 + 1 = 30 * s + 6 from by ring, q5_6]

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

theorem q5_8 (s : ℕ) : peirce 5 (30 * s + 8) = Symbol.frac (1 * s + 0) 1 := by
  rw [p5, es_lt 4 _ (30 * s + 8) (5 * s + 1) 2 (by ring) (by norm_num) (by norm_num),
    show (5 * s + 1) * 4 + 2 = 20 * s + 6 from by ring, q4_6]

theorem q6_10 (s : ℕ) : peirce 6 (42 * s + 10) = Symbol.frac (1 * s + 0) 1 := by
  rw [p6, es_lt 5 _ (42 * s + 10) (6 * s + 1) 3 (by ring) (by norm_num) (by norm_num),
    show (6 * s + 1) * 5 + 3 = 30 * s + 8 from by ring, q5_8]

theorem q6_12 (s : ℕ) : peirce 6 (42 * s + 12) = Symbol.frac (6 * s + 1) 6 := by
  rw [p6, es_frac' 5 _ (42 * s + 12) (6 * s + 1) 5 (by ring) (by norm_num) (by norm_num) (by omega)]

theorem q5_10 (s : ℕ) : peirce 5 (30 * s + 10) = Symbol.frac (5 * s + 1) 5 := by
  rw [p5, es_frac' 4 _ (30 * s + 10) (5 * s + 1) 4 (by ring) (by norm_num) (by norm_num) (by omega)]

theorem q6_14 (s : ℕ) : peirce 6 (42 * s + 14) = Symbol.frac (5 * s + 1) 5 := by
  rw [p6, es_lt 5 _ (42 * s + 14) (6 * s + 2) 0 (by ring) (by norm_num) (by norm_num),
    show (6 * s + 2) * 5 + 0 = 30 * s + 10 from by ring, q5_10]

theorem q4_8 (s : ℕ) : peirce 4 (20 * s + 8) = Symbol.frac (4 * s + 1) 4 := by
  rw [p4, es_frac' 3 _ (20 * s + 8) (4 * s + 1) 3 (by ring) (by norm_num) (by norm_num) (by omega)]

theorem q5_12 (s : ℕ) : peirce 5 (30 * s + 12) = Symbol.frac (4 * s + 1) 4 := by
  rw [p5, es_lt 4 _ (30 * s + 12) (5 * s + 2) 0 (by ring) (by norm_num) (by norm_num),
    show (5 * s + 2) * 4 + 0 = 20 * s + 8 from by ring, q4_8]

theorem q6_16 (s : ℕ) : peirce 6 (42 * s + 16) = Symbol.frac (4 * s + 1) 4 := by
  rw [p6, es_lt 5 _ (42 * s + 16) (6 * s + 2) 2 (by ring) (by norm_num) (by norm_num),
    show (6 * s + 2) * 5 + 2 = 30 * s + 12 from by ring, q5_12]

theorem q6_18 (s : ℕ) : peirce 6 (42 * s + 18) = Symbol.frac (6 * s + 2) 6 := by
  rw [p6, es_frac 5 _ (42 * s + 18) (6 * s + 2) 4 (by ring) (by norm_num) (by norm_num) (by omega)]

theorem q3_6 (s : ℕ) : peirce 3 (12 * s + 6) = Symbol.frac (3 * s + 1) 3 := by
  rw [p3, es_frac' 2 _ (12 * s + 6) (3 * s + 1) 2 (by ring) (by norm_num) (by norm_num) (by omega)]

theorem q4_10 (s : ℕ) : peirce 4 (20 * s + 10) = Symbol.frac (3 * s + 1) 3 := by
  rw [p4, es_lt 3 _ (20 * s + 10) (4 * s + 2) 0 (by ring) (by norm_num) (by norm_num),
    show (4 * s + 2) * 3 + 0 = 12 * s + 6 from by ring, q3_6]

theorem q5_14 (s : ℕ) : peirce 5 (30 * s + 14) = Symbol.frac (3 * s + 1) 3 := by
  rw [p5, es_lt 4 _ (30 * s + 14) (5 * s + 2) 2 (by ring) (by norm_num) (by norm_num),
    show (5 * s + 2) * 4 + 2 = 20 * s + 10 from by ring, q4_10]

theorem q6_20 (s : ℕ) : peirce 6 (42 * s + 20) = Symbol.frac (3 * s + 1) 3 := by
  rw [p6, es_last 5 _ (42 * s + 20) (6 * s + 2) 6 (by ring) (by norm_num) (by norm_num),
    show ((6 * s + 2) + 1) * 5 - 1 = 30 * s + 14 from by omega, q5_14]

theorem q5_16 (s : ℕ) : peirce 5 (30 * s + 16) = Symbol.frac (5 * s + 2) 5 := by
  rw [p5, es_frac' 4 _ (30 * s + 16) (5 * s + 2) 4 (by ring) (by norm_num) (by norm_num) (by omega)]

theorem q6_22 (s : ℕ) : peirce 6 (42 * s + 22) = Symbol.frac (5 * s + 2) 5 := by
  rw [p6, es_lt 5 _ (42 * s + 22) (6 * s + 3) 1 (by ring) (by norm_num) (by norm_num),
    show (6 * s + 3) * 5 + 1 = 30 * s + 16 from by ring, q5_16]

theorem q4_12 (s : ℕ) : peirce 4 (20 * s + 12) = Symbol.frac (4 * s + 2) 4 := by
  rw [p4, es_frac 3 _ (20 * s + 12) (4 * s + 2) 2 (by ring) (by norm_num) (by norm_num) (by omega)]

theorem q5_18 (s : ℕ) : peirce 5 (30 * s + 18) = Symbol.frac (4 * s + 2) 4 := by
  rw [p5, es_lt 4 _ (30 * s + 18) (5 * s + 3) 0 (by ring) (by norm_num) (by norm_num),
    show (5 * s + 3) * 4 + 0 = 20 * s + 12 from by ring, q4_12]

theorem q6_24 (s : ℕ) : peirce 6 (42 * s + 24) = Symbol.frac (4 * s + 2) 4 := by
  rw [p6, es_lt 5 _ (42 * s + 24) (6 * s + 3) 3 (by ring) (by norm_num) (by norm_num),
    show (6 * s + 3) * 5 + 3 = 30 * s + 18 from by ring, q5_18]

theorem q6_26 (s : ℕ) : peirce 6 (42 * s + 26) = Symbol.frac (6 * s + 3) 6 := by
  rw [p6, es_frac' 5 _ (42 * s + 26) (6 * s + 3) 5 (by ring) (by norm_num) (by norm_num) (by omega)]

theorem q2_4 (s : ℕ) : peirce 2 (6 * s + 4) = Symbol.frac (2 * s + 1) 2 := by
  rw [p2, es_frac' 1 _ (6 * s + 4) (2 * s + 1) 1 (by ring) (by norm_num) (by norm_num) (by omega)]

theorem q3_8 (s : ℕ) : peirce 3 (12 * s + 8) = Symbol.frac (2 * s + 1) 2 := by
  rw [p3, es_lt 2 _ (12 * s + 8) (3 * s + 2) 0 (by ring) (by norm_num) (by norm_num),
    show (3 * s + 2) * 2 + 0 = 6 * s + 4 from by ring, q2_4]

theorem q4_14 (s : ℕ) : peirce 4 (20 * s + 14) = Symbol.frac (2 * s + 1) 2 := by
  rw [p4, es_last 3 _ (20 * s + 14) (4 * s + 2) 4 (by ring) (by norm_num) (by norm_num),
    show ((4 * s + 2) + 1) * 3 - 1 = 12 * s + 8 from by omega, q3_8]

theorem q5_20 (s : ℕ) : peirce 5 (30 * s + 20) = Symbol.frac (2 * s + 1) 2 := by
  rw [p5, es_lt 4 _ (30 * s + 20) (5 * s + 3) 2 (by ring) (by norm_num) (by norm_num),
    show (5 * s + 3) * 4 + 2 = 20 * s + 14 from by ring, q4_14]

theorem q6_28 (s : ℕ) : peirce 6 (42 * s + 28) = Symbol.frac (2 * s + 1) 2 := by
  rw [p6, es_lt 5 _ (42 * s + 28) (6 * s + 4) 0 (by ring) (by norm_num) (by norm_num),
    show (6 * s + 4) * 5 + 0 = 30 * s + 20 from by ring, q5_20]

theorem q5_22 (s : ℕ) : peirce 5 (30 * s + 22) = Symbol.frac (5 * s + 3) 5 := by
  rw [p5, es_frac' 4 _ (30 * s + 22) (5 * s + 3) 4 (by ring) (by norm_num) (by norm_num) (by omega)]

theorem q6_30 (s : ℕ) : peirce 6 (42 * s + 30) = Symbol.frac (5 * s + 3) 5 := by
  rw [p6, es_lt 5 _ (42 * s + 30) (6 * s + 4) 2 (by ring) (by norm_num) (by norm_num),
    show (6 * s + 4) * 5 + 2 = 30 * s + 22 from by ring, q5_22]

theorem q6_32 (s : ℕ) : peirce 6 (42 * s + 32) = Symbol.frac (6 * s + 4) 6 := by
  rw [p6, es_frac 5 _ (42 * s + 32) (6 * s + 4) 4 (by ring) (by norm_num) (by norm_num) (by omega)]

theorem q3_10 (s : ℕ) : peirce 3 (12 * s + 10) = Symbol.frac (3 * s + 2) 3 := by
  rw [p3, es_frac' 2 _ (12 * s + 10) (3 * s + 2) 2 (by ring) (by norm_num) (by norm_num) (by omega)]

theorem q4_16 (s : ℕ) : peirce 4 (20 * s + 16) = Symbol.frac (3 * s + 2) 3 := by
  rw [p4, es_lt 3 _ (20 * s + 16) (4 * s + 3) 1 (by ring) (by norm_num) (by norm_num),
    show (4 * s + 3) * 3 + 1 = 12 * s + 10 from by ring, q3_10]

theorem q5_24 (s : ℕ) : peirce 5 (30 * s + 24) = Symbol.frac (3 * s + 2) 3 := by
  rw [p5, es_lt 4 _ (30 * s + 24) (5 * s + 4) 0 (by ring) (by norm_num) (by norm_num),
    show (5 * s + 4) * 4 + 0 = 20 * s + 16 from by ring, q4_16]

theorem q6_34 (s : ℕ) : peirce 6 (42 * s + 34) = Symbol.frac (3 * s + 2) 3 := by
  rw [p6, es_last 5 _ (42 * s + 34) (6 * s + 4) 6 (by ring) (by norm_num) (by norm_num),
    show ((6 * s + 4) + 1) * 5 - 1 = 30 * s + 24 from by omega, q5_24]

theorem q4_18 (s : ℕ) : peirce 4 (20 * s + 18) = Symbol.frac (4 * s + 3) 4 := by
  rw [p4, es_frac' 3 _ (20 * s + 18) (4 * s + 3) 3 (by ring) (by norm_num) (by norm_num) (by omega)]

theorem q5_26 (s : ℕ) : peirce 5 (30 * s + 26) = Symbol.frac (4 * s + 3) 4 := by
  rw [p5, es_lt 4 _ (30 * s + 26) (5 * s + 4) 2 (by ring) (by norm_num) (by norm_num),
    show (5 * s + 4) * 4 + 2 = 20 * s + 18 from by ring, q4_18]

theorem q6_36 (s : ℕ) : peirce 6 (42 * s + 36) = Symbol.frac (4 * s + 3) 4 := by
  rw [p6, es_lt 5 _ (42 * s + 36) (6 * s + 5) 1 (by ring) (by norm_num) (by norm_num),
    show (6 * s + 5) * 5 + 1 = 30 * s + 26 from by ring, q5_26]

theorem q5_28 (s : ℕ) : peirce 5 (30 * s + 28) = Symbol.frac (5 * s + 4) 5 := by
  rw [p5, es_frac' 4 _ (30 * s + 28) (5 * s + 4) 4 (by ring) (by norm_num) (by norm_num) (by omega)]

theorem q6_38 (s : ℕ) : peirce 6 (42 * s + 38) = Symbol.frac (5 * s + 4) 5 := by
  rw [p6, es_lt 5 _ (42 * s + 38) (6 * s + 5) 3 (by ring) (by norm_num) (by norm_num),
    show (6 * s + 5) * 5 + 3 = 30 * s + 28 from by ring, q5_28]

theorem q6_40 (s : ℕ) : peirce 6 (42 * s + 40) = Symbol.frac (6 * s + 5) 6 := by
  rw [p6, es_frac' 5 _ (42 * s + 40) (6 * s + 5) 5 (by ring) (by norm_num) (by norm_num) (by omega)]

theorem v0 (s : ℕ) : numeratorAt 6 (21 * s + 0) = 2 * s + 0 := by
  unfold numeratorAt
  rw [show 2 * (21 * s + 0) = 42 * s + 0 from by ring, q6_0]

theorem v1 (s : ℕ) : numeratorAt 6 (21 * s + 1) = 4 * s + 0 := by
  unfold numeratorAt
  rw [show 2 * (21 * s + 1) = 42 * s + 2 from by ring, q6_2]

theorem v2 (s : ℕ) : numeratorAt 6 (21 * s + 2) = 6 * s + 0 := by
  unfold numeratorAt
  rw [show 2 * (21 * s + 2) = 42 * s + 4 from by ring, q6_4]

theorem v3 (s : ℕ) : numeratorAt 6 (21 * s + 3) = 5 * s + 0 := by
  unfold numeratorAt
  rw [show 2 * (21 * s + 3) = 42 * s + 6 from by ring, q6_6]

theorem v4 (s : ℕ) : numeratorAt 6 (21 * s + 4) = 3 * s + 0 := by
  unfold numeratorAt
  rw [show 2 * (21 * s + 4) = 42 * s + 8 from by ring, q6_8]

theorem v5 (s : ℕ) : numeratorAt 6 (21 * s + 5) = 1 * s + 0 := by
  unfold numeratorAt
  rw [show 2 * (21 * s + 5) = 42 * s + 10 from by ring, q6_10]

theorem v6 (s : ℕ) : numeratorAt 6 (21 * s + 6) = 6 * s + 1 := by
  unfold numeratorAt
  rw [show 2 * (21 * s + 6) = 42 * s + 12 from by ring, q6_12]

theorem v7 (s : ℕ) : numeratorAt 6 (21 * s + 7) = 5 * s + 1 := by
  unfold numeratorAt
  rw [show 2 * (21 * s + 7) = 42 * s + 14 from by ring, q6_14]

theorem v8 (s : ℕ) : numeratorAt 6 (21 * s + 8) = 4 * s + 1 := by
  unfold numeratorAt
  rw [show 2 * (21 * s + 8) = 42 * s + 16 from by ring, q6_16]

theorem v9 (s : ℕ) : numeratorAt 6 (21 * s + 9) = 6 * s + 2 := by
  unfold numeratorAt
  rw [show 2 * (21 * s + 9) = 42 * s + 18 from by ring, q6_18]

theorem v10 (s : ℕ) : numeratorAt 6 (21 * s + 10) = 3 * s + 1 := by
  unfold numeratorAt
  rw [show 2 * (21 * s + 10) = 42 * s + 20 from by ring, q6_20]

theorem v11 (s : ℕ) : numeratorAt 6 (21 * s + 11) = 5 * s + 2 := by
  unfold numeratorAt
  rw [show 2 * (21 * s + 11) = 42 * s + 22 from by ring, q6_22]

theorem v12 (s : ℕ) : numeratorAt 6 (21 * s + 12) = 4 * s + 2 := by
  unfold numeratorAt
  rw [show 2 * (21 * s + 12) = 42 * s + 24 from by ring, q6_24]

theorem v13 (s : ℕ) : numeratorAt 6 (21 * s + 13) = 6 * s + 3 := by
  unfold numeratorAt
  rw [show 2 * (21 * s + 13) = 42 * s + 26 from by ring, q6_26]

theorem v14 (s : ℕ) : numeratorAt 6 (21 * s + 14) = 2 * s + 1 := by
  unfold numeratorAt
  rw [show 2 * (21 * s + 14) = 42 * s + 28 from by ring, q6_28]

theorem v15 (s : ℕ) : numeratorAt 6 (21 * s + 15) = 5 * s + 3 := by
  unfold numeratorAt
  rw [show 2 * (21 * s + 15) = 42 * s + 30 from by ring, q6_30]

theorem v16 (s : ℕ) : numeratorAt 6 (21 * s + 16) = 6 * s + 4 := by
  unfold numeratorAt
  rw [show 2 * (21 * s + 16) = 42 * s + 32 from by ring, q6_32]

theorem v17 (s : ℕ) : numeratorAt 6 (21 * s + 17) = 3 * s + 2 := by
  unfold numeratorAt
  rw [show 2 * (21 * s + 17) = 42 * s + 34 from by ring, q6_34]

theorem v18 (s : ℕ) : numeratorAt 6 (21 * s + 18) = 4 * s + 3 := by
  unfold numeratorAt
  rw [show 2 * (21 * s + 18) = 42 * s + 36 from by ring, q6_36]

theorem v19 (s : ℕ) : numeratorAt 6 (21 * s + 19) = 5 * s + 4 := by
  unfold numeratorAt
  rw [show 2 * (21 * s + 19) = 42 * s + 38 from by ring, q6_38]

theorem v20 (s : ℕ) : numeratorAt 6 (21 * s + 20) = 6 * s + 5 := by
  unfold numeratorAt
  rw [show 2 * (21 * s + 20) = 42 * s + 40 from by ring, q6_40]

theorem split (i : ℕ) : ∃ s r, r < 21 ∧ i = 21 * s + r :=
  ⟨i / 21, i % 21, Nat.mod_lt _ (by norm_num), by omega⟩

theorem rec_part (i : ℕ) : (numeratorAt 6 (i + 42) : ℤ) =
    2 * (numeratorAt 6 (i + 21) : ℤ) - (numeratorAt 6 i : ℤ) := by
  obtain ⟨s, r, hr, rfl⟩ := split i
  interval_cases r
  · rw [show 21 * s + 0 + 42 = 21 * (s + 2) + 0 from by ring,
      show 21 * s + 0 + 21 = 21 * (s + 1) + 0 from by ring, v0, v0, v0]
    push_cast; ring
  · rw [show 21 * s + 1 + 42 = 21 * (s + 2) + 1 from by ring,
      show 21 * s + 1 + 21 = 21 * (s + 1) + 1 from by ring, v1, v1, v1]
    push_cast; ring
  · rw [show 21 * s + 2 + 42 = 21 * (s + 2) + 2 from by ring,
      show 21 * s + 2 + 21 = 21 * (s + 1) + 2 from by ring, v2, v2, v2]
    push_cast; ring
  · rw [show 21 * s + 3 + 42 = 21 * (s + 2) + 3 from by ring,
      show 21 * s + 3 + 21 = 21 * (s + 1) + 3 from by ring, v3, v3, v3]
    push_cast; ring
  · rw [show 21 * s + 4 + 42 = 21 * (s + 2) + 4 from by ring,
      show 21 * s + 4 + 21 = 21 * (s + 1) + 4 from by ring, v4, v4, v4]
    push_cast; ring
  · rw [show 21 * s + 5 + 42 = 21 * (s + 2) + 5 from by ring,
      show 21 * s + 5 + 21 = 21 * (s + 1) + 5 from by ring, v5, v5, v5]
    push_cast; ring
  · rw [show 21 * s + 6 + 42 = 21 * (s + 2) + 6 from by ring,
      show 21 * s + 6 + 21 = 21 * (s + 1) + 6 from by ring, v6, v6, v6]
    push_cast; ring
  · rw [show 21 * s + 7 + 42 = 21 * (s + 2) + 7 from by ring,
      show 21 * s + 7 + 21 = 21 * (s + 1) + 7 from by ring, v7, v7, v7]
    push_cast; ring
  · rw [show 21 * s + 8 + 42 = 21 * (s + 2) + 8 from by ring,
      show 21 * s + 8 + 21 = 21 * (s + 1) + 8 from by ring, v8, v8, v8]
    push_cast; ring
  · rw [show 21 * s + 9 + 42 = 21 * (s + 2) + 9 from by ring,
      show 21 * s + 9 + 21 = 21 * (s + 1) + 9 from by ring, v9, v9, v9]
    push_cast; ring
  · rw [show 21 * s + 10 + 42 = 21 * (s + 2) + 10 from by ring,
      show 21 * s + 10 + 21 = 21 * (s + 1) + 10 from by ring, v10, v10, v10]
    push_cast; ring
  · rw [show 21 * s + 11 + 42 = 21 * (s + 2) + 11 from by ring,
      show 21 * s + 11 + 21 = 21 * (s + 1) + 11 from by ring, v11, v11, v11]
    push_cast; ring
  · rw [show 21 * s + 12 + 42 = 21 * (s + 2) + 12 from by ring,
      show 21 * s + 12 + 21 = 21 * (s + 1) + 12 from by ring, v12, v12, v12]
    push_cast; ring
  · rw [show 21 * s + 13 + 42 = 21 * (s + 2) + 13 from by ring,
      show 21 * s + 13 + 21 = 21 * (s + 1) + 13 from by ring, v13, v13, v13]
    push_cast; ring
  · rw [show 21 * s + 14 + 42 = 21 * (s + 2) + 14 from by ring,
      show 21 * s + 14 + 21 = 21 * (s + 1) + 14 from by ring, v14, v14, v14]
    push_cast; ring
  · rw [show 21 * s + 15 + 42 = 21 * (s + 2) + 15 from by ring,
      show 21 * s + 15 + 21 = 21 * (s + 1) + 15 from by ring, v15, v15, v15]
    push_cast; ring
  · rw [show 21 * s + 16 + 42 = 21 * (s + 2) + 16 from by ring,
      show 21 * s + 16 + 21 = 21 * (s + 1) + 16 from by ring, v16, v16, v16]
    push_cast; ring
  · rw [show 21 * s + 17 + 42 = 21 * (s + 2) + 17 from by ring,
      show 21 * s + 17 + 21 = 21 * (s + 1) + 17 from by ring, v17, v17, v17]
    push_cast; ring
  · rw [show 21 * s + 18 + 42 = 21 * (s + 2) + 18 from by ring,
      show 21 * s + 18 + 21 = 21 * (s + 1) + 18 from by ring, v18, v18, v18]
    push_cast; ring
  · rw [show 21 * s + 19 + 42 = 21 * (s + 2) + 19 from by ring,
      show 21 * s + 19 + 21 = 21 * (s + 1) + 19 from by ring, v19, v19, v19]
    push_cast; ring
  · rw [show 21 * s + 20 + 42 = 21 * (s + 2) + 20 from by ring,
      show 21 * s + 20 + 21 = 21 * (s + 1) + 20 from by ring, v20, v20, v20]
    push_cast; ring

theorem lookup_zero (k : ℕ) (hk : 42 ≤ k) : [0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 1, 2, 2, 3, 1, 3, 4, 2, 3, 4, 5, 2, 4, 6, 5, 3, 1, 5, 4, 3, 4, 2, 3, 2, 3, 1, 2, 2, 1, 1, 1, 1][k]! = 0 := by
  rw [getElem!_neg]
  · rfl
  · simp; omega

/-- The series coefficient at 21 s + r has two terms: k = r and k = r + 21. -/
theorem gf_all (s r : ℕ) (hr : r < 21) :
    gfCoeff 21 [0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 1, 2, 2, 3, 1, 3, 4, 2, 3, 4, 5, 2, 4, 6, 5, 3, 1, 5, 4, 3, 4, 2, 3, 2, 3, 1, 2, 2, 1, 1, 1, 1] (21 * s + r)
      = [0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 1, 2, 2, 3, 1, 3, 4, 2, 3, 4, 5, 2, 4, 6, 5, 3, 1, 5, 4, 3, 4, 2, 3, 2, 3, 1, 2, 2, 1, 1, 1, 1][r]! * (s + 1) + [0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 1, 2, 2, 3, 1, 3, 4, 2, 3, 4, 5, 2, 4, 6, 5, 3, 1, 5, 4, 3, 4, 2, 3, 2, 3, 1, 2, 2, 1, 1, 1, 1][r + 21]! * s := by
  unfold gfCoeff
  have hterm : ∀ k ∈ range (21 * s + r + 1),
      [0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 1, 2, 2, 3, 1, 3, 4, 2, 3, 4, 5, 2, 4, 6, 5, 3, 1, 5, 4, 3, 4, 2, 3, 2, 3, 1, 2, 2, 1, 1, 1, 1][k]! *
        (if (21 * s + r - k) % 21 = 0 then (21 * s + r - k) / 21 + 1 else 0)
      = (if k = r then [0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 1, 2, 2, 3, 1, 3, 4, 2, 3, 4, 5, 2, 4, 6, 5, 3, 1, 5, 4, 3, 4, 2, 3, 2, 3, 1, 2, 2, 1, 1, 1, 1][r]! * (s + 1) else 0)
        + (if k = r + 21 then [0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 1, 2, 2, 3, 1, 3, 4, 2, 3, 4, 5, 2, 4, 6, 5, 3, 1, 5, 4, 3, 4, 2, 3, 2, 3, 1, 2, 2, 1, 1, 1, 1][r + 21]! * s else 0) := by
    intro k hk
    have hk' : k ≤ 21 * s + r := by
      have := mem_range.mp hk
      omega
    by_cases h1 : k = r
    · rw [h1, if_pos (by omega), if_pos rfl, if_neg (by omega),
        show (21 * s + r - r) / 21 + 1 = s + 1 from by omega, add_zero]
    · by_cases h2 : k = r + 21
      · rw [h2, if_pos (by omega), if_neg (by omega), if_pos rfl,
          show (21 * s + r - (r + 21)) / 21 + 1 = s from by omega, zero_add]
      · rw [if_neg h1, if_neg h2, add_zero]
        by_cases h3 : (21 * s + r - k) % 21 = 0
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
    numeratorAt 6 i = gfCoeff 21 [0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 1, 2, 2, 3, 1, 3, 4, 2, 3, 4, 5, 2, 4, 6, 5, 3, 1, 5, 4, 3, 4, 2, 3, 2, 3, 1, 2, 2, 1, 1, 1, 1] i := by
  obtain ⟨s, r, hr, rfl⟩ := split i
  interval_cases r
  · rw [gf_all s 0 (by norm_num), v0]
    have h1 : [0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 1, 2, 2, 3, 1, 3, 4, 2, 3, 4, 5, 2, 4, 6, 5, 3, 1, 5, 4, 3, 4, 2, 3, 2, 3, 1, 2, 2, 1, 1, 1, 1][0]! = 0 := rfl
    have h2 : [0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 1, 2, 2, 3, 1, 3, 4, 2, 3, 4, 5, 2, 4, 6, 5, 3, 1, 5, 4, 3, 4, 2, 3, 2, 3, 1, 2, 2, 1, 1, 1, 1][0 + 21]! = 2 := rfl
    rw [h1, h2]
    omega
  · rw [gf_all s 1 (by norm_num), v1]
    have h1 : [0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 1, 2, 2, 3, 1, 3, 4, 2, 3, 4, 5, 2, 4, 6, 5, 3, 1, 5, 4, 3, 4, 2, 3, 2, 3, 1, 2, 2, 1, 1, 1, 1][1]! = 0 := rfl
    have h2 : [0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 1, 2, 2, 3, 1, 3, 4, 2, 3, 4, 5, 2, 4, 6, 5, 3, 1, 5, 4, 3, 4, 2, 3, 2, 3, 1, 2, 2, 1, 1, 1, 1][1 + 21]! = 4 := rfl
    rw [h1, h2]
    omega
  · rw [gf_all s 2 (by norm_num), v2]
    have h1 : [0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 1, 2, 2, 3, 1, 3, 4, 2, 3, 4, 5, 2, 4, 6, 5, 3, 1, 5, 4, 3, 4, 2, 3, 2, 3, 1, 2, 2, 1, 1, 1, 1][2]! = 0 := rfl
    have h2 : [0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 1, 2, 2, 3, 1, 3, 4, 2, 3, 4, 5, 2, 4, 6, 5, 3, 1, 5, 4, 3, 4, 2, 3, 2, 3, 1, 2, 2, 1, 1, 1, 1][2 + 21]! = 6 := rfl
    rw [h1, h2]
    omega
  · rw [gf_all s 3 (by norm_num), v3]
    have h1 : [0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 1, 2, 2, 3, 1, 3, 4, 2, 3, 4, 5, 2, 4, 6, 5, 3, 1, 5, 4, 3, 4, 2, 3, 2, 3, 1, 2, 2, 1, 1, 1, 1][3]! = 0 := rfl
    have h2 : [0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 1, 2, 2, 3, 1, 3, 4, 2, 3, 4, 5, 2, 4, 6, 5, 3, 1, 5, 4, 3, 4, 2, 3, 2, 3, 1, 2, 2, 1, 1, 1, 1][3 + 21]! = 5 := rfl
    rw [h1, h2]
    omega
  · rw [gf_all s 4 (by norm_num), v4]
    have h1 : [0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 1, 2, 2, 3, 1, 3, 4, 2, 3, 4, 5, 2, 4, 6, 5, 3, 1, 5, 4, 3, 4, 2, 3, 2, 3, 1, 2, 2, 1, 1, 1, 1][4]! = 0 := rfl
    have h2 : [0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 1, 2, 2, 3, 1, 3, 4, 2, 3, 4, 5, 2, 4, 6, 5, 3, 1, 5, 4, 3, 4, 2, 3, 2, 3, 1, 2, 2, 1, 1, 1, 1][4 + 21]! = 3 := rfl
    rw [h1, h2]
    omega
  · rw [gf_all s 5 (by norm_num), v5]
    have h1 : [0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 1, 2, 2, 3, 1, 3, 4, 2, 3, 4, 5, 2, 4, 6, 5, 3, 1, 5, 4, 3, 4, 2, 3, 2, 3, 1, 2, 2, 1, 1, 1, 1][5]! = 0 := rfl
    have h2 : [0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 1, 2, 2, 3, 1, 3, 4, 2, 3, 4, 5, 2, 4, 6, 5, 3, 1, 5, 4, 3, 4, 2, 3, 2, 3, 1, 2, 2, 1, 1, 1, 1][5 + 21]! = 1 := rfl
    rw [h1, h2]
    omega
  · rw [gf_all s 6 (by norm_num), v6]
    have h1 : [0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 1, 2, 2, 3, 1, 3, 4, 2, 3, 4, 5, 2, 4, 6, 5, 3, 1, 5, 4, 3, 4, 2, 3, 2, 3, 1, 2, 2, 1, 1, 1, 1][6]! = 1 := rfl
    have h2 : [0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 1, 2, 2, 3, 1, 3, 4, 2, 3, 4, 5, 2, 4, 6, 5, 3, 1, 5, 4, 3, 4, 2, 3, 2, 3, 1, 2, 2, 1, 1, 1, 1][6 + 21]! = 5 := rfl
    rw [h1, h2]
    omega
  · rw [gf_all s 7 (by norm_num), v7]
    have h1 : [0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 1, 2, 2, 3, 1, 3, 4, 2, 3, 4, 5, 2, 4, 6, 5, 3, 1, 5, 4, 3, 4, 2, 3, 2, 3, 1, 2, 2, 1, 1, 1, 1][7]! = 1 := rfl
    have h2 : [0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 1, 2, 2, 3, 1, 3, 4, 2, 3, 4, 5, 2, 4, 6, 5, 3, 1, 5, 4, 3, 4, 2, 3, 2, 3, 1, 2, 2, 1, 1, 1, 1][7 + 21]! = 4 := rfl
    rw [h1, h2]
    omega
  · rw [gf_all s 8 (by norm_num), v8]
    have h1 : [0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 1, 2, 2, 3, 1, 3, 4, 2, 3, 4, 5, 2, 4, 6, 5, 3, 1, 5, 4, 3, 4, 2, 3, 2, 3, 1, 2, 2, 1, 1, 1, 1][8]! = 1 := rfl
    have h2 : [0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 1, 2, 2, 3, 1, 3, 4, 2, 3, 4, 5, 2, 4, 6, 5, 3, 1, 5, 4, 3, 4, 2, 3, 2, 3, 1, 2, 2, 1, 1, 1, 1][8 + 21]! = 3 := rfl
    rw [h1, h2]
    omega
  · rw [gf_all s 9 (by norm_num), v9]
    have h1 : [0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 1, 2, 2, 3, 1, 3, 4, 2, 3, 4, 5, 2, 4, 6, 5, 3, 1, 5, 4, 3, 4, 2, 3, 2, 3, 1, 2, 2, 1, 1, 1, 1][9]! = 2 := rfl
    have h2 : [0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 1, 2, 2, 3, 1, 3, 4, 2, 3, 4, 5, 2, 4, 6, 5, 3, 1, 5, 4, 3, 4, 2, 3, 2, 3, 1, 2, 2, 1, 1, 1, 1][9 + 21]! = 4 := rfl
    rw [h1, h2]
    omega
  · rw [gf_all s 10 (by norm_num), v10]
    have h1 : [0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 1, 2, 2, 3, 1, 3, 4, 2, 3, 4, 5, 2, 4, 6, 5, 3, 1, 5, 4, 3, 4, 2, 3, 2, 3, 1, 2, 2, 1, 1, 1, 1][10]! = 1 := rfl
    have h2 : [0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 1, 2, 2, 3, 1, 3, 4, 2, 3, 4, 5, 2, 4, 6, 5, 3, 1, 5, 4, 3, 4, 2, 3, 2, 3, 1, 2, 2, 1, 1, 1, 1][10 + 21]! = 2 := rfl
    rw [h1, h2]
    omega
  · rw [gf_all s 11 (by norm_num), v11]
    have h1 : [0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 1, 2, 2, 3, 1, 3, 4, 2, 3, 4, 5, 2, 4, 6, 5, 3, 1, 5, 4, 3, 4, 2, 3, 2, 3, 1, 2, 2, 1, 1, 1, 1][11]! = 2 := rfl
    have h2 : [0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 1, 2, 2, 3, 1, 3, 4, 2, 3, 4, 5, 2, 4, 6, 5, 3, 1, 5, 4, 3, 4, 2, 3, 2, 3, 1, 2, 2, 1, 1, 1, 1][11 + 21]! = 3 := rfl
    rw [h1, h2]
    omega
  · rw [gf_all s 12 (by norm_num), v12]
    have h1 : [0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 1, 2, 2, 3, 1, 3, 4, 2, 3, 4, 5, 2, 4, 6, 5, 3, 1, 5, 4, 3, 4, 2, 3, 2, 3, 1, 2, 2, 1, 1, 1, 1][12]! = 2 := rfl
    have h2 : [0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 1, 2, 2, 3, 1, 3, 4, 2, 3, 4, 5, 2, 4, 6, 5, 3, 1, 5, 4, 3, 4, 2, 3, 2, 3, 1, 2, 2, 1, 1, 1, 1][12 + 21]! = 2 := rfl
    rw [h1, h2]
    omega
  · rw [gf_all s 13 (by norm_num), v13]
    have h1 : [0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 1, 2, 2, 3, 1, 3, 4, 2, 3, 4, 5, 2, 4, 6, 5, 3, 1, 5, 4, 3, 4, 2, 3, 2, 3, 1, 2, 2, 1, 1, 1, 1][13]! = 3 := rfl
    have h2 : [0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 1, 2, 2, 3, 1, 3, 4, 2, 3, 4, 5, 2, 4, 6, 5, 3, 1, 5, 4, 3, 4, 2, 3, 2, 3, 1, 2, 2, 1, 1, 1, 1][13 + 21]! = 3 := rfl
    rw [h1, h2]
    omega
  · rw [gf_all s 14 (by norm_num), v14]
    have h1 : [0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 1, 2, 2, 3, 1, 3, 4, 2, 3, 4, 5, 2, 4, 6, 5, 3, 1, 5, 4, 3, 4, 2, 3, 2, 3, 1, 2, 2, 1, 1, 1, 1][14]! = 1 := rfl
    have h2 : [0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 1, 2, 2, 3, 1, 3, 4, 2, 3, 4, 5, 2, 4, 6, 5, 3, 1, 5, 4, 3, 4, 2, 3, 2, 3, 1, 2, 2, 1, 1, 1, 1][14 + 21]! = 1 := rfl
    rw [h1, h2]
    omega
  · rw [gf_all s 15 (by norm_num), v15]
    have h1 : [0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 1, 2, 2, 3, 1, 3, 4, 2, 3, 4, 5, 2, 4, 6, 5, 3, 1, 5, 4, 3, 4, 2, 3, 2, 3, 1, 2, 2, 1, 1, 1, 1][15]! = 3 := rfl
    have h2 : [0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 1, 2, 2, 3, 1, 3, 4, 2, 3, 4, 5, 2, 4, 6, 5, 3, 1, 5, 4, 3, 4, 2, 3, 2, 3, 1, 2, 2, 1, 1, 1, 1][15 + 21]! = 2 := rfl
    rw [h1, h2]
    omega
  · rw [gf_all s 16 (by norm_num), v16]
    have h1 : [0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 1, 2, 2, 3, 1, 3, 4, 2, 3, 4, 5, 2, 4, 6, 5, 3, 1, 5, 4, 3, 4, 2, 3, 2, 3, 1, 2, 2, 1, 1, 1, 1][16]! = 4 := rfl
    have h2 : [0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 1, 2, 2, 3, 1, 3, 4, 2, 3, 4, 5, 2, 4, 6, 5, 3, 1, 5, 4, 3, 4, 2, 3, 2, 3, 1, 2, 2, 1, 1, 1, 1][16 + 21]! = 2 := rfl
    rw [h1, h2]
    omega
  · rw [gf_all s 17 (by norm_num), v17]
    have h1 : [0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 1, 2, 2, 3, 1, 3, 4, 2, 3, 4, 5, 2, 4, 6, 5, 3, 1, 5, 4, 3, 4, 2, 3, 2, 3, 1, 2, 2, 1, 1, 1, 1][17]! = 2 := rfl
    have h2 : [0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 1, 2, 2, 3, 1, 3, 4, 2, 3, 4, 5, 2, 4, 6, 5, 3, 1, 5, 4, 3, 4, 2, 3, 2, 3, 1, 2, 2, 1, 1, 1, 1][17 + 21]! = 1 := rfl
    rw [h1, h2]
    omega
  · rw [gf_all s 18 (by norm_num), v18]
    have h1 : [0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 1, 2, 2, 3, 1, 3, 4, 2, 3, 4, 5, 2, 4, 6, 5, 3, 1, 5, 4, 3, 4, 2, 3, 2, 3, 1, 2, 2, 1, 1, 1, 1][18]! = 3 := rfl
    have h2 : [0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 1, 2, 2, 3, 1, 3, 4, 2, 3, 4, 5, 2, 4, 6, 5, 3, 1, 5, 4, 3, 4, 2, 3, 2, 3, 1, 2, 2, 1, 1, 1, 1][18 + 21]! = 1 := rfl
    rw [h1, h2]
    omega
  · rw [gf_all s 19 (by norm_num), v19]
    have h1 : [0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 1, 2, 2, 3, 1, 3, 4, 2, 3, 4, 5, 2, 4, 6, 5, 3, 1, 5, 4, 3, 4, 2, 3, 2, 3, 1, 2, 2, 1, 1, 1, 1][19]! = 4 := rfl
    have h2 : [0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 1, 2, 2, 3, 1, 3, 4, 2, 3, 4, 5, 2, 4, 6, 5, 3, 1, 5, 4, 3, 4, 2, 3, 2, 3, 1, 2, 2, 1, 1, 1, 1][19 + 21]! = 1 := rfl
    rw [h1, h2]
    omega
  · rw [gf_all s 20 (by norm_num), v20]
    have h1 : [0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 1, 2, 2, 3, 1, 3, 4, 2, 3, 4, 5, 2, 4, 6, 5, 3, 1, 5, 4, 3, 4, 2, 3, 2, 3, 1, 2, 2, 1, 1, 1, 1][20]! = 5 := rfl
    have h2 : [0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 1, 2, 2, 3, 1, 3, 4, 2, 3, 4, 5, 2, 4, 6, 5, 3, 1, 5, 4, 3, 4, 2, 3, 2, 3, 1, 2, 2, 1, 1, 1, 1][20 + 21]! = 1 := rfl
    rw [h1, h2]
    omega

theorem main' :
  (∀ i : ℕ, (numeratorAt 6 (i + 42) : ℤ) =
    2 * (numeratorAt 6 (i + 21) : ℤ) - (numeratorAt 6 i : ℤ)) ∧
  (∀ i : ℕ, numeratorAt 6 i = gfCoeff 21
    [0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 1, 2, 2, 3, 1, 3, 4, 2, 3, 4, 5, 2, 4, 6, 5, 3, 1, 5, 4, 3, 4, 2, 3, 2, 3, 1, 2, 2, 1, 1, 1, 1] i) :=
  ⟨rec_part, gf_part⟩

end OMA.P_oeis_a071287_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a071287_c2.main := OMA.P_oeis_a071287_c2.main'
