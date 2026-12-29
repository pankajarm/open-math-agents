import OMAStatements.S_oeis_a071281_c2

/-!
Proof outline. The insertion rule is evaluated at positions written as q (n+2) + r.
This gives the order 2 stream at the even positions 6s, 6s+2, 6s+4, and then
the order 3 numerators at 6s, ..., 6s+5: they are 2s, 3s, s, 3s+1, 2s+1, 3s+2.
Both parts of the statement follow from these six values.
-/

namespace OMA.P_oeis_a071281_c2

open OMA.S_oeis_a071281_c2 Finset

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

theorem es_frac' (n : ℕ) (old : ℕ → Symbol) (i q r : ℕ) (hq : i = q * (n + 2) + r)
    (hr : r < n + 2) (h : r = n) (hj : ((q + 1) * n) % 2 = 0) :
    expandStream n old i = Symbol.frac q (n + 1) := by
  rw [es n old i q r hq hr, if_neg (by omega), if_neg (by omega), if_pos h, if_neg (by omega)]

theorem es_last (n : ℕ) (old : ℕ → Symbol) (i q r : ℕ) (hq : i = q * (n + 2) + r)
    (hr : r < n + 2) (h : r = n + 1) : expandStream n old i = old ((q + 1) * n - 1) := by
  rw [es n old i q r hq hr, if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem p1_even (k : ℕ) : peirce 1 (2 * k) = Symbol.frac k 1 := by
  simp [OMA.S_oeis_a071281_c2.peirce]

theorem p2 (i : ℕ) : peirce 2 i = expandStream 1 (peirce 1) i := rfl

theorem p3 (i : ℕ) : peirce 3 i = expandStream 2 (peirce 2) i := rfl

theorem p2_0 (s : ℕ) : peirce 2 (6 * s) = Symbol.frac (2 * s) 2 := by
  rw [p2, es_frac 1 _ (6 * s) (2 * s) 0 (by ring) (by norm_num) (by norm_num) (by omega)]

theorem p2_2 (s : ℕ) : peirce 2 (6 * s + 2) = Symbol.frac s 1 := by
  rw [p2, es_last 1 _ (6 * s + 2) (2 * s) 2 (by ring) (by norm_num) (by norm_num),
    show (2 * s + 1) * 1 - 1 = 2 * s from by omega, p1_even]

theorem p2_4 (s : ℕ) : peirce 2 (6 * s + 4) = Symbol.frac (2 * s + 1) 2 := by
  rw [p2, es_frac' 1 _ (6 * s + 4) (2 * s + 1) 1 (by ring) (by norm_num) (by norm_num)
    (by omega)]

theorem v0 (s : ℕ) : numeratorAt 3 (6 * s) = 2 * s := by
  unfold numeratorAt
  rw [p3, es_lt 2 _ (2 * (6 * s)) (3 * s) 0 (by ring) (by norm_num) (by norm_num),
    show 3 * s * 2 + 0 = 6 * s from by ring, p2_0]

theorem v1 (s : ℕ) : numeratorAt 3 (6 * s + 1) = 3 * s := by
  unfold numeratorAt
  rw [p3, es_frac' 2 _ (2 * (6 * s + 1)) (3 * s) 2 (by ring) (by norm_num) (by norm_num)
    (by omega)]

theorem v2 (s : ℕ) : numeratorAt 3 (6 * s + 2) = s := by
  unfold numeratorAt
  rw [p3, es_lt 2 _ (2 * (6 * s + 2)) (3 * s + 1) 0 (by ring) (by norm_num) (by norm_num),
    show (3 * s + 1) * 2 + 0 = 6 * s + 2 from by ring, p2_2]

theorem v3 (s : ℕ) : numeratorAt 3 (6 * s + 3) = 3 * s + 1 := by
  unfold numeratorAt
  rw [p3, es_frac' 2 _ (2 * (6 * s + 3)) (3 * s + 1) 2 (by ring) (by norm_num) (by norm_num)
    (by omega)]

theorem v4 (s : ℕ) : numeratorAt 3 (6 * s + 4) = 2 * s + 1 := by
  unfold numeratorAt
  rw [p3, es_lt 2 _ (2 * (6 * s + 4)) (3 * s + 2) 0 (by ring) (by norm_num) (by norm_num),
    show (3 * s + 2) * 2 + 0 = 6 * s + 4 from by ring, p2_4]

theorem v5 (s : ℕ) : numeratorAt 3 (6 * s + 5) = 3 * s + 2 := by
  unfold numeratorAt
  rw [p3, es_frac' 2 _ (2 * (6 * s + 5)) (3 * s + 2) 2 (by ring) (by norm_num) (by norm_num)
    (by omega)]

theorem split6 (i : ℕ) : ∃ s r, r < 6 ∧ i = 6 * s + r :=
  ⟨i / 6, i % 6, Nat.mod_lt _ (by norm_num), by omega⟩

theorem rec_part (i : ℕ) : (numeratorAt 3 (i + 12) : ℤ) =
    2 * (numeratorAt 3 (i + 6) : ℤ) - (numeratorAt 3 i : ℤ) := by
  obtain ⟨s, r, hr, rfl⟩ := split6 i
  interval_cases r
  · rw [show 6 * s + 0 + 12 = 6 * (s + 2) from by ring,
      show 6 * s + 0 + 6 = 6 * (s + 1) from by ring, show 6 * s + 0 = 6 * s from rfl,
      v0, v0, v0]
    push_cast; ring
  · rw [show 6 * s + 1 + 12 = 6 * (s + 2) + 1 from by ring,
      show 6 * s + 1 + 6 = 6 * (s + 1) + 1 from by ring, v1, v1, v1]
    push_cast; ring
  · rw [show 6 * s + 2 + 12 = 6 * (s + 2) + 2 from by ring,
      show 6 * s + 2 + 6 = 6 * (s + 1) + 2 from by ring, v2, v2, v2]
    push_cast; ring
  · rw [show 6 * s + 3 + 12 = 6 * (s + 2) + 3 from by ring,
      show 6 * s + 3 + 6 = 6 * (s + 1) + 3 from by ring, v3, v3, v3]
    push_cast; ring
  · rw [show 6 * s + 4 + 12 = 6 * (s + 2) + 4 from by ring,
      show 6 * s + 4 + 6 = 6 * (s + 1) + 4 from by ring, v4, v4, v4]
    push_cast; ring
  · rw [show 6 * s + 5 + 12 = 6 * (s + 2) + 5 from by ring,
      show 6 * s + 5 + 6 = 6 * (s + 1) + 5 from by ring, v5, v5, v5]
    push_cast; ring

/-- The weight of the term k in the series coefficient at 6 (t + 2) + r. -/
theorem weight (t r k : ℕ) (hk : k < 12) :
    (if (6 * (t + 2) + r - k) % 6 = 0 then (6 * (t + 2) + r - k) / 6 + 1 else 0)
      = if (r + 12 - k) % 6 = 0 then t + (r + 12 - k) / 6 + 1 else 0 := by
  split_ifs <;> omega

theorem gf_large (t r : ℕ) :
    gfCoeff 6 [0, 0, 0, 1, 1, 2, 2, 3, 1, 2, 1, 1] (6 * (t + 2) + r)
      = ∑ k ∈ range 12, [0, 0, 0, 1, 1, 2, 2, 3, 1, 2, 1, 1][k]! *
          (if (r + 12 - k) % 6 = 0 then t + (r + 12 - k) / 6 + 1 else 0) := by
  unfold gfCoeff
  have hsub : range 12 ⊆ range (6 * (t + 2) + r + 1) := by
    intro k hk
    have := mem_range.mp hk
    exact mem_range.mpr (by omega)
  rw [← sum_subset hsub]
  · apply sum_congr rfl
    intro k hk
    rw [weight t r k (mem_range.mp hk)]
  · intro k _ hk
    have h12 : 12 ≤ k := by
      by_contra h
      exact hk (mem_range.mpr (by omega))
    have : [0, 0, 0, 1, 1, 2, 2, 3, 1, 2, 1, 1][k]! = 0 := by
      rw [getElem!_neg]
      · rfl
      · simp; omega
    rw [this, zero_mul]

theorem gf_part (i : ℕ) :
    numeratorAt 3 i = gfCoeff 6 [0, 0, 0, 1, 1, 2, 2, 3, 1, 2, 1, 1] i := by
  by_cases hi : i < 12
  · interval_cases i <;> decide
  · obtain ⟨s, r, hr, rfl⟩ := split6 i
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 2 := ⟨s - 2, by omega⟩
    rw [gf_large]
    interval_cases r
    · rw [show 6 * (t + 2) + 0 = 6 * (t + 2) from rfl, v0]
      simp [sum_range_succ]
    · rw [v1]; simp [sum_range_succ]
    · rw [v2]; simp [sum_range_succ]
    · rw [v3]; simp [sum_range_succ]; ring
    · rw [v4]; simp [sum_range_succ]; ring
    · rw [v5]; simp [sum_range_succ]; ring

theorem main' :
  (∀ i : ℕ, (numeratorAt 3 (i + 12) : ℤ) =
    2 * (numeratorAt 3 (i + 6) : ℤ) - (numeratorAt 3 i : ℤ)) ∧
  (∀ i : ℕ, numeratorAt 3 i = gfCoeff 6
    [0, 0, 0, 1, 1, 2, 2, 3, 1, 2, 1, 1] i) :=
  ⟨rec_part, gf_part⟩

end OMA.P_oeis_a071281_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a071281_c2.main := OMA.P_oeis_a071281_c2.main'
