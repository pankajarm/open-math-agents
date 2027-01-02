import OMAStatements.S_oeis_a295867_c2

/-!
# Proof of `oeis-a295867-c2`

- Part 1 (`aV`, `parent_rec`): Preserves the strict-monotonicity enumeration `a (5*q + s) = V q s`
  and residue-by-residue proof of Barker's order-16 recurrence from the parent proofs of
  `oeis-a295867` by `@ShoQo` (PR 27337), `@CarrieYJL` (PR 146381), and `@isavita` (PR 423792 on
  main).
- Part 2 (`a_init`, `gfZ_eq`, `gfQ_eq`): Evaluates `a(0)..a(15)` directly from `aV`, expands
  `(1 - X)^4 * (1 + X + X^2 + X^3 + X^4)^3 = 1 - X - 3*X^5 + 3*X^6 + 3*X^10 - 3*X^11 - X^15 + X^16`,
  and checks every coefficient of the cleared-denominator `PowerSeries ℤ` identity (`n ≤ 15` by
  initial values, `n > 15` by `parent_rec`), lifting to the unit-inverse identity in `PowerSeries ℚ`.
- Part 3 (`quasipoly`): Derives Charles R Greathouse IV's five-branch cubic quasipolynomial
  directly from `aV` modulo `5`.

Credit: `@pankajarm`; extending `oeis-a295867` by `@ShoQo` (statement PR 23103, first proof
PR 27337), `@CarrieYJL` (shortening PR 146381), and `@isavita` (latest shortening PR 423792
on main).
-/

namespace A295867C2

open PowerSeries OMA.S_oeis_a295867_c2

private def b (n : ℕ) : ℕ := A000217 n * A007494 n

private def H (s : ℕ) : ℕ := if s = 0 then 0 else s + 1

private def h (m : ℕ) : ℕ := 6 * (m / 5) + H (m % 5)

private lemma b_even (j : ℕ) : b (2 * j) = 3 * j * j * (2 * j + 1) := by
  have h1 : A000217 (2 * j) = j * (2 * j + 1) := by
    unfold A000217
    rw [show 2 * j * (2 * j + 1) = 2 * (j * (2 * j + 1)) by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have h2 : A007494 (2 * j) = 3 * j := by unfold A007494; omega
  rw [b, h1, h2]; ring

private lemma b_odd (j : ℕ) : b (2 * j + 1) = (j + 1) * (2 * j + 1) * (3 * j + 2) := by
  have h1 : A000217 (2 * j + 1) = (j + 1) * (2 * j + 1) := by
    unfold A000217
    rw [show (2 * j + 1) * (2 * j + 1 + 1) = 2 * ((j + 1) * (2 * j + 1)) by ring]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  have h2 : A007494 (2 * j + 1) = 3 * j + 2 := by unfold A007494; omega
  rw [b, h1, h2]

private lemma b_strictMono : StrictMono b := by
  apply strictMono_nat_of_lt_succ
  intro n
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [b_even, b_odd]; nlinarith
  · rw [b_odd, show 2 * j + 1 + 1 = 2 * (j + 1) by ring, b_even]; nlinarith

private lemma three_dvd_b (n : ℕ) : 3 ∣ b n ↔ n % 6 ≠ 1 := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [b_even]
    exact ⟨fun _ => by omega, fun _ => ⟨j * j * (2 * j + 1), by ring⟩⟩
  · rw [b_odd]
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    have hZ : ∀ x : ZMod 3, (x + 1) * (2 * x + 1) * (3 * x + 2) = 0 ↔ x ≠ 0 := by decide
    simp only [ne_eq, hZ, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
    omega

private lemma h_succ_lt (m : ℕ) : h m < h (m + 1) := by
  unfold h H; split_ifs <;> omega

private lemma h_strictMono : StrictMono h := strictMono_nat_of_lt_succ h_succ_lt

private lemma h_range (n : ℕ) : n % 6 ≠ 1 ↔ ∃ m, h m = n := by
  constructor
  · intro h1
    refine ⟨5 * (n / 6) + (if n % 6 = 0 then 0 else n % 6 - 1), ?_⟩
    unfold h H; split_ifs <;> omega
  · rintro ⟨m, rfl⟩
    unfold h H; split_ifs <;> omega

private def g (k : ℕ) : ℕ := b (h k)

private lemma g_strictMono : StrictMono g := fun _ _ hxy => b_strictMono (h_strictMono hxy)

private lemma P_iff (x : ℕ) : P x ↔ ∃ k, g k = x := by
  constructor
  · rintro ⟨hx3, n, rfl⟩
    have hb : b n = A000217 n * A007494 n := rfl
    rw [← hb] at hx3 ⊢
    obtain ⟨m, rfl⟩ := (h_range n).1 ((three_dvd_b n).1 hx3)
    exact ⟨m, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨(three_dvd_b _).2 ((h_range (h k)).2 ⟨k, rfl⟩), h k, rfl⟩

private lemma P_infinite : (Set.ofPred P).Infinite := by
  have : Set.ofPred P = Set.range g := by
    ext x; exact (P_iff x).trans (by simp [Set.mem_range])
  rw [this]
  exact Set.infinite_range_of_injective g_strictMono.injective

private lemma a_eq (k : ℕ) : a k = b (h k) := by
  have hdom : ∀ n : ℕ, n ∈ { n : ℕ | ∀ hf : Set.Finite (Set.ofPred P), n < hf.toFinset.card } :=
    fun n hf => absurd hf P_infinite
  refine (Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn g ?_ ?_ ?_ (hdom k)).symm
  · intro x hx
    obtain ⟨k, rfl⟩ := (P_iff x).1 hx
    exact ⟨k, hdom k, rfl⟩
  · intro k _
    exact (P_iff _).2 ⟨k, rfl⟩
  · intro x _ y _ hxy
    exact g_strictMono hxy

/-- `a(5*q + s)` as an explicit cubic in `q`. -/
private def V (q s : ℕ) : ℤ :=
  if s = 0 then 27 * q * q * (6 * q + 1)
  else if s = 1 then 3 * (3 * q + 1) * (3 * q + 1) * (6 * q + 3)
  else if s = 2 then (3 * q + 2) * (6 * q + 3) * (9 * q + 5)
  else if s = 3 then 3 * (3 * q + 2) * (3 * q + 2) * (6 * q + 5)
  else (3 * q + 3) * (6 * q + 5) * (9 * q + 8)

private lemma aV (q s : ℕ) (hs : s < 5) : (a (5 * q + s) : ℤ) = V q s := by
  rw [a_eq]
  have hh : h (5 * q + s) = 6 * q + H s := by
    unfold h; congr 2 <;> omega
  rw [hh]
  interval_cases s <;> simp only [H, V] <;> norm_num
  · rw [show 6 * q = 2 * (3 * q) by ring, b_even]; push_cast; ring
  · rw [show 6 * q + 2 = 2 * (3 * q + 1) by ring, b_even]; push_cast; ring
  · rw [show 6 * q + 3 = 2 * (3 * q + 1) + 1 by ring, b_odd]; push_cast; ring
  · rw [show 6 * q + 4 = 2 * (3 * q + 2) by ring, b_even]; push_cast; ring
  · rw [show 6 * q + 5 = 2 * (3 * q + 2) + 1 by ring, b_odd]; push_cast; ring

private lemma a_eq_V (m : ℕ) : (a m : ℤ) = V (m / 5) (m % 5) := by
  rw [← aV _ _ (Nat.mod_lt _ (by norm_num)), Nat.div_add_mod]

private lemma parent_rec : ∀ n : ℕ, 15 < n →
    (a n : ℤ) = a (n - 1) + 3 * a (n - 5) - 3 * a (n - 6) - 3 * a (n - 10) + 3 * a (n - 11)
      + a (n - 15) - a (n - 16) := by
  intro n hn
  obtain ⟨j, s, hs, rfl⟩ : ∃ j s, s < 5 ∧ n = 5 * j + s + 16 :=
    ⟨(n - 16) / 5, (n - 16) % 5, Nat.mod_lt _ (by norm_num), by omega⟩
  interval_cases s <;>
  · simp (disch := omega) only [a_eq_V, V, show ∀ a b, 5 * j + a + b = 5 * j + (a + b) by omega,
      show ∀ a b, b ≤ a → 5 * j + a - b = 5 * j + (a - b) by omega,
      show ∀ c, (5 * j + c) / 5 = j + c / 5 by omega, show ∀ c, (5 * j + c) % 5 = c % 5 by omega,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reduceMod, if_neg]
    push_cast
    ring

private lemma a_init :
    a 0 = 0 ∧ a 1 = 9 ∧ a 2 = 30 ∧ a 3 = 60 ∧ a 4 = 120 ∧ a 5 = 189 ∧ a 6 = 432 ∧
      a 7 = 630 ∧ a 8 = 825 ∧ a 9 = 1122 ∧ a 10 = 1404 ∧ a 11 = 2205 ∧ a 12 = 2760 ∧
      a 13 = 3264 ∧ a 14 = 3978 ∧ a 15 = 4617 := by
  have eval (k : ℕ) : a k = b (h k) := a_eq k
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [eval]; decide)

private lemma gfZ_eq :
    ((1 - X) ^ 4 * (1 + X + X ^ 2 + X ^ 3 + X ^ 4) ^ 3 : PowerSeries ℤ) * gfZ =
      3 * X * (3 + 7 * X + 10 * X ^ 2 + 20 * X ^ 3 + 23 * X ^ 4 + 72 * X ^ 5 + 45 * X ^ 6
        + 35 * X ^ 7 + 39 * X ^ 8 + 25 * X ^ 9 + 33 * X ^ 10 + 8 * X ^ 11 + 3 * X ^ 12
        + X ^ 13) := by
  have hden :
      ((1 - X) ^ 4 * (1 + X + X ^ 2 + X ^ 3 + X ^ 4) ^ 3 : PowerSeries ℤ) =
        1 - X - C 3 * X ^ 5 + C 3 * X ^ 6 + C 3 * X ^ 10 - C 3 * X ^ 11 - X ^ 15 + X ^ 16 := by
    simp only [map_ofNat]
    ring
  have hnum :
      (3 * X * (3 + 7 * X + 10 * X ^ 2 + 20 * X ^ 3 + 23 * X ^ 4 + 72 * X ^ 5 + 45 * X ^ 6
        + 35 * X ^ 7 + 39 * X ^ 8 + 25 * X ^ 9 + 33 * X ^ 10 + 8 * X ^ 11 + 3 * X ^ 12
        + X ^ 13) : PowerSeries ℤ) =
        C 9 * X + C 21 * X ^ 2 + C 30 * X ^ 3 + C 60 * X ^ 4 + C 69 * X ^ 5 + C 216 * X ^ 6
          + C 135 * X ^ 7 + C 105 * X ^ 8 + C 117 * X ^ 9 + C 75 * X ^ 10 + C 99 * X ^ 11
          + C 24 * X ^ 12 + C 9 * X ^ 13 + C 3 * X ^ 14 := by
    simp only [map_ofNat]
    ring
  rw [hden, hnum]
  ext n
  have hL :
      coeff n ((1 - X - C 3 * X ^ 5 + C 3 * X ^ 6 + C 3 * X ^ 10 - C 3 * X ^ 11 - X ^ 15 + X ^ 16) * gfZ) =
        coeff n gfZ - coeff n (X ^ 1 * gfZ) - 3 * coeff n (X ^ 5 * gfZ) + 3 * coeff n (X ^ 6 * gfZ)
          + 3 * coeff n (X ^ 10 * gfZ) - 3 * coeff n (X ^ 11 * gfZ) - coeff n (X ^ 15 * gfZ)
          + coeff n (X ^ 16 * gfZ) := by
    have hexp :
        (1 - X - C 3 * X ^ 5 + C 3 * X ^ 6 + C 3 * X ^ 10 - C 3 * X ^ 11 - X ^ 15 + X ^ 16) * gfZ =
          gfZ - X ^ 1 * gfZ - C 3 * (X ^ 5 * gfZ) + C 3 * (X ^ 6 * gfZ)
            + C 3 * (X ^ 10 * gfZ) - C 3 * (X ^ 11 * gfZ) - X ^ 15 * gfZ + X ^ 16 * gfZ := by
      simp only [map_ofNat]
      ring
    rw [hexp]
    simp only [map_add, map_sub, coeff_C_mul]
  rw [hL]
  by_cases hn : 15 < n
  · simp only [coeff_X_pow_mul', show 1 ≤ n by omega, show 5 ≤ n by omega,
      show 6 ≤ n by omega, show 10 ≤ n by omega, show 11 ≤ n by omega,
      show 15 ≤ n by omega, show 16 ≤ n by omega, ↓reduceIte, gfZ, coeff_mk]
    have hR :
        coeff n (C 9 * X + C 21 * X ^ 2 + C 30 * X ^ 3 + C 60 * X ^ 4 + C 69 * X ^ 5
          + C 216 * X ^ 6 + C 135 * X ^ 7 + C 105 * X ^ 8 + C 117 * X ^ 9 + C 75 * X ^ 10
          + C 99 * X ^ 11 + C 24 * X ^ 12 + C 9 * X ^ 13 + C 3 * X ^ 14 : PowerSeries ℤ) = 0 := by
      simp only [map_add, coeff_C_mul, coeff_X, coeff_X_pow,
        show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega,
        show n ≠ 5 by omega, show n ≠ 6 by omega, show n ≠ 7 by omega, show n ≠ 8 by omega,
        show n ≠ 9 by omega, show n ≠ 10 by omega, show n ≠ 11 by omega, show n ≠ 12 by omega,
        show n ≠ 13 by omega, show n ≠ 14 by omega, ↓reduceIte, mul_zero, add_zero]
    rw [hR]
    have hrec := parent_rec n hn
    linarith
  · obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := a_init
    have hle : n ≤ 15 := by omega
    interval_cases n <;>
      (simp only [map_add, coeff_X_pow_mul', coeff_C_mul, coeff_X, coeff_X_pow, gfZ, coeff_mk,
        Nat.reduceSub, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15];
       norm_num)

private lemma gfQ_eq :
    gfQ =
      (3 * X * (3 + 7 * X + 10 * X ^ 2 + 20 * X ^ 3 + 23 * X ^ 4 + 72 * X ^ 5 + 45 * X ^ 6
        + 35 * X ^ 7 + 39 * X ^ 8 + 25 * X ^ 9 + 33 * X ^ 10 + 8 * X ^ 11 + 3 * X ^ 12
        + X ^ 13)) *
      ((1 - X) ^ 4 * (1 + X + X ^ 2 + X ^ 3 + X ^ 4) ^ 3 : PowerSeries ℚ)⁻¹ := by
  have hmap := congrArg (PowerSeries.map (Int.castRingHom ℚ)) gfZ_eq
  have hgf : PowerSeries.map (Int.castRingHom ℚ) gfZ = gfQ := by
    ext n
    simp [gfZ, gfQ]
  simp only [map_mul, map_add, map_sub, map_pow, map_one, map_ofNat, PowerSeries.map_X, hgf] at hmap
  refine (PowerSeries.eq_mul_inv_iff_mul_eq (by simp)).2 ?_
  rw [mul_comm]
  exact hmap

private lemma quasipoly (n : ℕ) :
    (125 : ℤ) * (a n : ℤ) =
      162 * (n : ℤ) ^ 3 +
        if n % 5 = 0 then 135 * (n : ℤ) ^ 2
        else if n % 5 = 1 then 459 * (n : ℤ) ^ 2 + 396 * (n : ℤ) + 108
        else if n % 5 = 2 then 423 * (n : ℤ) ^ 2 + 339 * (n : ℤ) + 84
        else if n % 5 = 3 then 297 * (n : ℤ) ^ 2 + 144 * (n : ℤ) + 21
        else 261 * (n : ℤ) ^ 2 + 111 * (n : ℤ) + 12 := by
  set q := n / 5
  set s := n % 5
  have hs : s < 5 := Nat.mod_lt n (by norm_num)
  have hn : n = 5 * q + s := (Nat.div_add_mod n 5).symm
  have ha : (a n : ℤ) = V q s := a_eq_V n
  rw [ha]
  have hcast : (n : ℤ) = 5 * (q : ℤ) + (s : ℤ) := by exact_mod_cast hn
  rw [hcast]
  interval_cases s <;> simp only [V] <;> norm_num <;> ring

end A295867C2

theorem OMA.solution : type_of% @OMA.S_oeis_a295867_c2.main :=
  ⟨A295867C2.parent_rec,
   ⟨A295867C2.gfZ_eq, A295867C2.gfQ_eq⟩,
   A295867C2.a_init,
   A295867C2.quasipoly⟩
