import OMAStatements.S_oeis_a053697_c2

/-!
Proof outline. Base-11 digits are listed from the units end. From v(7) on the digit lists are
  v(6j+7)  = 7, (4,8)^j, 3, 1        v(6j+8)  = (4,8)^(j+1), 2
  v(6j+9)  = 7, (4,8)^j, 4, 9        v(6j+10) = (4,8)^(j+1), 3, 1
  v(6j+11) = 7, (4,8)^(j+1), 2       v(6j+12) = (4,8)^(j+1), 4, 9
(lemmas P0 to P5). Inverting the digits sends 4, 8, 7, 3, 1, 2, 9 to 3, 7, 8, 4, 1, 6, 5, and each
of the six additions is checked from the value of a list with a repeated block, which satisfies
120 * value + 92 = 121^j * (92 + 120 * value of the tail). The same lists read in base 10 give
99 * a(n) + c = d * 100^j (lemmas A0 to A5), from which the recurrence follows; the first
terms and the cases n = 10, 11, 12 are checked directly, and the generating function identity
is the recurrence together with the first ten terms.
-/

namespace OMA.P_oeis_a053697_c2

open OMA.S_oeis_a053697_c2 PowerSeries

def blk : ℕ → List ℕ → List ℕ
  | 0, t => t
  | j + 1, t => 4 :: 8 :: blk j t

def blk' : ℕ → List ℕ → List ℕ
  | 0, t => t
  | j + 1, t => 3 :: 7 :: blk' j t

theorem od11_blk (j : ℕ) (t : List ℕ) :
    120 * Nat.ofDigits 11 (blk j t) + 92 = (92 + 120 * Nat.ofDigits 11 t) * 121 ^ j := by
  induction j with
  | zero => simp [blk]; ring
  | succ j ih =>
    have e : Nat.ofDigits 11 (blk (j + 1) t) = 4 + 11 * (8 + 11 * Nat.ofDigits 11 (blk j t)) := by
      simp [blk, Nat.ofDigits_cons]
    rw [e, pow_succ]
    have h2 : (92 + 120 * Nat.ofDigits 11 t) * (121 ^ j * 121)
        = 121 * ((92 + 120 * Nat.ofDigits 11 t) * 121 ^ j) := by ring
    rw [h2, ← ih]
    ring

theorem od11_blk' (j : ℕ) (t : List ℕ) :
    120 * Nat.ofDigits 11 (blk' j t) + 80 = (80 + 120 * Nat.ofDigits 11 t) * 121 ^ j := by
  induction j with
  | zero => simp [blk']; ring
  | succ j ih =>
    have e : Nat.ofDigits 11 (blk' (j + 1) t)
        = 3 + 11 * (7 + 11 * Nat.ofDigits 11 (blk' j t)) := by
      simp [blk', Nat.ofDigits_cons]
    rw [e, pow_succ]
    have h2 : (80 + 120 * Nat.ofDigits 11 t) * (121 ^ j * 121)
        = 121 * ((80 + 120 * Nat.ofDigits 11 t) * 121 ^ j) := by ring
    rw [h2, ← ih]
    ring

theorem od10_blk (j : ℕ) (t : List ℕ) :
    99 * Nat.ofDigits 10 (blk j t) + 84 = (84 + 99 * Nat.ofDigits 10 t) * 100 ^ j := by
  induction j with
  | zero => simp [blk]; ring
  | succ j ih =>
    have e : Nat.ofDigits 10 (blk (j + 1) t) = 4 + 10 * (8 + 10 * Nat.ofDigits 10 (blk j t)) := by
      simp [blk, Nat.ofDigits_cons]
    rw [e, pow_succ]
    have h2 : (84 + 99 * Nat.ofDigits 10 t) * (100 ^ j * 100)
        = 100 * ((84 + 99 * Nat.ofDigits 10 t) * 100 ^ j) := by ring
    rw [h2, ← ih]
    ring

theorem c11 (d : ℕ) (L : List ℕ) : Nat.ofDigits 11 (d :: L) = d + 11 * Nat.ofDigits 11 L := by
  simp [Nat.ofDigits_cons]

theorem c10 (d : ℕ) (L : List ℕ) : Nat.ofDigits 10 (d :: L) = d + 10 * Nat.ofDigits 10 L := by
  simp [Nat.ofDigits_cons]

theorem dig_cons (d : ℕ) (L : List ℕ) (hd : d < 11) (h0 : d ≠ 0) :
    Nat.digits 11 (Nat.ofDigits 11 (d :: L)) = d :: Nat.digits 11 (Nat.ofDigits 11 L) := by
  rw [c11]
  exact Nat.digits_add 11 (by norm_num) d _ hd (Or.inl h0)

theorem dig_nil : Nat.digits 11 (Nat.ofDigits 11 []) = [] := by simp

theorem dig_blk (j : ℕ) (t : List ℕ) :
    Nat.digits 11 (Nat.ofDigits 11 (blk j t)) = blk j (Nat.digits 11 (Nat.ofDigits 11 t)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    show Nat.digits 11 (Nat.ofDigits 11 (4 :: 8 :: blk j t)) = 4 :: 8 :: blk j _
    rw [dig_cons 4 _ (by norm_num) (by norm_num), dig_cons 8 _ (by norm_num) (by norm_num), ih]

theorem dig31 : Nat.digits 11 (Nat.ofDigits 11 [3, 1]) = [3, 1] := by
  rw [dig_cons 3 _ (by norm_num) (by norm_num), dig_cons 1 _ (by norm_num) (by norm_num), dig_nil]

theorem dig2 : Nat.digits 11 (Nat.ofDigits 11 [2]) = [2] := by
  rw [dig_cons 2 _ (by norm_num) (by norm_num), dig_nil]

theorem dig49 : Nat.digits 11 (Nat.ofDigits 11 [4, 9]) = [4, 9] := by
  rw [dig_cons 4 _ (by norm_num) (by norm_num), dig_cons 9 _ (by norm_num) (by norm_num), dig_nil]

/-- The digit map of `inv`. -/
def g (L : List ℕ) : List ℕ := (L.filter fun d => d ≠ 0).map fun d => d ^ 9 % 11

theorem inv_eq (x : ℕ) : inv x = Nat.ofDigits 11 (g (Nat.digits 11 x)) := rfl

theorem g4 (L : List ℕ) : g (4 :: L) = 3 :: g L := by simp [g]
theorem g8 (L : List ℕ) : g (8 :: L) = 7 :: g L := by simp [g]
theorem g7 (L : List ℕ) : g (7 :: L) = 8 :: g L := by simp [g]
theorem g31 : g [3, 1] = [4, 1] := by simp [g]
theorem g2 : g [2] = [6] := by simp [g]
theorem g49 : g [4, 9] = [3, 5] := by simp [g]

theorem g_blk (j : ℕ) (t : List ℕ) : g (blk j t) = blk' j (g t) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    show g (4 :: 8 :: blk j t) = 3 :: 7 :: blk' j (g t)
    rw [g4, g8, ih]

theorem v_succ (m : ℕ) (hm : 1 ≤ m) : v (m + 1) = v m + inv (v m) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rfl

theorem t31 : Nat.ofDigits 11 [3, 1] = 14 := by simp [Nat.ofDigits_cons]
theorem t2 : Nat.ofDigits 11 [2] = 2 := by simp [Nat.ofDigits_cons]
theorem t49 : Nat.ofDigits 11 [4, 9] = 103 := by simp [Nat.ofDigits_cons]
theorem t41 : Nat.ofDigits 11 [4, 1] = 15 := by simp [Nat.ofDigits_cons]
theorem t6 : Nat.ofDigits 11 [6] = 6 := by simp [Nat.ofDigits_cons]
theorem t35 : Nat.ofDigits 11 [3, 5] = 58 := by simp [Nat.ofDigits_cons]

theorem S0 (m j : ℕ) (hm : 1 ≤ m) (h : v m = Nat.ofDigits 11 (7 :: blk j [3, 1])) :
    v (m + 1) = Nat.ofDigits 11 (blk (j + 1) [2]) := by
  rw [v_succ m hm, h, inv_eq, dig_cons 7 _ (by norm_num) (by norm_num), dig_blk, dig31, g7,
    g_blk, g31, c11, c11]
  have e1 := od11_blk j [3, 1]
  have e2 := od11_blk' j [4, 1]
  have e3 := od11_blk (j + 1) [2]
  rw [t31] at e1
  rw [t41] at e2
  rw [t2, pow_succ] at e3
  omega

theorem S1 (m j : ℕ) (hm : 1 ≤ m) (h : v m = Nat.ofDigits 11 (blk (j + 1) [2])) :
    v (m + 1) = Nat.ofDigits 11 (7 :: blk j [4, 9]) := by
  rw [v_succ m hm, h, inv_eq, dig_blk, dig2, g_blk, g2, c11]
  have e1 := od11_blk (j + 1) [2]
  have e2 := od11_blk' (j + 1) [6]
  have e3 := od11_blk j [4, 9]
  rw [t2, pow_succ] at e1
  rw [t6, pow_succ] at e2
  rw [t49] at e3
  omega

theorem S2 (m j : ℕ) (hm : 1 ≤ m) (h : v m = Nat.ofDigits 11 (7 :: blk j [4, 9])) :
    v (m + 1) = Nat.ofDigits 11 (blk (j + 1) [3, 1]) := by
  rw [v_succ m hm, h, inv_eq, dig_cons 7 _ (by norm_num) (by norm_num), dig_blk, dig49, g7,
    g_blk, g49, c11, c11]
  have e1 := od11_blk j [4, 9]
  have e2 := od11_blk' j [3, 5]
  have e3 := od11_blk (j + 1) [3, 1]
  rw [t49] at e1
  rw [t35] at e2
  rw [t31, pow_succ] at e3
  omega

theorem S3 (m j : ℕ) (hm : 1 ≤ m) (h : v m = Nat.ofDigits 11 (blk (j + 1) [3, 1])) :
    v (m + 1) = Nat.ofDigits 11 (7 :: blk (j + 1) [2]) := by
  rw [v_succ m hm, h, inv_eq, dig_blk, dig31, g_blk, g31, c11]
  have e1 := od11_blk (j + 1) [3, 1]
  have e2 := od11_blk' (j + 1) [4, 1]
  have e3 := od11_blk (j + 1) [2]
  rw [t31] at e1
  rw [t41] at e2
  rw [t2] at e3
  omega

theorem S4 (m j : ℕ) (hm : 1 ≤ m) (h : v m = Nat.ofDigits 11 (7 :: blk (j + 1) [2])) :
    v (m + 1) = Nat.ofDigits 11 (blk (j + 1) [4, 9]) := by
  rw [v_succ m hm, h, inv_eq, dig_cons 7 _ (by norm_num) (by norm_num), dig_blk, dig2, g7,
    g_blk, g2, c11, c11]
  have e1 := od11_blk (j + 1) [2]
  have e2 := od11_blk' (j + 1) [6]
  have e3 := od11_blk (j + 1) [4, 9]
  rw [t2] at e1
  rw [t6] at e2
  rw [t49] at e3
  omega

theorem S5 (m j : ℕ) (hm : 1 ≤ m) (h : v m = Nat.ofDigits 11 (blk (j + 1) [4, 9])) :
    v (m + 1) = Nat.ofDigits 11 (7 :: blk (j + 1) [3, 1]) := by
  rw [v_succ m hm, h, inv_eq, dig_blk, dig49, g_blk, g49, c11]
  have e1 := od11_blk (j + 1) [4, 9]
  have e2 := od11_blk' (j + 1) [3, 5]
  have e3 := od11_blk (j + 1) [3, 1]
  rw [t49] at e1
  rw [t35] at e2
  rw [t31] at e3
  omega

theorem i1 : inv 1 = 1 := by simp [inv]
theorem i2 : inv 2 = 6 := by simp [inv]
theorem i8 : inv 8 = 7 := by simp [inv]
theorem i15 : inv 15 = 14 := by simp [inv, Nat.ofDigits_cons]
theorem i29 : inv 29 = 74 := by simp [inv, Nat.ofDigits_cons]
theorem i103 : inv 103 = 58 := by simp [inv, Nat.ofDigits_cons]

theorem v1 : v 1 = 1 := rfl
theorem v2 : v 2 = 2 := by rw [v_succ 1 (by norm_num), v1, i1]
theorem v3 : v 3 = 8 := by rw [v_succ 2 (by norm_num), v2, i2]
theorem v4 : v 4 = 15 := by rw [v_succ 3 (by norm_num), v3, i8]
theorem v5 : v 5 = 29 := by rw [v_succ 4 (by norm_num), v4, i15]
theorem v6 : v 6 = 103 := by rw [v_succ 5 (by norm_num), v5, i29]
theorem v7 : v 7 = 161 := by rw [v_succ 6 (by norm_num), v6, i103]

theorem P0 (j : ℕ) : v (6 * j + 7) = Nat.ofDigits 11 (7 :: blk j [3, 1]) := by
  induction j with
  | zero =>
    rw [v7]
    simp [blk, Nat.ofDigits_cons]
  | succ j ih =>
    have q1 := S0 (6 * j + 7) j (by omega) ih
    have q2 := S1 (6 * j + 8) j (by omega) q1
    have q3 := S2 (6 * j + 9) j (by omega) q2
    have q4 := S3 (6 * j + 10) j (by omega) q3
    have q5 := S4 (6 * j + 11) j (by omega) q4
    exact S5 (6 * j + 12) j (by omega) q5

theorem P1 (j : ℕ) : v (6 * j + 8) = Nat.ofDigits 11 (blk (j + 1) [2]) :=
  S0 (6 * j + 7) j (by omega) (P0 j)
theorem P2 (j : ℕ) : v (6 * j + 9) = Nat.ofDigits 11 (7 :: blk j [4, 9]) :=
  S1 (6 * j + 8) j (by omega) (P1 j)
theorem P3 (j : ℕ) : v (6 * j + 10) = Nat.ofDigits 11 (blk (j + 1) [3, 1]) :=
  S2 (6 * j + 9) j (by omega) (P2 j)
theorem P4 (j : ℕ) : v (6 * j + 11) = Nat.ofDigits 11 (7 :: blk (j + 1) [2]) :=
  S3 (6 * j + 10) j (by omega) (P3 j)
theorem P5 (j : ℕ) : v (6 * j + 12) = Nat.ofDigits 11 (blk (j + 1) [4, 9]) :=
  S4 (6 * j + 11) j (by omega) (P4 j)

theorem u31 : Nat.ofDigits 10 [3, 1] = 13 := by simp [Nat.ofDigits_cons]
theorem u2 : Nat.ofDigits 10 [2] = 2 := by simp [Nat.ofDigits_cons]
theorem u49 : Nat.ofDigits 10 [4, 9] = 94 := by simp [Nat.ofDigits_cons]

theorem A0 (j : ℕ) : 99 * a (6 * j + 7) + 147 = 13710 * 100 ^ j := by
  unfold a
  rw [P0, dig_cons 7 _ (by norm_num) (by norm_num), dig_blk, dig31, c10]
  have e := od10_blk j [3, 1]
  rw [u31] at e
  omega

theorem A1 (j : ℕ) : 99 * a (6 * j + 8) + 84 = 28200 * 100 ^ j := by
  unfold a
  rw [P1, dig_blk, dig2]
  have e := od10_blk (j + 1) [2]
  rw [u2, pow_succ] at e
  omega

theorem A2 (j : ℕ) : 99 * a (6 * j + 9) + 147 = 93900 * 100 ^ j := by
  unfold a
  rw [P2, dig_cons 7 _ (by norm_num) (by norm_num), dig_blk, dig49, c10]
  have e := od10_blk j [4, 9]
  rw [u49] at e
  omega

theorem A3 (j : ℕ) : 99 * a (6 * j + 10) + 84 = 137100 * 100 ^ j := by
  unfold a
  rw [P3, dig_blk, dig31]
  have e := od10_blk (j + 1) [3, 1]
  rw [u31, pow_succ] at e
  omega

theorem A4 (j : ℕ) : 99 * a (6 * j + 11) + 147 = 282000 * 100 ^ j := by
  unfold a
  rw [P4, dig_cons 7 _ (by norm_num) (by norm_num), dig_blk, dig2, c10]
  have e := od10_blk (j + 1) [2]
  rw [u2, pow_succ] at e
  omega

theorem A5 (j : ℕ) : 99 * a (6 * j + 12) + 84 = 939000 * 100 ^ j := by
  unfold a
  rw [P5, dig_blk, dig49]
  have e := od10_blk (j + 1) [4, 9]
  rw [u49, pow_succ] at e
  omega

theorem a0 : a 0 = 0 := by simp [a, v]
theorem a1 : a 1 = 1 := by simp [a, v1]
theorem a2 : a 2 = 2 := by simp [a, v2]
theorem a3 : a 3 = 8 := by simp [a, v3]
theorem a4 : a 4 = 14 := by simp [a, v4, Nat.ofDigits_cons]
theorem a5 : a 5 = 27 := by simp [a, v5, Nat.ofDigits_cons]
theorem a6 : a 6 = 94 := by simp [a, v6, Nat.ofDigits_cons]
theorem a7 : a 7 = 137 := by have := A0 0; simp at this; omega
theorem a8 : a 8 = 284 := by have := A1 0; simp at this; omega
theorem a9 : a 9 = 947 := by have := A2 0; simp at this; omega
theorem a10 : a 10 = 1384 := by have := A3 0; simp at this; omega
theorem a11 : a 11 = 2847 := by have := A4 0; simp at this; omega
theorem a12 : a 12 = 9484 := by have := A5 0; simp at this; omega

theorem recN (n : ℕ) (hn : 10 ≤ n) : a n + 10 * a (n - 5) = a (n - 2) + 10 * a (n - 3) := by
  rcases Nat.lt_or_ge n 13 with h | h
  · interval_cases n <;> simp [a5, a6, a7, a8, a9, a10, a11, a12]
  · obtain ⟨j, r, hr, rfl⟩ : ∃ j r, r < 6 ∧ n = 6 * j + 13 + r :=
      ⟨(n - 13) / 6, (n - 13) % 6, Nat.mod_lt _ (by norm_num), by omega⟩
    have b0 := A0 j
    have b1 := A1 j
    have b2 := A2 j
    have b3 := A3 j
    have b4 := A4 j
    have b5 := A5 j
    have c0 := A0 (j + 1)
    have c1 := A1 (j + 1)
    have c2 := A2 (j + 1)
    have c3 := A3 (j + 1)
    have c4 := A4 (j + 1)
    have c5 := A5 (j + 1)
    rw [pow_succ] at c0 c1 c2 c3 c4 c5
    have d0 : 6 * (j + 1) + 7 = 6 * j + 13 := by ring
    have d1 : 6 * (j + 1) + 8 = 6 * j + 14 := by ring
    have d2 : 6 * (j + 1) + 9 = 6 * j + 15 := by ring
    have d3 : 6 * (j + 1) + 10 = 6 * j + 16 := by ring
    have d4 : 6 * (j + 1) + 11 = 6 * j + 17 := by ring
    have d5 : 6 * (j + 1) + 12 = 6 * j + 18 := by ring
    rw [d0] at c0
    rw [d1] at c1
    rw [d2] at c2
    rw [d3] at c3
    rw [d4] at c4
    rw [d5] at c5
    interval_cases r
    · have f1 : 6 * j + 13 + 0 - 5 = 6 * j + 8 := by omega
      have f2 : 6 * j + 13 + 0 - 2 = 6 * j + 11 := by omega
      have f3 : 6 * j + 13 + 0 - 3 = 6 * j + 10 := by omega
      rw [f1, f2, f3, Nat.add_zero]
      omega
    · have f1 : 6 * j + 13 + 1 - 5 = 6 * j + 9 := by omega
      have f2 : 6 * j + 13 + 1 - 2 = 6 * j + 12 := by omega
      have f3 : 6 * j + 13 + 1 - 3 = 6 * j + 11 := by omega
      have f0 : 6 * j + 13 + 1 = 6 * j + 14 := by omega
      rw [f1, f2, f3, f0]
      omega
    · have f1 : 6 * j + 13 + 2 - 5 = 6 * j + 10 := by omega
      have f2 : 6 * j + 13 + 2 - 2 = 6 * j + 13 := by omega
      have f3 : 6 * j + 13 + 2 - 3 = 6 * j + 12 := by omega
      have f0 : 6 * j + 13 + 2 = 6 * j + 15 := by omega
      rw [f1, f2, f3, f0]
      omega
    · have f1 : 6 * j + 13 + 3 - 5 = 6 * j + 11 := by omega
      have f2 : 6 * j + 13 + 3 - 2 = 6 * j + 14 := by omega
      have f3 : 6 * j + 13 + 3 - 3 = 6 * j + 13 := by omega
      have f0 : 6 * j + 13 + 3 = 6 * j + 16 := by omega
      rw [f1, f2, f3, f0]
      omega
    · have f1 : 6 * j + 13 + 4 - 5 = 6 * j + 12 := by omega
      have f2 : 6 * j + 13 + 4 - 2 = 6 * j + 15 := by omega
      have f3 : 6 * j + 13 + 4 - 3 = 6 * j + 14 := by omega
      have f0 : 6 * j + 13 + 4 = 6 * j + 17 := by omega
      rw [f1, f2, f3, f0]
      omega
    · have f1 : 6 * j + 13 + 5 - 5 = 6 * j + 13 := by omega
      have f2 : 6 * j + 13 + 5 - 2 = 6 * j + 16 := by omega
      have f3 : 6 * j + 13 + 5 - 3 = 6 * j + 15 := by omega
      have f0 : 6 * j + 13 + 5 = 6 * j + 18 := by omega
      rw [f1, f2, f3, f0]
      omega

theorem recZ (n : ℕ) (hn : 9 < n) :
    (a n : ℤ) = a (n - 2) + 10 * a (n - 3) - 10 * a (n - 5) := by
  have h := recN n (by omega)
  have h' : ((a n + 10 * a (n - 5) : ℕ) : ℤ) = ((a (n - 2) + 10 * a (n - 3) : ℕ) : ℤ) := by
    rw [h]
  push_cast at h'
  linarith

theorem main' :
    (∀ n : ℕ, 9 < n → (a n : ℤ) = a (n - 2) + 10 * a (n - 3) - 10 * a (n - 5)) ∧
    mk (fun n => (a n : ℤ)) * ((1 - X) * (1 + X) * (1 - 10 * X ^ 3)) =
      (X * (1 + 2 * X + 7 * X ^ 2 + 2 * X ^ 3 - X ^ 4 + 10 * X ^ 5 - 10 * X ^ 6 + 10 * X ^ 8) : PowerSeries ℤ) := by
  refine ⟨recZ, ?_⟩
  have hD : ((1 - X) * (1 + X) * (1 - 10 * X ^ 3) : PowerSeries ℤ)
      = C (1 : ℤ) * X ^ 0 - C (1 : ℤ) * X ^ 2 - C (10 : ℤ) * X ^ 3 + C (10 : ℤ) * X ^ 5 := by
    simp only [map_one, map_ofNat]; ring
  have hN : (X * (1 + 2 * X + 7 * X ^ 2 + 2 * X ^ 3 - X ^ 4 + 10 * X ^ 5 - 10 * X ^ 6 + 10 * X ^ 8) : PowerSeries ℤ)
      = C (1 : ℤ) * X ^ 1 + C (2 : ℤ) * X ^ 2 + C (7 : ℤ) * X ^ 3 + C (2 : ℤ) * X ^ 4
        - C (1 : ℤ) * X ^ 5 + C (10 : ℤ) * X ^ 6 - C (10 : ℤ) * X ^ 7 + C (10 : ℤ) * X ^ 9 := by
    simp only [map_one, map_ofNat]; ring
  obtain ⟨z, hz⟩ : ∃ z : ℕ → ℤ, ∀ n, z n = (a n : ℤ) := ⟨_, fun _ => rfl⟩
  have hfun : (fun n => (a n : ℤ)) = z := funext fun n => (hz n).symm
  have w0 : z 0 = 0 := by rw [hz, a0]; rfl
  have w1 : z 1 = 1 := by rw [hz, a1]; rfl
  have w2 : z 2 = 2 := by rw [hz, a2]; rfl
  have w3 : z 3 = 8 := by rw [hz, a3]; rfl
  have w4 : z 4 = 14 := by rw [hz, a4]; rfl
  have w5 : z 5 = 27 := by rw [hz, a5]; rfl
  have w6 : z 6 = 94 := by rw [hz, a6]; rfl
  have w7 : z 7 = 137 := by rw [hz, a7]; rfl
  have w8 : z 8 = 284 := by rw [hz, a8]; rfl
  have w9 : z 9 = 947 := by rw [hz, a9]; rfl
  rw [hfun, hD, hN]
  simp only [mul_add, mul_sub]
  simp only [← mul_assoc, mul_comm (PowerSeries.mk _) (C _)]
  simp only [mul_assoc]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_C]
  rcases Nat.lt_or_ge n 10 with hn | hn
  · interval_cases n <;> simp [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9]
  · have hr := recZ n (by omega)
    rw [← hz n, ← hz (n - 2), ← hz (n - 3), ← hz (n - 5)] at hr
    have i2 : 2 ≤ n := by omega
    have i3 : 3 ≤ n := by omega
    have i5 : 5 ≤ n := by omega
    have j1 : n - 1 ≠ 0 := by omega
    have j2 : n - 2 ≠ 0 := by omega
    have j3 : n - 3 ≠ 0 := by omega
    have j4 : n - 4 ≠ 0 := by omega
    have j5 : n - 5 ≠ 0 := by omega
    have j6 : n - 6 ≠ 0 := by omega
    have j7 : n - 7 ≠ 0 := by omega
    have j9 : n - 9 ≠ 0 := by omega
    simp [i2, i3, i5, j1, j2, j3, j4, j5, j6, j7, j9]
    linarith

end OMA.P_oeis_a053697_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a053697_c2.main := OMA.P_oeis_a053697_c2.main'
